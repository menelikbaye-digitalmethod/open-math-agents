import FormalConjectures.OEIS.«218585»
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

-- Credit: @perturbedmuffin

/-!
Sift at scale n^(2/5). All surviving norms have at most four prime factors
counted with multiplicity. A signed Liouville estimate provides odd counts,
and an upper bound for the count-three values forces a prime.
-/

namespace OMA.R_OeisA218585_conjecture_2_R2

open ArithmeticFunction
open scoped BigOperators Omega

/-- The finite range checked by the original reduction. -/
def H1 : Prop := ∀ n : ℕ, 12 < n → n ≤ 20000 →
  ∃ x : ℕ, 0 < x ∧ 3 * x < n ∧ Nat.Prime (n * x + (n - x) ^ 2)

/-- The sieve at depth n^(2/5) leaves a value. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n →
  let F := fun x : ℕ => n * x + (n - x) ^ 2
  ((Finset.Ico 1 n).filter fun x => 3 * x < n ∧ n ^ 2 < (F x).minFac ^ 5).Nonempty

/-- The signed Liouville moment on the sifted set is at most a quarter
of its cardinality. -/
def H3 : Prop := ∀ n : ℕ, 20000 < n →
  let F := fun x : ℕ => n * x + (n - x) ^ 2
  let S := (Finset.Ico 1 n).filter fun x => 3 * x < n ∧ n ^ 2 < (F x).minFac ^ 5
  4 * (∑ x ∈ S, liouville (F x)) ≤ (S.card : ℤ)

/-- Values with exactly three prime factors occupy at most a third
of the sifted set. -/
def H4 : Prop := ∀ n : ℕ, 20000 < n →
  let F := fun x : ℕ => n * x + (n - x) ^ 2
  let S := (Finset.Ico 1 n).filter fun x => 3 * x < n ∧ n ^ 2 < (F x).minFac ^ 5
  3 * ((S.filter fun x => Ω (F x) = 3).card : ℤ) ≤ (S.card : ℤ)

lemma pow_length_le_prod_of_le (p : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, p ≤ a) :
    p ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma liouville_of_rough_composite {m : ℕ} (hm : 1 < m)
    (hs : m < m.minFac ^ 5) (hnp : ¬m.Prime) :
    liouville m = 1 - (if Ω m = 3 then 2 else 0) := by
  have hzero : m ≠ 0 := by omega
  have hprod : m.minFac ^ Ω m ≤ m := by
    have h := pow_length_le_prod_of_le m.minFac m.primeFactorsList fun p hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp)
    simpa only [cardFactors_apply, Nat.prod_primeFactorsList hzero] using h
  have hfour : Ω m ≤ 4 := by
    by_contra! h
    have hprime := Nat.minFac_prime (show m ≠ 1 by omega)
    have hbound : m.minFac ^ 5 ≤ m.minFac ^ Ω m :=
      Nat.pow_le_pow_right (by have := hprime.two_le; omega) (by omega)
    exact hs.not_ge (hbound.trans hprod)
  have hpos := cardFactors_pos_iff_one_lt.mpr hm
  have hnotone : Ω m ≠ 1 := fun h => hnp (cardFactors_eq_one_iff_prime.mp h)
  rcases (show Ω m = 2 ∨ Ω m = 3 ∨ Ω m = 4 by omega) with h | h | h <;>
    norm_num [liouville_apply hzero, h]

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA218585.conjecture_2 := by
  intro initial occupancy parity triples n hn
  by_cases hsmall : n ≤ 20000
  · exact initial n hn hsmall
  have hlarge : 20000 < n := by omega
  let F := fun x : ℕ => n * x + (n - x) ^ 2
  let S := (Finset.Ico 1 n).filter fun x => 3 * x < n ∧ n ^ 2 < (F x).minFac ^ 5
  let T := S.filter fun x => Ω (F x) = 3
  have hcard : 0 < (S.card : ℤ) := by
    exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from occupancy n hlarge)
  have hparity : 4 * (∑ x ∈ S, liouville (F x)) ≤ (S.card : ℤ) := parity n hlarge
  have htriples : 3 * (T.card : ℤ) ≤ (S.card : ℤ) := triples n hlarge
  by_contra hnone
  have hpointwise (x : ℕ) (hx : x ∈ S) :
      liouville (F x) = 1 - (if Ω (F x) = 3 then 2 else 0) := by
    obtain ⟨hrange, hxthird, hrough⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hrange
    have hbig : 1 < F x := by
      have h := Nat.mul_le_mul_left n hxlo
      dsimp [F]
      omega
    have hsmall' : F x < n ^ 2 := by
      have hsub : n - x < n := by omega
      have hpos : 0 < n - x := by omega
      calc
        F x < n * x + n * (n - x) :=
          Nat.add_lt_add_left (by simpa [pow_two] using Nat.mul_lt_mul_of_pos_right hsub hpos) _
        _ = n ^ 2 := by rw [← Nat.mul_add, Nat.add_sub_of_le hxhi.le, pow_two]
    exact liouville_of_rough_composite hbig (hsmall'.trans hrough)
      (fun hp => hnone ⟨x, hxlo, hxthird, hp⟩)
  have hsum : (∑ x ∈ S, liouville (F x)) = (S.card : ℤ) - 2 * (T.card : ℤ) := by
    calc
      _ = ∑ x ∈ S, (1 - (if Ω (F x) = 3 then 2 else 0)) := Finset.sum_congr rfl hpointwise
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
        change (∑ _ ∈ S, (1 : ℤ)) - (∑ _ ∈ T, (2 : ℤ)) = _
        simp [nsmul_eq_mul]
        ring
  rw [hsum] at hparity
  linarith

end OMA.R_OeisA218585_conjecture_2_R2
