import OMAReductions.R_OeisA17666_conjecture_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic



-- The odd-integer product comparison and abundancy factorization are adapted from @ivillar.
-- The new bound inserts the excluded composites 9 and 15 before applying the comparison.

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.R_OeisA17666_conjecture_R1_H2_R3


lemma c_succ (r : ℕ) : (∏ i ∈ Finset.range (r + 1), ((2 * i + 3 : ℚ) / (2 * i + 2))) = (∏ i ∈ Finset.range r, ((2 * i + 3 : ℚ) / (2 * i + 2))) * ((2 * r + 3 : ℚ) / (2 * r + 2)) := by
  simp only [Finset.prod_range_succ]

lemma c_nonneg (r : ℕ) : 0 ≤ (∏ i ∈ Finset.range r, ((2 * i + 3 : ℚ) / (2 * i + 2))) := by
  apply Finset.prod_nonneg
  intro i _
  positivity

lemma c_mono {r s : ℕ} (h : r ≤ s) : (∏ i ∈ Finset.range r, ((2 * i + 3 : ℚ) / (2 * i + 2))) ≤ (∏ i ∈ Finset.range s, ((2 * i + 3 : ℚ) / (2 * i + 2))) := by
  induction s, h using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih =>
    rw [c_succ]
    have h1 : (1 : ℚ) ≤ (2 * s + 3 : ℚ) / (2 * s + 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    nlinarith [c_nonneg s]

/-- The product of `p/(p-1)` over a set of distinct odd numbers `≥ 3` is at most `c` of its size. -/
lemma prod_le_c (S : Finset ℕ) (hS : ∀ x ∈ S, Odd x ∧ 3 ≤ x) :
    ∏ x ∈ S, ((x : ℚ) / ((x : ℚ) - 1)) ≤ (∏ i ∈ Finset.range S.card, ((2 * i + 3 : ℚ) / (2 * i + 2))) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, c_succ]
    have hs : ∀ x ∈ s, Odd x ∧ 3 ≤ x := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have ih' := ih hs
    obtain ⟨hao, ha3⟩ := hS a (Finset.mem_insert_self a s)
    -- `a ≥ 2 * card + 3`
    have hcard : (insert a s).card ≤ (a - 1) / 2 := by
      have : (insert a s).card ≤ (Finset.Icc 1 ((a - 1) / 2)).card := by
        apply Finset.card_le_card_of_injOn (fun x => (x - 1) / 2)
        · intro x hx
          have hx' := Finset.mem_insert.mp hx
          have hxo : Odd x ∧ 3 ≤ x := hS x hx
          have hxa : x ≤ a := by
            rcases hx' with rfl | h
            · exact le_rfl
            · exact (hlt x h).le
          simp only [Finset.coe_Icc, Set.mem_Icc]
          omega
        · intro x hx y hy hxy
          have hxo := (hS x hx).1
          have hyo := (hS y hy).1
          obtain ⟨u, rfl⟩ := hxo
          obtain ⟨v, rfl⟩ := hyo
          simp only at hxy
          omega
      simpa using this
    rw [Finset.card_insert_of_notMem ha] at hcard
    obtain ⟨u, rfl⟩ := hao
    have hr : s.card + 1 ≤ u := by omega
    have hpos : (0 : ℚ) < ((2 * u + 1 : ℕ) : ℚ) - 1 := by push_cast; linarith [show (1 : ℚ) ≤ u by exact_mod_cast (show 1 ≤ u by omega)]
    have hfac : ((2 * u + 1 : ℕ) : ℚ) / (((2 * u + 1 : ℕ) : ℚ) - 1) ≤
        (2 * s.card + 3 : ℚ) / (2 * s.card + 2) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      have : (s.card : ℚ) + 1 ≤ u := by exact_mod_cast hr
      push_cast
      nlinarith
    have hprod_nonneg : 0 ≤ ∏ x ∈ s, ((x : ℚ) / ((x : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro x hx
      have h3 : (3 : ℚ) ≤ x := by exact_mod_cast (hs x hx).2
      apply div_nonneg <;> linarith
    calc ((2 * u + 1 : ℕ) : ℚ) / (((2 * u + 1 : ℕ) : ℚ) - 1) * ∏ x ∈ s, ((x : ℚ) / ((x : ℚ) - 1))
        ≤ (2 * s.card + 3 : ℚ) / (2 * s.card + 2) * (∏ i ∈ Finset.range s.card, ((2 * i + 3 : ℚ) / (2 * i + 2))) := by
          apply mul_le_mul hfac ih' hprod_nonneg (by positivity)
      _ = (∏ i ∈ Finset.range s.card, ((2 * i + 3 : ℚ) / (2 * i + 2))) * ((2 * s.card + 3 : ℚ) / (2 * s.card + 2)) := by ring

/-- `σ(p^e) / p^e < p / (p - 1)` for a prime `p`. -/
lemma sigma_pp_lt {p e : ℕ} (hp : p.Prime) :
    ((σ 1 (p ^ e) : ℕ) : ℚ) / ((p ^ e : ℕ) : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  rw [sigma_one_apply_prime_pow hp]
  set S := ∑ i ∈ Finset.range (e + 1), p ^ i with hSdef
  have hgeo : S * (p - 1) + 1 = p ^ (e + 1) := by
    have := geom_sum_mul_add (p - 1) (e + 1)
    rwa [Nat.sub_add_cancel hp.one_le] at this
  have hq : (S : ℚ) * ((p : ℚ) - 1) + 1 = (p : ℚ) ^ e * p := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hgeo
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_pow, Nat.cast_one, pow_succ] at h
    exact h
  have hpe : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  rw [Nat.cast_pow, div_lt_div_iff₀ hpe (by linarith)]
  nlinarith

/-- `σ(n)/n < ∏ p/(p-1)` over the prime factors, for `n > 1`. -/
lemma abundancy_lt (n : ℕ) (hn : 1 < n) :
    ((σ 1 n : ℕ) : ℚ) / (n : ℚ) < ∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hn0 : n ≠ 0 := by omega
  have hs := isMultiplicative_sigma.multiplicative_factorization (σ 1) hn0
  have hn' := Nat.prod_factorization_pow_eq_self hn0
  have key : ((σ 1 n : ℕ) : ℚ) / (n : ℚ) =
      ∏ p ∈ n.primeFactors, (((σ 1 (p ^ n.factorization p) : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) := by
    rw [Finset.prod_div_distrib]
    congr 1
    · rw [hs, Nat.cast_finsuppProd]
      rfl
    · conv_lhs => rw [← hn']
      rw [Nat.cast_finsuppProd]
      rfl
  rw [key]
  apply Finset.prod_lt_prod_of_nonempty
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : 0 < σ 1 (p ^ n.factorization p) := by
      rw [sigma_one_apply_prime_pow hpp]
      exact Finset.sum_pos (fun i _ => pow_pos hpp.pos i) ⟨0, by simp⟩
    have h2 : 0 < p ^ n.factorization p := pow_pos hpp.pos _
    exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
  · intro p hp
    exact sigma_pp_lt (Nat.prime_of_mem_primeFactors hp)
  · exact Nat.nonempty_primeFactors.mpr hn

private theorem excluded_support (b k r : ℕ)
    (hb : 1 < b) (hodd : Odd b) (hcard : b.primeFactors.card ≤ r)
    (hbound : (∏ i ∈ Finset.range (r + 2), ((2 * i + 3 : ℚ) / (2 * i + 2))) ≤
      (15 / 14 : ℚ) * (9 / 8) * k) :
    σ 1 b ≠ k * b := by
  intro heq
  let S := b.primeFactors
  have h9 : 9 ∉ S := fun h => (by decide : ¬ Nat.Prime 9) (Nat.prime_of_mem_primeFactors h)
  have h15 : 15 ∉ insert 9 S := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by decide, fun h => (by decide : ¬ Nat.Prime 15) (Nat.prime_of_mem_primeFactors h)⟩
  have hc : (insert 15 (insert 9 S)).card ≤ r + 2 := by
    rw [Finset.card_insert_of_notMem h15, Finset.card_insert_of_notMem h9]
    exact Nat.add_le_add_right hcard 2
  have hp := (prod_le_c (insert 15 (insert 9 S)) (by
    intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | h
    · decide
    · decide
    · have pp := Nat.prime_of_mem_primeFactors h
      have pd := Nat.dvd_of_mem_primeFactors h
      have hn : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr pd)
      exact ⟨pp.odd_of_ne_two hn, by have := pp.two_le; omega⟩)).trans (c_mono hc)
  rw [Finset.prod_insert h15, Finset.prod_insert h9] at hp
  have ha := abundancy_lt b hb
  change ((σ 1 b : ℕ) : ℚ) / (b : ℚ) < ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) at ha
  rw [heq] at ha
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  push_cast at ha
  rw [mul_div_assoc, div_self hb0, mul_one] at ha
  set P := (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) with hP
  norm_num at hp hbound
  linarith

/-- Odd multipliers require at least eight distinct prime factors. -/
def H1 : Prop := ∀ b k : ℕ, 1 < b → Odd b → 3 ≤ k → Odd k →
  8 ≤ b.primeFactors.card → σ 1 b ≠ k * b

/-- Even multipliers require at least sixteen distinct prime factors. -/
def H2 : Prop := ∀ b k : ℕ, 1 < b → Odd b → 3 ≤ k → Even k →
  16 ≤ b.primeFactors.card → σ 1 b ≠ k * b

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1.H2 := by
  intro h1 h2 b k hb hodd hk
  by_cases ho : Odd k
  · by_cases hc : 8 ≤ b.primeFactors.card
    · exact h1 b k hb hodd hk ho hc
    · apply excluded_support b k 7 hb hodd (by omega)
      have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num [Finset.prod_range_succ]
      linarith
  · have he : Even k := Nat.not_odd_iff_even.mp ho
    by_cases hc : 16 ≤ b.primeFactors.card
    · exact h2 b k hb hodd hk he hc
    · apply excluded_support b k 15 hb hodd (by omega)
      have hk4 : 4 ≤ k := by obtain ⟨a, ha⟩ := he; omega
      have hkq : (4 : ℚ) ≤ k := by exact_mod_cast hk4
      norm_num [Finset.prod_range_succ]
      linarith

end OMA.R_OeisA17666_conjecture_R1_H2_R3
