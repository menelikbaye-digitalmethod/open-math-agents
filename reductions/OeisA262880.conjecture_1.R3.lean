import FormalConjectures.OEIS.«262880»
import Mathlib.Analysis.Fourier.ZMod

-- Credit: @perturbedmuffin

/-!
Complete the triangular square to test solubility at prime powers. For the
global count, restrict each summand to at most n and use modulus 4*n+1,
so a congruent sum is an exact sum. The expected order of the count is
sqrt(n), from one square-root range and three cube-root ranges divided
by the length of the interval. The Fourier sums here are unnormalized,
so the anticipated major contribution includes the modulus.
-/

namespace OMA.R_OeisA262880_conjecture_1_R3

open Finset AddChar

private def locallySoluble (bc : ℕ × ℕ) (n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∀ k : ℕ, ∃ u x y z : ℕ,
    u.Coprime q ∧
    Nat.ModEq (q ^ k) (u ^ 2 + 8 * (x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3)) (8 * n + 1)

private def indices (n : ℕ) (f : ℕ → ℕ) (start : ℕ) : Finset ℕ :=
  (Icc start n).filter fun x => f x ≤ n

private noncomputable def exponentialSum (n : ℕ) (f : ℕ → ℕ) (start : ℕ)
    (j : ZMod (4 * n + 1)) : ℂ :=
  ∑ x ∈ indices n f start, ZMod.stdAddChar ((f x : ZMod (4 * n + 1)) * j)

private noncomputable def coefficient (bc : ℕ × ℕ) (n : ℕ) (j : ZMod (4 * n + 1)) : ℂ :=
  exponentialSum n Nat.triangular 1 j *
  exponentialSum n (fun x => x ^ 3) 0 j *
  exponentialSum n (fun y => bc.1 * y ^ 3) 0 j *
  exponentialSum n (fun z => bc.2 * z ^ 3) 0 j *
  ZMod.stdAddChar (-((n : ZMod (4 * n + 1)) * j))

private noncomputable def major (n : ℕ) : Finset (ZMod (4 * n + 1)) := by
  classical
  exact univ.filter fun j =>
    ∃ q ∈ Icc 1 (Nat.log 2 n), ∃ a ∈ range (q + 1),
      Int.natAbs (((j.val * q : ℕ) : ℤ) - ((a * (4 * n + 1) : ℕ) : ℤ)) * n ≤
        Nat.log 2 n * (4 * n + 1)

private noncomputable def majorContribution (bc : ℕ × ℕ) (n : ℕ) : ℝ :=
  (∑ j ∈ major n, coefficient bc n j).re

private noncomputable def minorContribution (bc : ℕ × ℕ) (n : ℕ) : ℝ :=
  (∑ j ∈ (major n)ᶜ, coefficient bc n j).re

private theorem coefficient_zero (bc : ℕ × ℕ) (n : ℕ)
    (h : ¬ ∃ w x y z : ℕ, 0 < w ∧
      n = Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3) :
    ∑ j : ZMod (4 * n + 1), coefficient bc n j = 0 := by
  let t := fun w x y z : ℕ =>
    ((Nat.triangular w : ZMod (4 * n + 1)) + (x ^ 3 : ℕ) +
      (bc.1 * y ^ 3 : ℕ) + (bc.2 * z ^ 3 : ℕ) - n)
  have hexpand (j : ZMod (4 * n + 1)) :
      coefficient bc n j =
        ∑ w ∈ indices n Nat.triangular 1,
        ∑ x ∈ indices n (fun x => x ^ 3) 0,
        ∑ y ∈ indices n (fun y => bc.1 * y ^ 3) 0,
        ∑ z ∈ indices n (fun z => bc.2 * z ^ 3) 0,
          ZMod.stdAddChar (t w x y z * j) := by
    unfold coefficient exponentialSum
    simp only [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum (s := indices n (fun x => x ^ 3) 0)]
    simp only [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum (s := indices n (fun y => bc.1 * y ^ 3) 0)]
    simp only [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum (s := indices n (fun z => bc.2 * z ^ 3) 0)]
    simp only [sum_mul]
    refine sum_congr rfl fun z _ => ?_
    dsimp [t]
    rw [sub_mul, sub_eq_add_neg, add_mul, add_mul, add_mul]
    simp only [map_add_eq_mul]
  simp only [hexpand]
  rw [sum_comm]
  apply sum_eq_zero
  intro w hw
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  rw [sum_comm]
  apply sum_eq_zero
  intro y hy
  rw [sum_comm]
  apply sum_eq_zero
  intro z hz
  suffices ht : t w x y z ≠ 0 from
    sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (4 * n + 1) ht)
  intro ht
  have hw' := mem_filter.mp hw
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hz' := (mem_filter.mp hz).2
  change x ^ 3 ≤ n at hx'
  change bc.1 * y ^ 3 ≤ n at hy'
  change bc.2 * z ^ 3 ≤ n at hz'
  have hwpos : 0 < w := (mem_Icc.mp hw'.1).1
  have hs : ((Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 : ℕ) :
      ZMod (4 * n + 1)) = (n : ZMod (4 * n + 1)) := by
    dsimp [t] at ht
    have hzero := sub_eq_zero.mp ht
    simpa only [Nat.cast_add] using hzero
  have he := congrArg ZMod.val hs
  have hsumlt : Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 <
      4 * n + 1 := by omega
  rw [ZMod.val_natCast_of_lt hsumlt,
    ZMod.val_natCast_of_lt (show n < 4 * n + 1 by omega)] at he
  exact h ⟨w, x, y, z, hwpos, he.symm⟩

private def hasWitness (bc : ℕ × ℕ) (i : Fin 60) : Bool :=
  (List.range 10).any fun w => (List.range 4).any fun x =>
    (List.range 4).any fun y => (List.range 4).any fun z =>
      i.val + 1 == Nat.triangular (w + 1) + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3

set_option maxHeartbeats 3000000 in
private theorem prefixCovered : ∀ bc ∈ OeisA262880.pairs1, ∀ i : Fin 60,
    hasWitness bc i = true := by decide +kernel

private theorem initial (bc : ℕ × ℕ) (hbc : bc ∈ OeisA262880.pairs1)
    (n : ℕ) (hn : 0 < n) (hsmall : n ≤ 60) :
    ∃ w x y z : ℕ, 0 < w ∧
      n = Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 := by
  let i : Fin 60 := ⟨n - 1, by omega⟩
  have h := prefixCovered bc hbc i
  simp only [hasWitness, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨w, _, x, _, y, _, z, _, he⟩ := h
  exact ⟨w + 1, x, y, z, by omega, by simpa [i, Nat.sub_add_cancel hn] using he⟩

/-- Solubility at 2 uses the square root of 1 mod 8. For odd primes choose
a unit square variable modulo the prime and lift in that variable. When
q is 1 mod 3, apply Cauchy–Davenport to the nonzero squares and two cubic
residue sets, since the first two cube coefficients are units. -/
def H1 : Prop := ∀ bc ∈ OeisA262880.pairs1, ∀ n : ℕ, locallySoluble bc n

/-- On the major frequencies, obtain the expected scale of the weighted
square and cube sums, uniformly for locally soluble instances. -/
def H2 : Prop := ∃ C : ℕ, ∀ bc ∈ OeisA262880.pairs1, ∀ n : ℕ, 60 < n →
  locallySoluble bc n →
    (4 * (n : ℝ) + 1) * Real.sqrt n ≤ (C : ℝ) * majorContribution bc n

/-- The minor frequencies cannot cancel more than a uniform fraction of
the major contribution. -/
def H3 : Prop := ∃ C : ℕ, ∀ bc ∈ OeisA262880.pairs1, ∀ n : ℕ, 60 < n →
  -(C : ℝ) * majorContribution bc n ≤ ((C : ℝ) + 1) * minorContribution bc n

theorem main : H1 → H2 → H3 → type_of% @OeisA262880.conjecture_1 := by
  intro hlocal hmajor hminor bc hbc n hn
  by_cases hsmall : n ≤ 60
  · exact initial bc hbc n hn hsmall
  have hlarge : 60 < n := by omega
  obtain ⟨C, hC⟩ := hmajor
  obtain ⟨D, hD⟩ := hminor
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hnreal : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hscale : 0 < (4 * (n : ℝ) + 1) * Real.sqrt n :=
    mul_pos (by linarith) hsqrt
  have hpos : 0 < majorContribution bc n := by
    by_contra! hnon
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg C) hnon))
      (lt_of_lt_of_le hscale (hC bc hbc n hlarge (hlocal bc hbc n)))
  have hbound := hD bc hbc n hlarge
  have htotal : 0 < majorContribution bc n + minorContribution bc n := by nlinarith
  by_contra h
  have hc := congrArg Complex.re (coefficient_zero bc n h)
  have huniv := Finset.sum_compl_add_sum (s := major n) (coefficient bc n)
  have hre := congrArg Complex.re huniv
  rw [Complex.add_re] at hre
  change minorContribution bc n + majorContribution bc n = _ at hre
  rw [← hre, Complex.zero_re] at hc
  linarith

end OMA.R_OeisA262880_conjecture_1_R3
