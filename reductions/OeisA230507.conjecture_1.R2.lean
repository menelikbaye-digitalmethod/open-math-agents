import FormalConjectures.OEIS.«230507»
import Mathlib.Analysis.Fourier.ZMod

-- Credit: @perturbedmuffin

/-!
Use a finite circle-method coefficient. With modulus `3*n+1`, convolution
of three functions supported on `[1,n]` cannot wrap around. The two
analytic estimates control the contributions near small-denominator
rationals and on the complementary frequencies.
-/

namespace OMA.R_OeisA230507_conjecture_1_R2

open Finset AddChar

private noncomputable def weight (m : ℕ) : ℂ :=
  if (2 * m + 1).Prime ∧ (2 * m ^ 3 + 1).Prime then
    (Real.log (2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ) ^ 3 + 1) : ℝ)
  else 0

private noncomputable def exponentialSum (n : ℕ) (j : ZMod (3 * n + 1)) : ℂ :=
  ∑ m ∈ Icc 1 n, weight m * ZMod.stdAddChar ((m : ZMod (3 * n + 1)) * j)

private noncomputable def coefficient (n : ℕ) (j : ZMod (3 * n + 1)) : ℂ :=
  exponentialSum n j ^ 3 * ZMod.stdAddChar (-((n : ZMod (3 * n + 1)) * j))

private noncomputable def major (n : ℕ) : Finset (ZMod (3 * n + 1)) := by
  classical
  exact univ.filter fun j =>
    ∃ q ∈ Icc 1 (Nat.log 2 n), ∃ a ∈ range (q + 1),
      Int.natAbs ((j.val * q : ℕ) - (a * (3 * n + 1) : ℕ) : ℤ) * n ≤
        Nat.log 2 n * (3 * n + 1)

private noncomputable def majorContribution (n : ℕ) : ℝ :=
  (∑ j ∈ major n, coefficient n j).re

private noncomputable def minorContribution (n : ℕ) : ℝ :=
  (∑ j ∈ (major n)ᶜ, coefficient n j).re

private theorem pos_of_ordered_triple {n x y z : ℕ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hsum : x + y + z = n)
    (px : (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime)
    (py : (2 * y + 1).Prime ∧ (2 * y ^ 3 + 1).Prime)
    (pz : (2 * z + 1).Prime ∧ (2 * z ^ 3 + 1).Prime) :
    0 < OeisA230507.a n := by
  have hxi : x ∈ Icc 1 (n / 3) := mem_Icc.mpr ⟨hx, by omega⟩
  have hyi : y ∈ Icc x ((n - x) / 2) := mem_Icc.mpr ⟨hxy, by omega⟩
  have hz : n - x - y = z := by omega
  unfold OeisA230507.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, hxi, ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, hyi, ?_⟩
  simp [hz, px.1, px.2, py.1, py.2, pz.1, pz.2]

private theorem pos_of_triple {n x y z : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hsum : x + y + z = n)
    (px : (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime)
    (py : (2 * y + 1).Prime ∧ (2 * y ^ 3 + 1).Prime)
    (pz : (2 * z + 1).Prime ∧ (2 * z ^ 3 + 1).Prime) :
    0 < OeisA230507.a n := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact pos_of_ordered_triple hx hxy hyz hsum px py pz
    · rcases le_total x z with hxz | hzx
      · exact pos_of_ordered_triple hx hxz hzy (by omega) px pz py
      · exact pos_of_ordered_triple hz hzx hxy (by omega) pz px py
  · rcases le_total x z with hxz | hzx
    · exact pos_of_ordered_triple hy hyx hxz (by omega) py px pz
    · rcases le_total y z with hyz | hzy
      · exact pos_of_ordered_triple hy hyz hzx (by omega) py pz px
      · exact pos_of_ordered_triple hz hzy hyx (by omega) pz py px

private theorem orthogonality (M : ℕ) [NeZero M] (t : ZMod M) (ht : t ≠ 0) :
    ∑ j : ZMod M, ZMod.stdAddChar (t * j) = 0 :=
  sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M ht)

private theorem coefficient_zero (n : ℕ) (hn : ¬ 0 < OeisA230507.a n) :
    ∑ j : ZMod (3 * n + 1), coefficient n j = 0 := by
  let I := Icc 1 n
  let t := fun x y z : ℕ => ((x : ZMod (3 * n + 1)) + y + z - n)
  let w := fun x y z : ℕ => weight x * weight y * weight z
  have hexpand (j : ZMod (3 * n + 1)) :
      coefficient n j = ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I,
        w x y z * ZMod.stdAddChar (t x y z * j) := by
    unfold coefficient exponentialSum
    simp only [pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    dsimp [t, w]
    rw [sub_mul, sub_eq_add_neg, add_mul, add_mul]
    simp only [map_add_eq_mul]
    ring
  simp only [hexpand]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  rw [sum_comm]
  apply sum_eq_zero
  intro y hy
  rw [sum_comm]
  apply sum_eq_zero
  intro z hz
  rw [← mul_sum]
  by_cases ht : t x y z = 0
  · have hx' : 1 ≤ x ∧ x ≤ n := mem_Icc.mp hx
    have hy' : 1 ≤ y ∧ y ≤ n := mem_Icc.mp hy
    have hz' : 1 ≤ z ∧ z ≤ n := mem_Icc.mp hz
    have hsumCast : ((x + y + z : ℕ) : ZMod (3 * n + 1)) = (n : ZMod (3 * n + 1)) := by
      push_cast
      exact sub_eq_zero.mp ht
    have hsum := congrArg ZMod.val hsumCast
    rw [ZMod.val_natCast_of_lt (show x + y + z < 3 * n + 1 by omega),
      ZMod.val_natCast_of_lt (show n < 3 * n + 1 by omega)] at hsum
    by_contra hne
    have hw : w x y z ≠ 0 := fun hw => hne (by simp [hw])
    have px : (2 * x + 1).Prime ∧ (2 * x ^ 3 + 1).Prime := by
      by_contra hp
      exact hw (by simp [w, weight, hp])
    have py : (2 * y + 1).Prime ∧ (2 * y ^ 3 + 1).Prime := by
      by_contra hp
      exact hw (by simp [w, weight, hp])
    have pz : (2 * z + 1).Prime ∧ (2 * z ^ 3 + 1).Prime := by
      by_contra hp
      exact hw (by simp [w, weight, hp])
    exact hn (pos_of_triple hx'.1 hy'.1 hz'.1 hsum px py pz)
  · rw [orthogonality _ _ ht, mul_zero]

/-- The initial range, for which explicit prime triples have been computed. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 200 → 0 < OeisA230507.a n

/-- The major frequencies contribute positively. The local admissibility
factors are one input to estimating this sum. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → 0 < majorContribution n

/-- The complementary frequencies remove at most a fixed fraction of the
major contribution, uniformly over the large-index range. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, 200 < n →
  -(C : ℝ) * majorContribution n ≤ ((C : ℝ) + 1) * minorContribution n

theorem main : H1 → H2 → H3 → type_of% @OeisA230507.conjecture_1 := by
  intro initial positive bound n hn
  by_cases hsmall : n ≤ 200
  · exact initial n hn hsmall
  have hlarge : 200 < n := by omega
  obtain ⟨C, hC⟩ := bound
  have hmajor := positive n hlarge
  have hminor := hC n hlarge
  have htotal : 0 < majorContribution n + minorContribution n := by nlinarith
  by_contra hzero
  have hc := congrArg Complex.re (coefficient_zero n hzero)
  have huniv := Finset.sum_compl_add_sum (s := major n) (coefficient n)
  have hre := congrArg Complex.re huniv
  rw [Complex.add_re] at hre
  change minorContribution n + majorContribution n = _ at hre
  rw [← hre, Complex.zero_re] at hc
  linarith

end OMA.R_OeisA230507_conjecture_1_R2
