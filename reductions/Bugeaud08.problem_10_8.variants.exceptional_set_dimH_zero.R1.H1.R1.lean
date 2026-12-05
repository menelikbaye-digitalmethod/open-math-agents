import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1
import Mathlib

-- Reduction Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1.R1 of step
-- Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1
-- Credit: @markgoho

/-!
Reduction of the Einsiedler-Kleinbock fixed-threshold dimension bound to a finite count.

- `H1`: Einsiedler-Kleinbock [Compositio Math. 143 (2007), 689-702, Prop. 4.1 and Thm 3.1] in
  finite form. The points of `[0,1]` whose whole orbit under multiplication by `p` is badly
  approximable with one constant `c` meet only subexponentially many dyadic intervals of
  length `2 ^ (-n)`.
- `H2`: a set of reals with such subexponential dyadic covers has Hausdorff dimension zero.
- `main` proves what links them. An eventual bound on `q * |q|_p * ‖q ξ‖` becomes a bound for
  every `q ≥ 1` and every power of `p`, with the constant divided by `p ^ N` (multiply `q` by
  `p ^ N`; no irrationality is needed). Integer translation and a countable union do the rest.
The route through uniformly badly approximable orbits was sketched in a note by @MechaNuggan.
-/

namespace OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1

open Set

/-- Subexponential dyadic covers of the uniformly badly approximable `p`-orbits. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ∃ J : Finset ℤ,
    (J.card : ℝ) ≤ C * (2 : ℝ) ^ (ε * n) ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
      (∀ j q : ℕ, 1 ≤ q → c ≤ q * distToNearestInt ((q * p ^ j : ℕ) * ξ)) →
      ∃ m ∈ J, (m : ℝ) / 2 ^ n ≤ ξ ∧ ξ ≤ ((m : ℝ) + 1) / 2 ^ n

/-- Subexponential dyadic covers force Hausdorff dimension zero. -/
def H2 : Prop :=
  ∀ A : Set ℝ, (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ∃ J : Finset ℤ,
      (J.card : ℝ) ≤ C * (2 : ℝ) ^ (ε * n) ∧
      ∀ ξ ∈ A, ∃ m ∈ J, (m : ℝ) / 2 ^ n ≤ ξ ∧ ξ ≤ ((m : ℝ) + 1) / 2 ^ n) →
    dimH A = 0

lemma dist_nat_mul (n : ℕ) (x : ℝ) : distToNearestInt (n * x) ≤ n * distToNearestInt x := by
  unfold distToNearestInt
  have h := round_le ((n : ℝ) * x) ((n : ℤ) * round x)
  push_cast at h
  calc _ ≤ |(n : ℝ) * x - n * round x| := h
    _ = n * |x - round x| := by rw [← mul_sub, abs_mul, Nat.abs_cast]

lemma dist_sub_int (x : ℝ) (z : ℤ) : distToNearestInt (x - z) = distToNearestInt x := by
  unfold distToNearestInt
  rw [round_sub_intCast]
  push_cast
  congr 1
  ring

/-- The weight of `q * p ^ i` is at most `q`. -/
lemma weight_le {p : ℕ} (hp : p.Prime) (q i : ℕ) :
    ((q * p ^ i : ℕ) : ℝ) * ((padicNorm p ((q * p ^ i : ℕ) : ℚ) : ℚ) : ℝ) ≤ q := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : ((padicNorm p (q : ℚ) : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast padicNorm.of_nat (p := p) q
  have e : ((padicNorm p ((q * p ^ i : ℕ) : ℚ) : ℚ) : ℝ)
      = ((padicNorm p (q : ℚ) : ℚ) : ℝ) * ((p : ℝ) ^ i)⁻¹ := by
    have hpow : ∀ k : ℕ, padicNorm p ((p : ℚ) ^ k) = ((p : ℚ) ^ k)⁻¹ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]
    push_cast
    rw [padicNorm.mul, hpow]
    push_cast
    rfl
  rw [e]
  push_cast
  have hpi : (p : ℝ) ^ i ≠ 0 := pow_ne_zero _ hp0
  calc (q : ℝ) * (p : ℝ) ^ i * (((padicNorm p (q : ℚ) : ℚ) : ℝ) * ((p : ℝ) ^ i)⁻¹)
      = q * ((padicNorm p (q : ℚ) : ℚ) : ℝ) := by field_simp
    _ ≤ q * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
    _ = q := mul_one _

/-- An eventual bound gives a bound along the whole orbit. -/
lemma uniform {p : ℕ} (hp : p.Prime) {c : ℝ} {N : ℕ} {ξ : ℝ}
    (h : ∀ q ≥ N, c ≤ q * padicNorm p q * distToNearestInt (q * ξ)) (j q : ℕ) (hq : 1 ≤ q) :
    c / p ^ N ≤ q * distToNearestInt ((q * p ^ j : ℕ) * ξ) := by
  have hpN : (0 : ℝ) < (p : ℝ) ^ N := by have := hp.pos; positivity
  have big : N ≤ q * p ^ (j + N) :=
    (Nat.lt_pow_self hp.one_lt).le.trans
      ((Nat.pow_le_pow_right hp.pos (Nat.le_add_left N j)).trans (Nat.le_mul_of_pos_left _ hq))
  have h1 := h _ big
  have h2 := mul_le_mul_of_nonneg_right (weight_le hp q (j + N))
    (distToNearestInt_nonneg (((q * p ^ (j + N) : ℕ) : ℝ) * ξ))
  have e : ((q * p ^ (j + N) : ℕ) : ℝ) * ξ = ((p ^ N : ℕ) : ℝ) * (((q * p ^ j : ℕ) : ℝ) * ξ) := by
    push_cast
    ring
  have h3 := dist_nat_mul (p ^ N) (((q * p ^ j : ℕ) : ℝ) * ξ)
  rw [← e] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) q)
  rw [div_le_iff₀ hpN]
  have h5 := (h1.trans h2).trans h4
  push_cast at h5 ⊢
  linarith

theorem main : H1 → H2 →
    OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1.H1 := by
  intro h1 h2 p hp k
  let U (c : ℝ) : Set ℝ := {ξ | 0 ≤ ξ ∧ ξ ≤ 1 ∧
    ∀ j q : ℕ, 1 ≤ q → c ≤ q * distToNearestInt ((q * p ^ j : ℕ) * ξ)}
  have hU : ∀ c : ℝ, 0 < c → dimH (U c) = 0 := by
    intro c hc
    refine h2 _ fun ε hε => ?_
    obtain ⟨C, hC⟩ := h1 p hp c hc ε hε
    refine ⟨C, fun n => ?_⟩
    obtain ⟨J, hJ, hcov⟩ := hC n
    exact ⟨J, hJ, fun ξ hξ => hcov ξ hξ.1 hξ.2.1 hξ.2.2⟩
  let c (N : ℕ) : ℝ := (1 : ℝ) / (k + 1) / p ^ N
  have hcpos : ∀ N, 0 < c N := fun N => by
    have := hp.pos
    positivity
  have cover : {ξ : ℝ | ∃ N : ℕ, ∀ q ≥ N,
      (1 : ℝ) / (k + 1) ≤ q * padicNorm p q * distToNearestInt (q * ξ)} ⊆
      ⋃ i : ℕ × ℤ, (IsometryEquiv.addRight (i.2 : ℝ)) '' U (c i.1) := by
    rintro ξ ⟨N, hN⟩
    refine mem_iUnion.2 ⟨(N, ⌊ξ⌋), Int.fract ξ,
      ⟨Int.fract_nonneg ξ, (Int.fract_lt_one ξ).le, fun j q hq => ?_⟩, ?_⟩
    · have e : ((q * p ^ j : ℕ) : ℝ) * Int.fract ξ =
          ((q * p ^ j : ℕ) : ℝ) * ξ - (((q * p ^ j : ℕ) : ℤ) * ⌊ξ⌋ : ℤ) := by
        rw [Int.fract]
        push_cast
        ring
      rw [e, dist_sub_int]
      exact uniform hp hN j q hq
    · simp
  refine le_antisymm ((dimH_mono cover).trans ?_) zero_le
  rw [dimH_iUnion]
  refine iSup_le fun i => ?_
  rw [IsometryEquiv.dimH_image, hU _ (hcpos _)]

end OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1
