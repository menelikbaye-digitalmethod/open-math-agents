import OMAStatements.S_arxiv_2606_03627
import Mathlib

/-!
# Reduction of arxiv-2606.03627 (Pham, Xue: Conjecture 1.2) to the critical scale `|E| ≤ p ^ 2`

Notation of the statement file: `S_j` is the sphere of radius `j` in `F_p ^ 4`,
`extension j f = (f dσ)^∨`, and `localizedExponent j theta` is the least `l ≥ 0` with

  `‖(f dσ)^∨‖_{L²(E)} ≤ p ^ l * ‖f‖_{L²(S_j, dσ)}` for every `f` and every `E` with `|E| ≤ p ^ theta`.

The conjecture says that `sup_{j ≠ 0} localizedExponent j theta` tends to
`flatExponent theta = min (max ((theta - 2) / 2) 0) (1 / 2)`, uniformly for `0 ≤ theta ≤ 4`.

This file proves that the conjecture follows from three statements.

* `H1` (open): the localized extension estimate at the critical support scale. For every `e > 0`
  and every large prime `p`, `‖(f dσ)^∨‖_{L²(E)} ≤ p ^ e * ‖f‖_{L²(S_j, dσ)}` whenever
  `|E| ≤ p ^ 2`. This is `sup_j Λ_{S_j}(2) → 0` in the source, which the authors leave open
  (they prove the exponent `1 / 4 + e` at this scale).
* `H2` (known): the global `L²` bound `‖(f dσ)^∨‖_{L²(F_p ^ 4)} ≤ p ^ (1 / 2 + e) * ‖f‖`. It follows
  from Plancherel and `|S_j| = p ^ 3 - p`.
* `H3` (known): the lower bound `flatExponent theta - e < worstExponent p theta`. This is the Knapp
  example on an isotropic line of `S_j` (Proposition on lower bounds in the source).

Proved here, with no hypothesis:

* `sum_le_chunks`: if `∑ x ∈ B, g x ≤ C` for every `B` with at most `M` points, then
  `∑ x ∈ E, g x ≤ n * C` for every `E` with at most `n * M` points.
* `chunk_bound`: the estimate at scale `p ^ 2` with exponent `e / 4` gives the estimate at scale
  `p ^ theta`, `theta ≥ 2`, with exponent `(theta - 2) / 2 + e / 2`, as soon as `2 ≤ p ^ (e / 2)`.
  This is the propagation step of the source (there by averaging over random subsets, here by
  cutting `E` into at most `|E| / p ^ 2 + 1` pieces).
* `upper_bound`: `worstExponent p theta ≤ flatExponent theta + e / 2` for all `theta ≤ 4`, from the
  two estimates `H1` and `H2` at one prime.
* `main`: the conjecture from `H1`, `H2` and `H3`.
* `H3_of_conjecture`: the conjecture gives `H3` back.
-/

namespace OMA.R_arxiv_2606_03627_R1

open OMA.S_arxiv_2606_03627

/-- The localized extension estimate at the critical support scale `|E| ≤ p ^ 2`, with an
arbitrarily small power loss. Open. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ p₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime),
    letI : NeZero p := ⟨hp.ne_zero⟩
    2 < p → p₀ ≤ p → ∀ j : ZMod p, j ≠ 0 → ∀ E : Finset (VectorSpace p),
      E.card ≤ p ^ 2 → ∀ f : VectorSpace p → ℂ,
        Real.sqrt (∑ x ∈ E, ‖extension j f x‖ ^ 2) ≤
          (p : ℝ) ^ e * Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ))

/-- The global `L²` extension estimate with exponent `1 / 2 + e` (Plancherel and the size of the
sphere). -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ p₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime),
    letI : NeZero p := ⟨hp.ne_zero⟩
    2 < p → p₀ ≤ p → ∀ j : ZMod p, j ≠ 0 → ∀ f : VectorSpace p → ℂ,
      Real.sqrt (∑ x : VectorSpace p, ‖extension j f x‖ ^ 2) ≤
        (p : ℝ) ^ (1 / 2 + e) *
          Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ))

/-- The lower bound of the conjecture (Knapp example on an isotropic line of the sphere). -/
def H3 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ p₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime),
    letI : NeZero p := ⟨hp.ne_zero⟩
    2 < p → p₀ ≤ p → ∀ theta : ℝ, 0 ≤ theta → theta ≤ 4 →
      flatExponent theta - e < worstExponent p theta

/-! ### Cutting a finite set into pieces of bounded size -/

/-- If every set with at most `M` points has `g`-mass at most `C`, then every set with at most
`n * M` points has `g`-mass at most `n * C`. -/
theorem sum_le_chunks {α : Type*} [DecidableEq α] (g : α → ℝ) (M : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ B : Finset α, B.card ≤ M → ∑ x ∈ B, g x ≤ C) :
    ∀ (n : ℕ) (E : Finset α), E.card ≤ n * M → ∑ x ∈ E, g x ≤ n * C := by
  intro n
  induction n with
  | zero =>
    intro E hE
    have h0 : E = ∅ := by simpa using hE
    simp [h0]
  | succ n ih =>
    intro E hE
    have hnC : (0 : ℝ) ≤ n * C := mul_nonneg (Nat.cast_nonneg n) hC
    by_cases hEM : E.card ≤ M
    · have h5 := h E hEM
      push_cast
      linarith
    · obtain ⟨B, hBE, hB⟩ := Finset.exists_subset_card_eq (by omega : M ≤ E.card)
      have h1 : (E \ B).card + B.card = E.card := Finset.card_sdiff_add_card_eq_card hBE
      have h2 : (n + 1) * M = n * M + M := by ring
      rw [h2] at hE
      have h3 : (E \ B).card ≤ n * M := by omega
      have h4 := ih (E \ B) h3
      have h5 := h B (by omega)
      have h6 : ∑ x ∈ E \ B, g x + ∑ x ∈ B, g x = ∑ x ∈ E, g x := Finset.sum_sdiff hBE
      push_cast
      linarith

/-! ### Real exponents -/

/-- For every `e > 0`, `2 ≤ p ^ e` for all large `p`. -/
theorem exists_two_le_rpow (e : ℝ) (he : 0 < e) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → (2 : ℝ) ≤ (p : ℝ) ^ e := by
  have h := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually_ge_atTop 2)
  exact ⟨N, fun p hp => hN p hp⟩

/-- The arithmetic of the propagation step: `n ≤ P ^ (theta - 2) + 1` pieces, each of mass
`(P ^ (e / 4) * s) ^ 2`, fit under `(P ^ ((theta - 2) / 2 + e / 2) * s) ^ 2` when `2 ≤ P ^ (e / 2)`. -/
theorem rpow_arith (P theta e s n : ℝ) (hP : 1 ≤ P) (ht : 2 ≤ theta) (h2 : 2 ≤ P ^ (e / 2))
    (hn : n ≤ P ^ (theta - 2) + 1) :
    n * (P ^ (e / 4) * s) ^ 2 ≤ (P ^ ((theta - 2) / 2 + e / 2) * s) ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hA1 : 1 ≤ P ^ ((theta - 2) / 2) := Real.one_le_rpow hP (by linarith)
  have hAA : P ^ (theta - 2) = P ^ ((theta - 2) / 2) * P ^ ((theta - 2) / 2) := by
    rw [← Real.rpow_add hP0]
    congr 1
    ring
  have hDD : P ^ (e / 2) = P ^ (e / 4) * P ^ (e / 4) := by
    rw [← Real.rpow_add hP0]
    congr 1
    ring
  have hAD : P ^ ((theta - 2) / 2 + e / 2) =
      P ^ ((theta - 2) / 2) * (P ^ (e / 4) * P ^ (e / 4)) := by
    rw [← hDD, Real.rpow_add hP0]
  rw [hAD]
  rw [hAA] at hn
  rw [hDD] at h2
  generalize P ^ ((theta - 2) / 2) = A at hA1 hn ⊢
  generalize P ^ (e / 4) = D at h2 ⊢
  have hA2 : 1 ≤ A * A := by nlinarith
  have h0 : 0 ≤ (D * s) ^ 2 := sq_nonneg _
  have h3 : A * A * 2 ≤ A * A * (D * D) := mul_le_mul_of_nonneg_left h2 (mul_self_nonneg A)
  calc n * (D * s) ^ 2 ≤ (A * A + 1) * (D * s) ^ 2 := mul_le_mul_of_nonneg_right hn h0
    _ ≤ (A * A * (D * D)) * (D * s) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h0
    _ = (A * (D * D) * s) ^ 2 := by ring

/-! ### From the critical scale to larger supports -/

/-- Propagation: the estimate for supports of size at most `p ^ 2` with exponent `e / 4` gives the
estimate for supports of size at most `p ^ theta`, `theta ≥ 2`, with exponent
`(theta - 2) / 2 + e / 2`, as soon as `2 ≤ p ^ (e / 2)`. -/
theorem chunk_bound {p : ℕ} [NeZero p] (hp1 : 1 < p) (j : ZMod p) (theta e : ℝ) (ht : 2 ≤ theta)
    (h2 : (2 : ℝ) ≤ (p : ℝ) ^ (e / 2))
    (h : ∀ E : Finset (VectorSpace p), E.card ≤ p ^ 2 → ∀ f : VectorSpace p → ℂ,
        Real.sqrt (∑ x ∈ E, ‖extension j f x‖ ^ 2) ≤
          (p : ℝ) ^ (e / 4) *
            Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ)))
    (E : Finset (VectorSpace p)) (hE : (E.card : ℝ) ≤ (p : ℝ) ^ theta) (f : VectorSpace p → ℂ) :
    Real.sqrt (∑ x ∈ E, ‖extension j f x‖ ^ 2) ≤
      (p : ℝ) ^ ((theta - 2) / 2 + e / 2) *
        Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ)) := by
  have hP1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1.le
  have hP0 : (0 : ℝ) < p := by linarith
  have hM0 : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos hP0 2
  obtain ⟨s, hs⟩ : ∃ s : ℝ,
      s = Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ)) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have hb0 : 0 ≤ (p : ℝ) ^ (e / 4) := (Real.rpow_pos_of_pos hP0 _).le
  have hC : ∀ B : Finset (VectorSpace p), B.card ≤ p ^ 2 →
      ∑ x ∈ B, ‖extension j f x‖ ^ 2 ≤ ((p : ℝ) ^ (e / 4) * s) ^ 2 := by
    intro B hB
    have hh := h B hB f
    rw [← hs] at hh
    exact (Real.sqrt_le_left (mul_nonneg hb0 hs0)).mp hh
  have hcard : E.card ≤ (E.card / p ^ 2 + 1) * p ^ 2 := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ _ (pow_pos (by omega : 0 < p) 2)).le
  have hchunk := sum_le_chunks (fun x => ‖extension j f x‖ ^ 2) (p ^ 2) _ (sq_nonneg _) hC
    (E.card / p ^ 2 + 1) E hcard
  have hsplit : (p : ℝ) ^ theta = (p : ℝ) ^ (theta - 2) * (p : ℝ) ^ 2 := by
    have h7 : (p : ℝ) ^ theta = (p : ℝ) ^ (theta - 2) * (p : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hP0]
      congr 1
      ring
    rw [Real.rpow_two] at h7
    exact h7
  have hn : ((E.card / p ^ 2 + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (theta - 2) + 1 := by
    have h8 : ((E.card / p ^ 2 : ℕ) : ℝ) ≤ (E.card : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
    rw [Nat.cast_pow] at h8
    have h9 : (E.card : ℝ) / (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (theta - 2) := by
      rw [div_le_iff₀ hM0, ← hsplit]
      exact hE
    push_cast
    linarith
  have hfin := rpow_arith (p : ℝ) theta e s _ hP1 ht h2 hn
  exact (Real.sqrt_le_left (mul_nonneg (Real.rpow_pos_of_pos hP0 _).le hs0)).mpr
    (hchunk.trans hfin)

/-! ### Upper bounds for the exponents -/

/-- An exponent `l ≥ 0` for which the localized estimate holds bounds `localizedExponent`. -/
theorem localizedExponent_le {p : ℕ} [NeZero p] (j : ZMod p) (theta l : ℝ) (hl : 0 ≤ l)
    (h : ∀ E : Finset (VectorSpace p), 0 < E.card → (E.card : ℝ) ≤ (p : ℝ) ^ theta →
      ∀ f : VectorSpace p → ℂ,
        Real.sqrt (∑ x ∈ E, ‖extension j f x‖ ^ 2) ≤
          (p : ℝ) ^ l * Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ))) :
    localizedExponent j theta ≤ l := by
  unfold localizedExponent
  refine csInf_le ⟨0, ?_⟩ ⟨hl, h⟩
  rintro a ⟨ha, -⟩
  exact ha

/-- A common bound for all nonzero radii bounds `worstExponent`. -/
theorem worstExponent_le {p : ℕ} [NeZero p] (theta c : ℝ) (hne : ∃ j : ZMod p, j ≠ 0)
    (h : ∀ j : ZMod p, j ≠ 0 → localizedExponent j theta ≤ c) : worstExponent p theta ≤ c := by
  unfold worstExponent
  obtain ⟨j0, hj0⟩ := hne
  refine csSup_le ⟨_, j0, hj0, rfl⟩ ?_
  rintro l ⟨j, hj, rfl⟩
  exact h j hj

/-- The upper half of the conjecture at one prime, from the estimate at scale `p ^ 2` and the
global `L²` estimate. -/
theorem upper_bound {p : ℕ} [NeZero p] (hp : p.Prime) (hgt : 2 < p) (e : ℝ) (he : 0 < e)
    (theta : ℝ)
    (h1 : ∀ j : ZMod p, j ≠ 0 → ∀ E : Finset (VectorSpace p), E.card ≤ p ^ 2 →
      ∀ f : VectorSpace p → ℂ,
        Real.sqrt (∑ x ∈ E, ‖extension j f x‖ ^ 2) ≤
          (p : ℝ) ^ (e / 4) *
            Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ)))
    (h2 : ∀ j : ZMod p, j ≠ 0 → ∀ f : VectorSpace p → ℂ,
      Real.sqrt (∑ x : VectorSpace p, ‖extension j f x‖ ^ 2) ≤
        (p : ℝ) ^ (1 / 2 + e / 2) *
          Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ)))
    (h4 : (2 : ℝ) ≤ (p : ℝ) ^ (e / 2)) :
    worstExponent p theta ≤ flatExponent theta + e / 2 := by
  have hp1 : 1 < p := by omega
  have hP1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1.le
  have : Fact p.Prime := ⟨hp⟩
  have hne : ∃ j : ZMod p, j ≠ 0 := ⟨1, one_ne_zero⟩
  refine worstExponent_le theta _ hne (fun j hj => ?_)
  rcases le_total theta 2 with ht2 | ht2
  · have hfl : 0 ≤ flatExponent theta := by
      unfold flatExponent
      exact le_min (le_max_right _ _) (by norm_num)
    refine (localizedExponent_le j theta (e / 4) (by linarith) ?_).trans (by linarith)
    intro E _ hE f
    refine h1 j hj E ?_ f
    have h5 : (E.card : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) :=
      hE.trans (Real.rpow_le_rpow_of_exponent_le hP1 ht2)
    rw [Real.rpow_two] at h5
    exact_mod_cast h5
  · rcases le_total theta 3 with ht3 | ht3
    · have hfl : (theta - 2) / 2 ≤ flatExponent theta := by
        unfold flatExponent
        exact le_min (le_max_left _ _) (by linarith)
      refine (localizedExponent_le j theta ((theta - 2) / 2 + e / 2) (by linarith) ?_).trans
        (by linarith)
      intro E _ hE f
      exact chunk_bound hp1 j theta e ht2 h4 (h1 j hj) E hE f
    · have hfl : 1 / 2 ≤ flatExponent theta := by
        unfold flatExponent
        refine le_min ?_ le_rfl
        exact le_trans (by linarith) (le_max_left ((theta - 2) / 2) 0)
      refine (localizedExponent_le j theta (1 / 2 + e / 2) (by linarith) ?_).trans (by linarith)
      intro E _ _ f
      refine le_trans (Real.sqrt_le_sqrt ?_) (h2 j hj f)
      exact Finset.sum_le_univ_sum_of_nonneg (fun x => by positivity)

/-- Conjecture 1.2 follows from the estimate at the critical scale `|E| ≤ p ^ 2` (`H1`), the
global `L²` estimate (`H2`) and the Knapp lower bound (`H3`). -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2606_03627.main := by
  intro h1 h2 h3 e he
  obtain ⟨p1, hp1⟩ := h1 (e / 4) (by linarith)
  obtain ⟨p2, hp2⟩ := h2 (e / 2) (by linarith)
  obtain ⟨p3, hp3⟩ := h3 e he
  obtain ⟨p4, hp4⟩ := exists_two_le_rpow (e / 2) (by linarith)
  refine ⟨max (max p1 p2) (max p3 p4), ?_⟩
  intro p hp hgt hge theta ht0 ht4
  have hge1 : p1 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge
  have hge2 : p2 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge
  have hge3 : p3 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge
  have hge4 : p4 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hge
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlow : flatExponent theta - e < worstExponent p theta :=
    hp3 p hp hgt hge3 theta ht0 ht4
  have hup : worstExponent p theta ≤ flatExponent theta + e / 2 :=
    upper_bound hp hgt e he theta (hp1 p hp hgt hge1) (hp2 p hp hgt hge2) (hp4 p hge4)
  change |worstExponent p theta - flatExponent theta| < e
  rw [abs_lt]
  constructor <;> linarith

/-- The conjecture gives `H3` back. -/
theorem H3_of_conjecture (h : type_of% @OMA.S_arxiv_2606_03627.main) : H3 := by
  intro e he
  obtain ⟨p₀, hp₀⟩ := h e he
  refine ⟨p₀, fun p hp hgt hge theta ht0 ht4 => ?_⟩
  have h1 := hp₀ p hp hgt hge theta ht0 ht4
  rw [abs_lt] at h1
  linarith [h1.1]

end OMA.R_arxiv_2606_03627_R1
