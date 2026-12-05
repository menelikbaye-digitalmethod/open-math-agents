import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2
-- Credit: @Twalways

/-!
# Mazur (2026) Dyadic Window-to-Shell Compression and Good-Seed Lift

In Mazur's 2026 positive-density proof (`R3.H2`), two structural reductions precede the
transfer-operator / Fourier-decay analysis:

1. **Good-seed lift (`b ↦ M`)**: instead of building inverse Syracuse trajectories directly from
   an arbitrary target `b % 6 = 5`, one first lifts `b` to a favorable odd seed `M` equipped with
   a valid forward Syracuse trajectory `w0` to `b` (e.g. a single step `3*M + 1 = 2^a * b`).
2. **Bounded-width window compression (`[2^(j-W), 2^j) ↦ [2^(k-1), 2^k)`)**: Mazur's terminal
   source window (`Terminal/SourceWindow`) lands sources inside a fixed-width interval `[X, 32X)`
   (width `W = 5`), rather than a single dyadic shell `[2^(k-1), 2^k)`.

We separate these two completely general structural steps from the analytic terminal-mass core:

* `H1` (**Window-to-shell compression & seed-lift theorem**, provable unconditionally):
  for any odd seed `M` with a valid Syracuse path `w0` to `b` (`b % 6 = 5`), if every large
  width-`W` window `[2^(j-W), 2^j)` supports a finite source set reaching `M` of total critical
  weight `>= 1 / c`, then every large exact dyadic shell `[2^(k-1), 2^k)` supports a finite
  source set reaching `b` of total critical weight `>= 1 / c0`.
* `H2` (**Good-seed existence & bounded-width critical Syracuse weight survival**):
  for every `b % 6 = 5`, there exist an odd seed `M` reaching `b` via a valid forward Syracuse
  trajectory `w0` and a bounded window width `W >= 1` whose windows `[2^(j-W), 2^j)` retain
  total critical Syracuse weight `>= 1 / c`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1

open CollatzConjecture
open Classical

/-- Unconditional dyadic window-to-shell compression and seed-lift theorem: lifts any bounded-width
source window family `[2^(j-W), 2^j)` targeting an odd seed `M` (which reaches `b % 6 = 5` via `w0`)
to an exact dyadic-shell source family `[2^(k-1), 2^k)` targeting `b` with constant weight loss. -/
def H1 : Prop :=
  ∀ (b M W c k1 : ℕ) (w0 : List ℕ),
    b % 6 = 5 → 0 < M → M % 2 = 1 → 1 ≤ W → 0 < c → W ≤ k1 →
    w0.foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
      if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
      then ((3 * acc.1 + 1) / 2 ^ e, true)
      else (0, false)) (M, true) = (b, true) →
    (∀ j : ℕ, k1 ≤ j →
      ∃ (S : Finset ℕ) (w : ℕ → List ℕ),
        (∀ m ∈ S, 2 ^ (j - W) ≤ m ∧ m < 2 ^ j ∧
          (w m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
            if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
            then ((3 * acc.1 + 1) / 2 ^ e, true)
            else (0, false)) (m, true) = (M, true)) ∧
        (1 : ℚ) ≤ (c : ℚ) * ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)) →
    ∃ c0 k0 : ℕ, 0 < c0 ∧ 1 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k →
      ∃ (S' : Finset ℕ) (w' : ℕ → List ℕ),
        (∀ m ∈ S', 2 ^ (k - 1) ≤ m ∧ m < 2 ^ k ∧
          (w' m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
            if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
            then ((3 * acc.1 + 1) / 2 ^ e, true)
            else (0, false)) (m, true) = (b, true)) ∧
        (1 : ℚ) ≤ (c0 : ℚ) * ∑ m ∈ S', ((3 ^ (w' m).length : ℕ) : ℚ) / ((2 ^ (w' m).sum : ℕ) : ℚ)

/-- Mazur (2026) good-seed existence and bounded-width terminal mass survival: for every `b % 6 = 5`,
there exist an odd seed `M` reaching `b` via a valid forward Syracuse path `w0` and a fixed window
width `W >= 1` such that every large window `[2^(j-W), 2^j)` supports a finite source family
reaching `M` of total critical Syracuse weight at least `1 / c`. -/
def H2 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ (M W c k1 : ℕ) (w0 : List ℕ),
      0 < M ∧ M % 2 = 1 ∧ 1 ≤ W ∧ 0 < c ∧ W ≤ k1 ∧
      w0.foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
        if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
        then ((3 * acc.1 + 1) / 2 ^ e, true)
        else (0, false)) (M, true) = (b, true) ∧
      ∀ j : ℕ, k1 ≤ j →
        ∃ (S : Finset ℕ) (w : ℕ → List ℕ),
          (∀ m ∈ S, 2 ^ (j - W) ≤ m ∧ m < 2 ^ j ∧
            (w m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
              if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
              then ((3 * acc.1 + 1) / 2 ^ e, true)
              else (0, false)) (m, true) = (M, true)) ∧
          (1 : ℚ) ≤ (c : ℚ) * ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4.H2 := by
  intro h1 h2 b hb5
  obtain ⟨M, W, c, k1, w0, hMpos, hModd, hW, hc, hk1, hw0, hwin⟩ := h2 b hb5
  exact h1 b M W c k1 w0 hb5 hMpos hModd hW hc hk1 hw0 hwin

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1
