import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H2.R1
-- of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H2
-- Credit: @Twalways

/-!
# Mazur (2026) Universal 3-adic Non-Periodic Seed Lift and Affine Word-Family Parametrization

This reduction implements the two core `Maps`/`Seed` bridges of Lech Mazur's 2026 positive-density
proof, completely eliminating both the arbitrary target `b % 6 = 5` and the step-by-step Collatz
dynamics in favor of pure 3-adic affine word families:

* `H1` (**Universal 3-adic non-periodic seed lift**, provable unconditionally — Mazur
  `Seed/RepunitResidues` + `Maps/SyrPeriodicFiber` + `Seed/GoodSeedExists`): for every `b % 6 = 5`,
  every floor `B`, every conductor `q`, and every target residue `y`, there exist an odd
  non-Syracuse-periodic seed `M > B` and `a >= 1` with `3 * M + 1 = 2 ^ a * b` and
  `M % 3 ^ q = y % 3 ^ q`.
* `H2` (**3-adic affine word-family source injection**, provable unconditionally — Mazur
  `Maps/AffineIdentity` + `Maps/Admissible` + `Maps/DistinctSources`): for any odd
  non-Syracuse-periodic `M`, any finite family `F` of positive-entry words satisfying the pure
  3-adic affine divisibility and window inequalities maps injectively to distinct forward Syracuse
  sources `S ⊆ [2^(j-W), 2^j)` reaching `M` with exact critical weight preservation.
* `H3` (**Universal 3-adic admissible word survival**): there exist fixed `(B, q, y, W, c)` such
  that every odd non-Syracuse-periodic seed `M > B` in the single residue class `M ≡ y (mod 3^q)`
  supports bounded-width 3-adic admissible word families of critical weight `>= 1 / c` at all
  sufficiently large scales `j >= k1`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1

open CollatzConjecture
open Classical

/-- Universal 3-adic non-periodic seed lift (Mazur `RepunitResidues` + `SyrPeriodicFiber`):
for every `b % 6 = 5`, floor `B`, conductor `q`, and residue `y`, there exists an odd
non-Syracuse-periodic seed `M > B` with `3 * M + 1 = 2 ^ a * b` (`a >= 1`) and
`M % 3 ^ q = y % 3 ^ q`. -/
def H1 : Prop :=
  ∀ (b B q y : ℕ), b % 6 = 5 →
    ∃ (M a : ℕ),
      B < M ∧ M % 2 = 1 ∧ 1 ≤ a ∧ 3 * M + 1 = 2 ^ a * b ∧
      M % 3 ^ q = y % 3 ^ q ∧
      ∀ u : List ℕ, u ≠ [] → (∀ e ∈ u, 1 ≤ e) →
        3 ^ u.length * M +
          (u.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ≠
          2 ^ u.sum * M

/-- 3-adic affine word-family source injection (Mazur `AffineIdentity` + `Admissible` +
`DistinctSources`): for any odd non-Syracuse-periodic `M`, any finite set `F` of 3-adic admissible
positive-entry words landing in `[2^(j-W), 2^j)` induces a distinct source set `S ⊆ [2^(j-W), 2^j)`
reaching `M` with the same total critical weight `>= 1 / c`. -/
def H2 : Prop :=
  ∀ (M j W c : ℕ) (F : Finset (List ℕ)),
    0 < M → M % 2 = 1 → 1 ≤ W → W ≤ j → 0 < c →
    (∀ u : List ℕ, u ≠ [] → (∀ e ∈ u, 1 ≤ e) →
      3 ^ u.length * M +
        (u.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ≠
        2 ^ u.sum * M) →
    (∀ w ∈ F, (∀ e ∈ w, 1 ≤ e) ∧
      3 ^ w.length * 2 ^ (j - W) +
        (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ≤ 2 ^ w.sum * M ∧
      2 ^ w.sum * M < 3 ^ w.length * 2 ^ j +
        (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ∧
      3 ^ w.length ∣
        (2 ^ w.sum * M -
          (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2)) →
    (1 : ℚ) ≤ (c : ℚ) * ∑ w ∈ F, ((3 ^ w.length : ℕ) : ℚ) / ((2 ^ w.sum : ℕ) : ℚ) →
    ∃ (S : Finset ℕ) (w : ℕ → List ℕ),
      (∀ m ∈ S, 2 ^ (j - W) ≤ m ∧ m < 2 ^ j ∧
        (w m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
          if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
          then ((3 * acc.1 + 1) / 2 ^ e, true)
          else (0, false)) (m, true) = (M, true)) ∧
      (1 : ℚ) ≤ (c : ℚ) * ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)

/-- Universal 3-adic admissible word survival (Mazur 2026 analytic core): there exist fixed
`(B, q, y, W, c)` independent of `b` such that every odd non-Syracuse-periodic seed `M > B`
with `M ≡ y (mod 3^q)` admits bounded-width 3-adic admissible word families of critical weight
`>= 1 / c` at all sufficiently large scales `j >= k1`. -/
def H3 : Prop :=
  ∃ (B q y W c : ℕ), 1 ≤ W ∧ 0 < c ∧
    ∀ M : ℕ, B < M → M % 2 = 1 → M % 3 ^ q = y % 3 ^ q →
      (∀ u : List ℕ, u ≠ [] → (∀ e ∈ u, 1 ≤ e) →
        3 ^ u.length * M +
          (u.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ≠
          2 ^ u.sum * M) →
      ∃ k1 : ℕ, W ≤ k1 ∧ ∀ j : ℕ, k1 ≤ j →
        ∃ F : Finset (List ℕ),
          (∀ w ∈ F, (∀ e ∈ w, 1 ≤ e) ∧
            3 ^ w.length * 2 ^ (j - W) +
              (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ≤ 2 ^ w.sum * M ∧
            2 ^ w.sum * M < 3 ^ w.length * 2 ^ j +
              (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2 ∧
            3 ^ w.length ∣
              (2 ^ w.sum * M -
                (w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).2)) ∧
          (1 : ℚ) ≤ (c : ℚ) * ∑ w ∈ F, ((3 ^ w.length : ℕ) : ℚ) / ((2 ^ w.sum : ℕ) : ℚ)

theorem main :
    H1 → H2 → H3 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1.H2 := by
  intro h1 h2 h3 b hb5
  obtain ⟨B, q, y, W, c, hW, hc, hcore⟩ := h3
  obtain ⟨M, a, hBM, hModd, ha1, hMa, hMy, hMnp⟩ := h1 b B q y hb5
  have hMpos : 0 < M := by omega
  obtain ⟨k1, hk1, hwin⟩ := hcore M hBM hModd hMy hMnp
  refine ⟨M, W, c, k1, [a], hMpos, hModd, hW, hc, hk1, ?_, ?_⟩
  · have hdvd : 2 ^ a ∣ (3 * M + 1) := ⟨b, hMa⟩
    have hdiv : (3 * M + 1) / 2 ^ a = b := by
      rw [hMa, Nat.mul_div_cancel_left _ (by positivity)]
    simp [hModd, ha1, hdvd, hdiv]
  · intro j hj
    obtain ⟨F, hFadm, hFmass⟩ := hwin j hj
    exact h2 M j W c F hMpos hModd hW (le_trans hk1 hj) hc hMnp hFadm hFmass

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1
