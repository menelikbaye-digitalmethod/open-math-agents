import Mathlib

/-!
# A robust version of Harper's theorem

Source: https://mathoverflow.net/questions/391380

The main question includes the polynomial-factor hypothesis. We interpret the
asymptotic conditions along sequences of sets and radii indexed by dimension.
A bound of poly(n) is witnessed by a constant times a fixed power of n.
-/

open Filter
open scoped Asymptotics

namespace OMA.S_mo_391380

abbrev Cube (n : ℕ) := Fin n → Bool

def hammingBall {n : ℕ} (x : Cube n) (r : ℕ) : Finset (Cube n) :=
  Finset.univ.filter fun y => hammingDist x y ≤ r

def neighborhood {n : ℕ} (S : Finset (Cube n)) (r : ℕ) : Finset (Cube n) :=
  S.biUnion fun x => hammingBall x r

noncomputable def minimumNeighborhood (n k r : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ T : Finset (Cube n), T.card = k ∧ (neighborhood T r).card = v}

noncomputable def minimumBallRadius (n k : ℕ) : ℕ :=
  sInf {r : ℕ | k ≤ (hammingBall (fun _ : Fin n => false) r).card}

theorem main :
    ∀ (S : (n : ℕ) → Finset (Cube n)) (r : ℕ → ℕ),
    (∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ᶠ (n : ℕ) in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
        C * (n : ℝ) ^ d * (minimumNeighborhood n (S n).card (r n) : ℝ)) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ≤ (r n : ℝ)) →
    (∀ᶠ (n : ℕ) in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
      (2 : ℝ) ^ ((99 / 100 : ℝ) * (n : ℝ))) →
    ∃ (centers : (n : ℕ) → Finset (Cube n)) (exponent radiusSlack : ℕ → ℕ),
      ((fun n => (exponent n : ℝ)) =o[atTop] (fun n => (n : ℝ))) ∧
      ((fun n => (radiusSlack n : ℝ)) =o[atTop] (fun n => (n : ℝ))) ∧
      ∀ᶠ (n : ℕ) in atTop,
        (centers n).card ≤ 2 ^ exponent n ∧
        99 * (S n).card ≤
          100 * ((S n) ∩ neighborhood (centers n)
            (minimumBallRadius n (S n).card + radiusSlack n)).card := by
  sorry

end OMA.S_mo_391380
