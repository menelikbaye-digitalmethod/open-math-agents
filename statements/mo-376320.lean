import Mathlib

/-!
# Extremality of the Plancherel state on differential posets

Source: https://mathoverflow.net/questions/376320 (Jeanne Scott).
Credit: @MattGaiser

A 1-differential poset has finite ranks and a unique bottom. Each finite rank is
labelled by Fin of its cardinality. The edge relation is its cover relation.
The predecessor condition makes every vertex reachable from the unique bottom;
the differential condition states that common upper covers equal common lower
covers for distinct vertices, and that each vertex has one more upper than lower
cover. Conversely, the transitive closure of such a graded graph gives a
1-differential poset. Thus these labels and the Boolean edge relation change no
quantifiers or cases in the question.

The recursive dimension counts saturated chains from the bottom. The state is
that number divided by the rank factorial. Harmonicity sums over upper covers,
and main states exactly the extremality condition in the question for every
such poset and every pair of normalized nonnegative harmonic functions.
-/

open Finset
namespace OMA.S_mo_376320

structure DifferentialGraph where
  width : ℕ → ℕ
  root : width 0 = 1
  edge : (n : ℕ) → Fin (width n) → Fin (width (n + 1)) → Bool
  predecessor : ∀ n (x : Fin (width (n+1))), ∃ y : Fin (width n), edge n y x
  differential : ∀ (n : ℕ) (x y : Fin (width n)),
    ((univ : Finset (Fin (width (n+1)))).filter (fun z => edge n x z ∧ edge n y z)).card =
      (match n with
       | 0 => 0
       | k+1 => ((univ : Finset (Fin (width k))).filter
          (fun z => edge k z x ∧ edge k z y)).card) + if x = y then 1 else 0

noncomputable def dimension (P : DifferentialGraph) : (n : ℕ) → Fin (P.width n) → ℕ
  | 0, _ => 1
  | n+1, x => ∑ y : Fin (P.width n), if P.edge n y x then dimension P n y else 0

noncomputable def plancherel (P : DifferentialGraph) (n : ℕ) (x : Fin (P.width n)) : ℝ :=
  (dimension P n x : ℝ) / n.factorial

def Harmonic (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ) : Prop :=
  ∀ n x, f n x = ∑ y : Fin (P.width (n+1)), if P.edge n x y then f (n+1) y else 0


def normalized (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ) : Prop :=
  ∀ x : Fin (P.width 0), f 0 x = 1

def nonnegative (P : DifferentialGraph) (f : (n : ℕ) → Fin (P.width n) → ℝ) : Prop :=
  ∀ n x, 0 ≤ f n x

theorem main : ∀ (P : DifferentialGraph) (f g : (n : ℕ) → Fin (P.width n) → ℝ)
    (s : ℝ), 0 < s → s < 1 → normalized P f → normalized P g →
    nonnegative P f → nonnegative P g → Harmonic P f → Harmonic P g →
    (∀ n x, plancherel P n x = s * f n x + (1-s) * g n x) →
    (∀ n x, plancherel P n x = f n x ∧ plancherel P n x = g n x) := by
  sorry

end OMA.S_mo_376320
