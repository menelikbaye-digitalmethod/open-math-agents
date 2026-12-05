import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Coupling simple point processes by thinning the upper history

MathOverflow question https://mathoverflow.net/questions/446314/stochastic-domination-and-coupling-of-point-processes-with-random-intensity

Let the two predictable conditional intensities be given by measurable functions
of the calendar time and their own strictly earlier point histories. Whenever
the lower history is contained in the upper history, assume its intensity is
nonnegative and at most the upper intensity. Start with an ordered initial
history, for example two empty histories.

Start from a realization of the specified upper nonexplosive simple process.
Independently mark its ordered points with uniforms on [0,1). At each upper
point t put it in the lower process precisely when its mark is below the ratio
of the lower to the upper intensity at t, evaluated on the two strict pasts.
Use ratio zero when the upper rate is zero. Local finiteness makes recursion
well defined on each bounded interval, and the result for an initial portion
of a list is unaffected by its future points. The same accepted point is
inserted in both histories, which proves inclusion of point locations, then
count domination on each measurable set of times.

In the filtration consisting of the upper history and its revealed labels,
the marked upper compensator is the upper intensity times calendar time and
uniform mark measure. Integrating an arbitrary predictable test value over
the acceptance region gives the lower intensity multiplied by that test
value. The complement has the difference of the two rates. Since the retained
rate is a function of the lower past, it is also its intensity in the lower
natural filtration, by the compensator characterization with lower-predictable
test functions. The assumed characterization by conditional intensity now
identifies the lower marginal law. This construction uses the given upper
process, so it applies without a common deterministic or local uniform bound
on rates, and establishes pathwise inclusion directly.

The formal claims check the recursion, inclusion on arbitrary prefixes, the
legality of every acceptance probability, and the exact two compensator
integrands. Independent marking of a point process and the compensator
characterization of its law are the classical inputs. See Brandt and Last for
general comparison by stochastic intensities
(https://doi.org/10.1002/mana.19941670103), and Last for coupling by compensators
(https://doi.org/10.1016/S0304-4149(96)00110-X).

For the Cox example in the question, use the common external Markov path and
apply the same mark rule conditional on that path. The two compensator
calculations then use its calendar-time rates. More generally, an exogenous
environment can be included whenever the ordering is available for the
coupled environments and the given upper compensator remains valid in their
common filtration.
-/

namespace OMA.S_mo_446314

noncomputable section

open Set MeasureTheory

abbrev History := List ℝ
abbrev Rates := ℝ → History → ℝ
abbrev Pair := History × History
abbrev Mark := ℝ × ℝ

def OrderedRates (lower upper : Rates) : Prop :=
  ∀ t (lo hi : History), lo.Sublist hi → (∀ s ∈ hi, s < t) →
    0 ≤ lower t lo ∧ lower t lo ≤ upper t hi

def retained (lower upper : Rates) (state : Pair) (mark : Mark) : Prop :=
  mark.2 ∈ Ico 0 (lower mark.1 state.1 / upper mark.1 state.2)

def push (lower upper : Rates) (state : Pair) (mark : Mark) : Pair := by
  classical
  exact (if retained lower upper state mark then mark.1 :: state.1 else state.1,
    mark.1 :: state.2)

def Precedes (t : ℝ) (h : History) : Prop :=
  ∀ s ∈ h, s < t

def Consecutive : History → List Mark → Prop
  | _, [] => True
  | upper, mark :: marks => Precedes mark.1 upper ∧ Consecutive (mark.1 :: upper) marks

theorem main :
    (∀ (lower upper : Rates) (state : Pair) (marks : List Mark), state.1.Sublist state.2 →
      ∀ j : ℕ, let result := (marks.take j).foldl (push lower upper) state
        result.1.Sublist result.2 ∧
        result.2 = ((marks.take j).map Prod.fst).reverse ++ state.2 ∧
        (∀ t ∈ result.1, t ∈ ((marks.take j).map Prod.fst).reverse ++ state.2) ∧
        ∀ p : ℝ → Bool, result.1.countP p ≤ result.2.countP p) ∧
    (∀ (lower upper : Rates), OrderedRates lower upper →
      ∀ (state : Pair), state.1.Sublist state.2 →
      ∀ (marks : List Mark), Consecutive state.2 marks →
      ∀ j m, marks[j]? = some m →
        let before := (marks.take j).foldl (push lower upper) state
        before.1.Sublist before.2 ∧ Precedes m.1 before.2 ∧
        0 ≤ lower m.1 before.1 / upper m.1 before.2 ∧
        lower m.1 before.1 / upper m.1 before.2 ≤ 1) ∧
    (∀ (lower upper : Rates), OrderedRates lower upper →
      ∀ (state : Pair), state.1.Sublist state.2 →
      ∀ t c : ℝ, Precedes t state.2 →
      (∫ u in Ico (0 : ℝ) 1,
        {u : ℝ | retained lower upper state (t, u)}.indicator (fun _ => upper t state.2 * c) u) =
        lower t state.1 * c ∧
      (∫ u in Ico (0 : ℝ) 1,
        {u : ℝ | ¬ retained lower upper state (t, u)}.indicator (fun _ => upper t state.2 * c) u) =
        (upper t state.2 - lower t state.1) * c) := by
  sorry

end

end OMA.S_mo_446314
