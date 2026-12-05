import Mathlib

/-!
# Rendezvous problem

Source: https://en.wikipedia.org/wiki/Rendezvous_problem
Credit: @journeyseeker29-dotcom

The Wikipedia article poses the informal park-meeting problem and names
Alpern's 1995 continuous formalisation (SIAM J. Control Optim. 33:673-683)
as the mathematical form of the question. It does not isolate a single
numerical conjecture. We take the standard open reading of that
formalisation on the circle (the compact space used to illustrate the
1995 model; listed as still open in Alpern, Ten Open Problems in
Rendezvous Search): two indistinguishable unit-speed agents are placed
independently and uniformly on the unit circle, with no common notion of
direction, and must use the same mixed strategy. The open problem is to
determine the least expected meeting time. Alpern conjectures that the
COHATO (coin half tour) strategy is optimal: each agent repeatedly travels
at unit speed to the antipode, independently choosing a direction
uniformly at random on every half-tour of length 1/2.

The discrete Anderson-Weber problem on n labelled locations, also
mentioned on the source page, is not formalised here: the n=3 case is
settled, and the original conjecture is now known to fail for every
n ≥ 4, so stating it as a target would not be an honest open problem.
The related line problem is already the content of
opg-rendezvous-on-a-line and is not repeated.

The binary-digit presentation of COHATO is equivalent to an infinite
sequence of fair coins. On any compact time interval only finitely many
bits affect the path, so the map from [0, 1] to routes is continuous in
the compact-open topology and the law below is a Borel mixed strategy.
-/

open MeasureTheory
open scoped ENNReal NNReal Classical

namespace OMA.S_wp_rendezvous_problem

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- A path in a player's local coordinates, with shared time zero and maximum speed one. -/
abbrev Route := { f : C(ℝ≥0, ℝ) // f 0 = 0 ∧ LipschitzWith 1 f }

local instance : MeasurableSpace Route := borel Route

/-- First coincidence of two oriented paths on the unit circle. An empty infimum is infinity. -/
noncomputable def firstHit (s u : UnitAddCircle) (a b : ℝ) (f g : Route) : ℝ≥0∞ :=
  ⨅ t : { t : ℝ≥0 // s + (a * f.val t : UnitAddCircle) = u + (b * g.val t : UnitAddCircle) },
    (t.val : ℝ≥0∞)

/-- Nature independently orients each local frame and places both players uniformly. -/
noncomputable def expectedMeetingTime (f g : Route) : ℝ≥0∞ :=
  ∫⁻ q : UnitAddCircle × UnitAddCircle,
    (firstHit q.1 q.2 1 1 f g + firstHit q.1 q.2 1 (-1) f g +
      firstHit q.1 q.2 (-1) 1 f g + firstHit q.1 q.2 (-1) (-1) f g) / 4
    ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)

/-- The two agents independently sample paths from the same probability law. -/
noncomputable def expectedTime (μ : Measure Route) : ℝ≥0∞ :=
  ∫⁻ p : Route × Route, expectedMeetingTime p.1 p.2 ∂(μ.prod μ)

/-- Least expected meeting time over symmetric mixed strategies. -/
noncomputable def rendezvousValue : ℝ≥0∞ :=
  ⨅ μ : { μ : Measure Route // IsProbabilityMeasure μ }, expectedTime μ.val

/-- Binary digits of a real; they are fair independent coins when the real is uniform on [0, 1]. -/
noncomputable def bit (x : ℝ) (n : ℕ) : Bool :=
  decide (1 / 2 ≤ Int.fract (x * (2 : ℝ) ^ n))

/-- Sign of the n-th half-tour. -/
def dir (σ : ℕ → Bool) (n : ℕ) : ℝ :=
  if σ n then 1 else -1

def abs_dir (σ : ℕ → Bool) (n : ℕ) : |dir σ n| = 1 := by
  cases hσ : σ n <;> simp [dir, hσ]

/-- The number of completed half-tours of length 1/2 by time t. -/
noncomputable def halfTours (t : ℝ≥0) : ℕ :=
  ⌊((2 : ℝ) * t)⌋₊

def halfTours_bounds (t : ℝ≥0) :
    (halfTours t : ℝ) / 2 ≤ (t : ℝ) ∧ (t : ℝ) < (halfTours t : ℝ) / 2 + 1 / 2 := by
  have hle : (halfTours t : ℝ) ≤ 2 * (t : ℝ) := Nat.floor_le (by positivity)
  have hlt : (2 : ℝ) * (t : ℝ) < (halfTours t : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor <;> linarith

noncomputable def prefixSum (σ : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, dir σ i * (1 / 2 : ℝ)

/-- Local coordinate of the COHATO path with coin sequence σ. -/
noncomputable def cohatoCoord (σ : ℕ → Bool) (t : ℝ≥0) : ℝ :=
  prefixSum σ (halfTours t) + dir σ (halfTours t) * ((t : ℝ) - (halfTours t : ℝ) / 2)

def cohatoCoord_zero (σ : ℕ → Bool) : cohatoCoord σ 0 = 0 := by
  simp [cohatoCoord, prefixSum, halfTours, dir]

def abs_sum_dir_le (σ : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    |∑ i ∈ Finset.Ico m n, dir σ i * (1 / 2 : ℝ)| ≤ (n - m : ℝ) / 2 := by
  have hcard : ((Finset.Ico m n).card : ℝ) = (n : ℝ) - m := by
    rw [Nat.card_Ico, Nat.cast_sub hmn]
  calc
    |∑ i ∈ Finset.Ico m n, dir σ i * (1 / 2 : ℝ)|
        ≤ ∑ i ∈ Finset.Ico m n, |dir σ i * (1 / 2 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.Ico m n, (1 / 2 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_dir σ i, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), one_mul]
    _ = (Finset.Ico m n).card • (1 / 2 : ℝ) := Finset.sum_const (1 / 2 : ℝ)
    _ = ((n : ℝ) - m) / 2 := by
        rw [nsmul_eq_mul, hcard]
        ring

def cohatoCoord_lipschitz (σ : ℕ → Bool) : LipschitzWith 1 (cohatoCoord σ) :=
  LipschitzWith.mk_one fun s t => by
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm (x := s)]
      exact this t s (le_of_not_ge hst)
    have hsR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
    have k_le : halfTours s ≤ halfTours t :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left hsR (by positivity))
    have hsB := halfTours_bounds s
    have htB := halfTours_bounds t
    have hdist : dist s t = (t : ℝ) - s := by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsR)]
    rw [Real.dist_eq, abs_sub_comm, hdist]
    set ks := halfTours s
    set kt := halfTours t
    have hsplit :
        cohatoCoord σ t - cohatoCoord σ s =
          (∑ i ∈ Finset.Ico ks kt, dir σ i * (1 / 2 : ℝ)) +
              dir σ kt * ((t : ℝ) - (kt : ℝ) / 2) -
                dir σ ks * ((s : ℝ) - (ks : ℝ) / 2) := by
      simp [cohatoCoord, prefixSum, ks, kt, Finset.sum_Ico_eq_sub _ k_le]
      ring
    by_cases hkt : ks = kt
    · have hempty : Finset.Ico ks kt = ∅ := by
        simp [hkt]
      have hform : cohatoCoord σ t - cohatoCoord σ s = dir σ ks * ((t : ℝ) - s) := by
        rw [hsplit, hempty, hkt, Finset.sum_empty]
        ring
      rw [hform, abs_mul, abs_dir σ ks, one_mul, abs_of_nonneg (sub_nonneg.mpr hsR)]
    · have hlt : ks < kt := lt_of_le_of_ne k_le hkt
      have hsucc : ks + 1 ≤ kt := Nat.succ_le_iff.mpr hlt
      have hIco :
          (∑ i ∈ Finset.Ico ks kt, dir σ i * (1 / 2 : ℝ)) =
            dir σ ks * (1 / 2 : ℝ) +
              ∑ i ∈ Finset.Ico (ks + 1) kt, dir σ i * (1 / 2 : ℝ) := by
        have hunion : Finset.Ico ks kt = insert ks (Finset.Ico (ks + 1) kt) := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_Ico]
          constructor
          · intro ⟨hmi, hin⟩
            rcases Nat.eq_or_lt_of_le hmi with hi | hi
            · exact Or.inl hi.symm
            · exact Or.inr ⟨Nat.succ_le_iff.mpr hi, hin⟩
          · rintro (rfl | ⟨hmi, hin⟩)
            · exact ⟨le_rfl, hlt⟩
            · exact ⟨Nat.le_of_succ_le hmi, hin⟩
        have hnot : ks ∉ Finset.Ico (ks + 1) kt := by
          simp [Finset.mem_Ico]
        rw [hunion, Finset.sum_insert hnot]
      have hrewrite :
          cohatoCoord σ t - cohatoCoord σ s =
            dir σ ks * (((ks : ℝ) + 1) / 2 - s) +
              (∑ i ∈ Finset.Ico (ks + 1) kt, dir σ i * (1 / 2 : ℝ)) +
                dir σ kt * ((t : ℝ) - (kt : ℝ) / 2) := by
        rw [hsplit, hIco]
        ring
      have h1 : 0 ≤ ((ks : ℝ) + 1) / 2 - s := by linarith [hsB]
      have h2 : 0 ≤ (t : ℝ) - (kt : ℝ) / 2 := by linarith [htB]
      have hmid : |∑ i ∈ Finset.Ico (ks + 1) kt, dir σ i * (1 / 2 : ℝ)| ≤
          ((kt : ℝ) - ((ks : ℝ) + 1)) / 2 := by
        simpa [Nat.cast_add, Nat.cast_one] using abs_sum_dir_le σ hsucc
      have hbound :
          |cohatoCoord σ t - cohatoCoord σ s| ≤
            (((ks : ℝ) + 1) / 2 - s) + ((kt : ℝ) - ((ks : ℝ) + 1)) / 2 +
              ((t : ℝ) - (kt : ℝ) / 2) := by
        rw [hrewrite]
        refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
        · rw [abs_mul, abs_dir σ ks, one_mul, abs_of_nonneg h1]
        · exact hmid
        · rw [abs_mul, abs_dir σ kt, one_mul, abs_of_nonneg h2]
      linarith [hbound]

/-- The COHATO path determined by a sequence of independent fair coin tosses. -/
noncomputable def cohatoRoute (σ : ℕ → Bool) : Route :=
  ⟨⟨cohatoCoord σ, (cohatoCoord_lipschitz σ).continuous⟩,
    ⟨cohatoCoord_zero σ, cohatoCoord_lipschitz σ⟩⟩

/-- Expected meeting time when both agents play COHATO, sampled by binary digits of uniforms. -/
noncomputable def cohatoExpectedTime : ℝ≥0∞ :=
  ∫⁻ x in Set.Icc (0 : ℝ) 1, ∫⁻ y in Set.Icc (0 : ℝ) 1,
    expectedMeetingTime (cohatoRoute (bit x)) (cohatoRoute (bit y))

/-- Alpern's COHATO strategy is optimal for symmetric rendezvous on the unit circle. -/
theorem main : rendezvousValue = cohatoExpectedTime := by
  sorry

end OMA.S_wp_rendezvous_problem
