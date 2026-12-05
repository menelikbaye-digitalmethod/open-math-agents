import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Product-measure domination for a stationary alternating renewal process

Source: https://mathoverflow.net/questions/65931/renewal-process-domination-by-product-measure

Write α for the probability of continuing a zero-run and β for the survival parameter
of the geometric upper bound on a one-run. The gaps between successive zeros equal
one with probability α. Otherwise they equal one plus the intervening one-run length.
For 0 < α ≤ 1 and 0 ≤ β < 1, the stationary zero set contains an iid Bernoulli set of
some positive density δ. Taking complements gives the requested Bernoulli upper bound
on the ones. If α is zero the absence of adjacent zeros makes any positive density δ
impossible.

The first conjunct formalizes the thinning mechanism for integer gap laws. It uses the
exponential convergence of the renewal mass as an input. The second conjunct checks
that the alternating-run law has positive unit mass and the finite-mean normalization.
The third gives the two-site obstruction when zeros are isolated.

To obtain the exponential input for the alternating-run law, its geometric upper bound
makes the gap generating function G analytic on a disk of radius greater than one.
Nonnegativity and the positive unit mass imply that G(z)=1 on the closed unit disk
only at z=1, where the root of 1-G is simple. The renewal generating function
1/(1-G(z)) minus c/(1-z), with c the reciprocal mean gap, therefore extends analytically
to a strictly larger disk. Its Taylor coefficients decay geometrically by Cauchy's bound.
The code checks the thinning construction and finite-word Bernoulli probabilities.
A coupling on the two-sided stationary process follows by taking a subsequential limit
of the finite-window laws on the compact space of pairs of binary sequences.
-/

namespace OMA.S_mo_65931

noncomputable section

open scoped BigOperators Topology
open Filter

/-- Available renewal mass at trial n, after removing all preceding first acceptances.
The initial one-point masses are d, and a successful trial restarts with masses u. -/
def available (δ : ℝ) (u d : ℕ → ℝ) (n : ℕ) : ℝ :=
  d n - ∑ j ∈ Finset.range n, δ * (1 - δ) ^ (n - (j + 1)) * u j

section

/-- Linear evolution of latent distributions. A visit to the distinguished renewal state
has mass `hit v` and that state has distribution `atom`. -/
structure Kernel (M : Type*) [AddCommGroup M] [Module ℝ M] [LE M] where
  advance : M →ₗ[ℝ] M
  total : M →ₗ[ℝ] ℝ
  hit : M →ₗ[ℝ] ℝ
  atom : M
  atom_nonneg : 0 ≤ atom
  smul_nonneg_atom : ∀ a : ℝ, 0 ≤ a → 0 ≤ a • atom
  total_atom : total atom = 1
  total_advance : ∀ v, total (advance v) = total v
  advance_nonneg : ∀ v, 0 ≤ v → 0 ≤ advance v
  remove_nonneg : ∀ v a, 0 ≤ v → 0 ≤ a → a ≤ hit v → 0 ≤ v - a • atom

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [LE M]

/-- The state immediately before trial n with no prior selection in the current segment. -/
def raw (k : Kernel M) (δ : ℝ) (v : M) : ℕ → M
  | 0 => v
  | n + 1 => k.advance (raw k δ v n - (δ * (1 - δ) ^ n) • k.atom)

def restart (k : Kernel M) : M := k.advance k.atom

def hits (k : Kernel M) (v : M) (n : ℕ) : ℝ := k.hit ((k.advance^[n]) v)

/-- The probability of accepting a renewal in the given trial. Selection is possible
only at the distinguished renewal state. -/
def accept (k : Kernel M) (δ : ℝ) (v : M) (n : ℕ) : ℝ :=
  δ * (1 - δ) ^ n / k.hit (raw k δ v n)

def selected (k : Kernel M) (p : ℝ) (v : M) : M := (p * k.hit v) • k.atom

/-- The branch's new latent distribution, with label `true` for acceptance. -/
def branch (k : Kernel M) (p : ℝ) (v : M) : Bool → M
  | true => k.advance (selected k p v)
  | false => k.advance (v - selected k p v)

/-- Start with `v₀`; after the first acceptance use the restart law. -/
def base (k : Kernel M) (v₀ : M) (seen : Bool) : M := if seen then restart k else v₀

/-- Unnormalized final distribution after observing the specified label word, evolving
the latent state at each step. -/
def observe (k : Kernel M) (δ : ℝ) (v₀ : M) : M → Bool → ℕ → List Bool → M
  | v, _, _, [] => v
  | v, seen, n, true :: w =>
    observe k δ v₀ (branch k (accept k δ (base k v₀ seen) n) v true) true 0 w
  | v, seen, n, false :: w =>
    observe k δ v₀ (branch k (accept k δ (base k v₀ seen) n) v false) seen (n + 1) w

def coinWord (δ : ℝ) : List Bool → ℝ
  | [] => 1
  | true :: w => δ * coinWord δ w
  | false :: w => (1 - δ) * coinWord δ w

end

/-- Summable signed weights on the possible numbers of steps to the next renewal. -/
def Weights : Submodule ℝ (ℕ → ℝ) where
  carrier := {v | Summable v}
  zero_mem' := summable_zero
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := fun a _ hv => hv.mul_left a

abbrev Dist := ↥Weights

/-- A renewal is state zero. -/
def atom : Dist := ⟨fun i => if i = 0 then 1 else 0, (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable⟩

def hit : Dist →ₗ[ℝ] ℝ where
  toFun v := v.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def total : Dist →ₗ[ℝ] ℝ where
  toFun v := ∑' i, v.val i
  map_add' v w := Summable.tsum_add v.property w.property
  map_smul' a v := Summable.tsum_mul_left a v.property

/-- `gap i` is the probability of gap i+1. At a renewal sample the next gap,
then count down deterministically until the next renewal. -/
def countdown (gap : ℕ → ℝ) (hg : Summable gap) : Dist →ₗ[ℝ] Dist where
  toFun v := ⟨fun i => v.val (i + 1) + v.val 0 * gap i,
    ((summable_nat_add_iff 1).2 v.property).add (hg.mul_left (v.val 0))⟩
  map_add' v w := by
    apply Subtype.ext
    funext i
    change v.val (i + 1) + w.val (i + 1) + (v.val 0 + w.val 0) * gap i = _
    change _ = (v.val (i + 1) + v.val 0 * gap i) + (w.val (i + 1) + w.val 0 * gap i)
    ring
  map_smul' a v := by
    apply Subtype.ext
    funext i
    change a * v.val (i + 1) + (a * v.val 0) * gap i = a * (v.val (i + 1) + v.val 0 * gap i)
    ring

/-- The linear renewal kernel for an arbitrary probability law of positive integer gaps. -/
def countdownKernel (gap : ℕ → ℝ) (hg : Summable gap)
    (hNonneg : ∀ i, 0 ≤ gap i) (hSum : (∑' i, gap i) = 1) : Kernel Dist where
  advance := countdown gap hg
  total := total
  hit := hit
  atom := atom
  atom_nonneg := by
    intro i
    change 0 ≤ if i = 0 then (1 : ℝ) else 0
    split <;> norm_num
  smul_nonneg_atom a ha := by
    intro i
    change 0 ≤ a * (if i = 0 then (1 : ℝ) else 0)
    split <;> simp [ha]
  total_atom := (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).tsum_eq
  total_advance v := by
    change (∑' i, (v.val (i + 1) + v.val 0 * gap i)) = ∑' i, v.val i
    rw [Summable.tsum_add ((summable_nat_add_iff 1).2 v.property) (hg.mul_left _),
      Summable.tsum_mul_left _ hg, hSum, mul_one, add_comm]
    exact v.property.tsum_eq_zero_add.symm
  advance_nonneg v hv := by
    intro i
    exact add_nonneg (hv (i + 1)) (mul_nonneg (hv 0) (hNonneg i))
  remove_nonneg v a hv _ha hHit := by
    intro i
    change 0 ≤ v.val i - a * (if i = 0 then (1 : ℝ) else 0)
    split
    · rename_i hi
      subst i
      change a ≤ v.val 0 at hHit
      simpa only [mul_one, sub_nonneg] using hHit
    · simpa using hv i

/-- `gapTail gap i` is the probability of a gap strictly exceeding i. -/
def gapTail (gap : ℕ → ℝ) (i : ℕ) : ℝ := ∑' j : ℕ, gap (j + i)

def density (gap : ℕ → ℝ) : ℝ := (∑' i, gapTail gap i)⁻¹

/-- The time-stationary law of the countdown chain. -/
def equilibrium (gap : ℕ → ℝ) (hTail : Summable (gapTail gap)) : Dist :=
  ⟨fun i => density gap * gapTail gap i, hTail.mul_left _⟩

/-- The gap between successive zero times equals one with probability α. Otherwise it
is one plus the length of the intervening one-run. -/
def runsGap (α : ℝ) (ones : ℕ → ℝ) : ℕ → ℝ
  | 0 => α
  | n + 1 => (1 - α) * ones n

/-- A geometric envelope for the one-point renewal probabilities after a renewal. -/
def HasExponentialReturn {M : Type*} [AddCommGroup M] [Module ℝ M] [LE M]
    (k : Kernel M) (c : ℝ) : Prop :=
  ∃ K ρ : ℝ, 0 ≤ K ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ n, |hits k (restart k) n - c| ≤ K * ρ ^ (n + 1)

/-- Valid selection probabilities, preservation of the latent transition, and an iid
Bernoulli probability for every finite output word. The `true` label is assigned only
at the renewal state. -/
def BernoulliThinning {M : Type*} [AddCommGroup M] [Module ℝ M] [LE M]
    (k : Kernel M) (v₀ : M) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    (∀ seen n,
      0 < accept k δ (base k v₀ seen) n ∧ accept k δ (base k v₀ seen) n ≤ 1 ∧
      0 ≤ raw k δ (base k v₀ seen) n ∧
      0 ≤ branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) false ∧
      0 ≤ branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) true ∧
      branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) false +
        branch k (accept k δ (base k v₀ seen) n) (raw k δ (base k v₀ seen) n) true =
        k.advance (raw k δ (base k v₀ seen) n)) ∧
    ∀ w, k.total (observe k δ v₀ v₀ false 0 w) = coinWord δ w

theorem main :
    (∀ (gap : ℕ → ℝ) (hg : Summable gap) (hNonneg : ∀ i, 0 ≤ gap i)
        (hSum : (∑' i, gap i) = 1) (_hUnit : 0 < gap 0) (hTail : Summable (gapTail gap)),
      let k := countdownKernel gap hg hNonneg hSum
      HasExponentialReturn k (density gap) → BernoulliThinning k (equilibrium gap hTail)) ∧
    (∀ (α β : ℝ) (ones : ℕ → ℝ), 0 < α → α ≤ 1 → 0 ≤ β → β < 1 →
      Summable ones → (∀ i, 0 ≤ ones i) → (∑' i, ones i) = 1 → (∀ i, gapTail ones i ≤ β ^ i) →
      Summable (runsGap α ones) ∧ (∀ i, 0 ≤ runsGap α ones i) ∧
      (∑' i, runsGap α ones i) = 1 ∧ 0 < runsGap α ones 0 ∧ Summable (gapTail (runsGap α ones))) ∧
    (∀ (joint : (Bool × Bool) → (Bool × Bool) → ℝ) (δ : ℝ), 0 < δ →
      (∀ x y, 0 ≤ joint x y) →
      (∀ x y, ¬ ((y.1 = true → x.1 = true) ∧ (y.2 = true → x.2 = true)) → joint x y = 0) →
      (∑ y : Bool × Bool, joint (true, true) y) = 0 →
      (∑ x : Bool × Bool, joint x (true, true)) ≠ δ ^ 2) := by
  sorry

end

end OMA.S_mo_65931
