import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A fixed stationary distribution does not determine a geometric drift function

MathOverflow question https://mathoverflow.net/questions/272622/construct-lyapunov-foster-function-given-invariant-distribution

Fix the labeled state space of a base o and two sites in each layer n+1, n ≥ 0.
Give o mass 1/2 and each site in layer n+1 mass 2^(-n-3). The masses sum to one.
Given any candidate real function V ≥ 1 on this fixed state space, call the site
with smaller V in each pair the leaf and the other the hub. This relabeling
preserves the distribution within every pair.

A leaf stays put with probability 3/4 and moves to its paired hub with
probability 1/4. Each hub stays put with probability 3/8, visits its leaf
with probability 1/4, goes to the hub one layer down with probability 1/4
(or to o at the bottom layer), and goes up a layer with probability 1/8.
From o the walk stays with probability 15/16 and goes to the bottom hub
with probability 1/16. Neighboring mass ratios, including the boundary
ratio, give detailed balance. All sites communicate through o and have
positive self-loops. For every orientation this is an irreducible, aperiodic,
reversible chain with exactly the fixed invariant distribution above.

The chain is geometrically ergodic. For a hub at level j ≥ 1 take
W = (3/2)^j, at its leaf take W = (17/16)(3/2)^j, and set W(o) = 1.
The exact ratio PW/W is 191/192 at every hub and 67/68 at every leaf.
At o, PW = 33/32. Thus PW ≤ (191/192)W+(7/192)1_{o}, and the singleton
{o} is small. The standard sufficient drift criterion applies, for
example Theorem 9 in Roberts and Rosenthal
(https://arxiv.org/abs/math/0404033).

For the proposed V, every leaf has PV ≥ V because its possible transitions
stay or move to the site with at least as large a V. Each transition changes
the layer by at most one. If a small set had unbounded layers, pick a site z
where its common minorizing measure has a positive atom. At the fixed step
number in the minorization, sufficiently high starting layers cannot reach z.
Thus every small set has bounded layers and misses infinitely many leaves.
No inequality PV ≤ rho V + b 1_C with rho < 1 and C small can hold. The same
obstruction works for petite sets, since a randomized number of steps can
reach z from increasing layers only in the vanishing tail of its step law.

The code checks the exact Markov rows, pairwise balance, stationarity,
reachability, drift computations, and the small-set obstruction. A drift
function for a particular known kernel can instead be obtained from a finite
exponential moment of the hitting time of a small set. The first-step identity
for V(x) = E_x[r^(tau_C)] then gives PV = V/r off C. That construction uses
transition information.
-/

namespace OMA.S_mo_272622

noncomputable section

abbrev State := Option (ℕ × Bool)

def base : State := none
def leaf (n : ℕ) : State := some (n, false)
def hub (n : ℕ) : State := some (n, true)

def layer : State → ℕ
  | none => 0
  | some (n, _) => n + 1

def down : ℕ → State
  | 0 => base
  | n + 1 => hub n

def layerWeight (n : ℕ) : ℝ := (1 / 8) * (1 / 2) ^ n

def weight : State → ℝ
  | none => 1 / 2
  | some (n, _) => layerWeight n

def row : State → List (State × ℝ)
  | none => [(base, 15 / 16), (hub 0, 1 / 16)]
  | some (n, false) => [(leaf n, 3 / 4), (hub n, 1 / 4)]
  | some (n, true) =>
      [(hub n, 3 / 8), (leaf n, 1 / 4), (down n, 1 / 4), (hub (n + 1), 1 / 8)]

def rowMass (r : List (State × ℝ)) (t : State) : ℝ :=
  (r.map fun a => if t = a.1 then a.2 else 0).sum

def rowMean (r : List (State × ℝ)) (f : State → ℝ) : ℝ :=
  (r.map fun a => a.2 * f a.1).sum

def canon (s t : State) : ℝ := rowMass (row s) t

def canonMean (f : State → ℝ) (s : State) : ℝ := rowMean (row s) f

def orient (V : State → ℝ) : State → State
  | none => none
  | some (n, b) => some (n, if V (leaf n) ≤ V (hub n) then b else !b)

def kernel (V : State → ℝ) (s t : State) : ℝ :=
  canon (orient V s) (orient V t)

def kernelMean (V f : State → ℝ) (s : State) : ℝ :=
  canonMean (f ∘ orient V) (orient V s)

def canonW : State → ℝ
  | none => 1
  | some (n, false) => (17 / 16) * (3 / 2) ^ (n + 1)
  | some (n, true) => (3 / 2) ^ (n + 1)

def witnessW (V : State → ℝ) (s : State) : ℝ := canonW (orient V s)

def powered (K : State → State → ℝ) : ℕ → State → State → ℝ
  | 0, s, t => if s = t then 1 else 0
  | k + 1, s, t => ∑' z : State, K s z * powered K k z t

def KernelSmall (K : State → State → ℝ) (C : Set State) : Prop :=
  ∃ (k : ℕ) (mass : State → ℝ), (∃ z, 0 < mass z) ∧
    ∀ s ∈ C, ∀ z, mass z ≤ powered K k s z

def Reach (K : State → State → ℝ) : ℕ → State → State → Prop
  | 0, s, t => s = t
  | k + 1, s, t => ∃ z, 0 < K s z ∧ Reach K k z t

theorem main :
    (∀ s : State, 0 < weight s) ∧
    weight base + (∑' n : ℕ, (weight (leaf n) + weight (hub n))) = 1 ∧
    ∀ V : State → ℝ,
    (∀ s t : State, 0 ≤ kernel V s t) ∧
    (∀ s : State, HasSum (kernel V s) 1) ∧
    (∀ s t : State, weight s * kernel V s t = weight t * kernel V t s) ∧
    (∀ t : State, HasSum (fun s => weight s * kernel V s t) (weight t)) ∧
    (∀ f : State → ℝ, ∀ s : State,
      HasSum (fun t => kernel V s t * f t) (kernelMean V f s)) ∧
    (∀ s : State, 0 < kernel V s s) ∧
    (∀ s t : State, ∃ k, Reach (kernel V) k s t) ∧
    KernelSmall (kernel V) {base} ∧
    (∀ s : State, 1 ≤ witnessW V s ∧
      kernelMean V (witnessW V) s ≤
        (191 / 192) * witnessW V s + if s = base then 7 / 192 else 0) ∧
    (∀ C : Set State, KernelSmall (kernel V) C → ∃ bound : ℕ, ∀ s ∈ C, layer s ≤ bound) ∧
    (∀ n : ℕ, V (orient V (leaf n)) ≤ kernelMean V V (orient V (leaf n))) ∧
    ((∀ s, 1 ≤ V s) → ∀ (rho b : ℝ), rho < 1 → ∀ C : Set State, KernelSmall (kernel V) C →
      ¬ ∀ s, kernelMean V V s ≤ rho * V s + C.indicator (fun _ => b) s) := by
  sorry

end

end OMA.S_mo_272622
