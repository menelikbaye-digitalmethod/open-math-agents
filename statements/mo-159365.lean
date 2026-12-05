import Mathlib

/-!
# mo-159365: largest size for a randomness extractor

Source: https://mathoverflow.net/questions/159365 (math-Student, Mar 4 2014, CC BY-SA 3.0),
mirrored at https://lefttosolve.com/api/problems/mo-159365. The thread has no answers.

The question. A source X has min-entropy ℓ; a randomness extractor is a function f with
‖f(X, R) − U_M‖_TV ≤ ε, where R is external randomness and U_M is uniform over a set of
M points; what is the largest M for which such an extractor f exists?

FORMALIZATION NOTES.

* The literal definition in the question (closeness of the marginal f(X,R) only, with an
  unbounded external seed) is degenerate: M is unbounded even at error 0, since f(x,r) = g(r)
  already outputs perfectly uniform values of any size, and f(x,r) = x·r on a group is
  exactly uniform as well. We therefore formalize the standard nondegenerate reading, the
  strong (seed-counting) seeded extractor of the literature: the joint pair (f(X,R), R)
  must be ε-close to uniform on the M·D points of output cross seed space. This is the
  definition under which the question is the classical extraction problem, and the one for
  which the leftover hash lemma provides achievability.
* Sources are flat: uniform on a set S of exactly 2^ℓ points of a finite ambient type α.
  A flat source on k points has min-entropy log₂ k, and the flat-source formulation is the
  standard reduction for extraction questions (general min-entropy-ℓ conditions reduce to
  flat sources; Mathlib has no min-entropy API). The ambient alphabet is finite, as in the
  standard extractor setting.
* The seed space is Fin D with D ≥ 1 (any finite seed space is in bijection with one); the
  output space is Fin M with M ≥ 1 (U_M is uniform over a set of M points; any M-point set
  is in bijection with Fin M). Independence of X and R is built into the product form of
  the joint law.
* Total variation is half the L1 distance between ℚ-valued mass functions on the finite
  type Fin M × Fin D. For probability mass functions on a finite space this equals the
  supremum over events of the difference of probabilities, and it is the statistical
  distance in which the leftover hash lemma is customarily stated, so nothing is lost.
* The question asks for the largest M, but no closed-form universal optimum is known. The
  counting bound below caps every extractor at 2^ℓ/(1−ε), and the cap is sharp per source
  (a seed of one point and f injective on S give TV = 1 − 2^ℓ/M exactly), so per source the
  optimum is exactly 2^ℓ/(1−ε); universally, the leftover hash lemma achieves
  M = 2^(ℓ − 2⌈log₂(1/ε)⌉), and Radhakrishnan and Ta-Shma sharpen the constant-level
  picture but not to an exact formula. The catalog sketch of this problem suggested the
  conjecture-shaped target M = 2^ℓ; that is correct to first order in the per-source
  reading (the exact per-source optimum is 2^ℓ/(1−ε)) but not as an equality in any
  nondegenerate universal reading (under the strong definition the universal optimum is
  Θ(ε²·2^ℓ) for fixed ε), so we state the strongest crisp extremal content the source
  supports: the achievability and upper-bound pair in `main`. The moral is the expected
  one: no extractor outputs more than the min-entropy 2^ℓ, up to the (1−ε) slack.
* Quantifier order. In the achievability part the extractor is chosen before the source
  and must handle every flat source of min-entropy ℓ on every finite ambient type, which is
  what an extractor means in the literature. If f were allowed to depend on the source, a
  bijection S ≅ Fin 2^ℓ would make M = 2^ℓ trivially achievable with error 0, a degenerate
  reading. The upper bound is per-source and stronger: it applies to every f, even one
  tailored to a single known flat source, with an arbitrarily large seed.
* Achievability is certified at M = achievableM ℓ ε = 2^(ℓ − 2·⌈log₂(1/ε)⌉), with ℕ
  subtraction truncating: when ℓ < 2·⌈log₂(1/ε)⌉ this is 1, the trivial extractor
  (constant output, error 0). For ℓ large this is the leftover hash lemma value: a
  2-universal family (multiplication in GF(2^n), n with 2^n ≥ card α) hashes S down to
  2^m bins with joint distance at most 2^((m−ℓ)/2 − 1) < ε.
* The error range is 0 < ε < 1. At ε ≥ 1 both halves are vacuous (TV ≤ 1 always holds, so
  any f passes and the counting denominator 1 − ε is nonpositive). At ε = 0 the
  achievability half would be false: achievableM ℓ 0 = 2^ℓ, and exact uniformity is
  impossible in the worst case for any M ≥ 2 whenever the ambient type has more than 2^ℓ
  points, since the extractor is chosen before the source. Within (0,1) both bounds are
  nontrivial and the pair brackets the true universal optimum.

Degenerate cases checked (adversarial witness hunt against the source question).
* Marginal definition with a free seed (the literal question): M unbounded at error 0 via
  f(x,r) = g(r), or f(x,r) = x·r on a group. Fixed by the strong condition; the one-time
  pad is far from uniform on the joint space, so the seed cannot smuggle the output
  entropy and the statement is nonvacuous.
* Existential ambient type (would let the achiever take the source to be the whole space
  and relabel, achieving M = 2^ℓ with error 0): blocked by the universal quantifier on α.
* Extractor depending on S (same trivialization): blocked by the quantifier order, f
  before S.
* Degenerate seed in achievability: D = 1 genuinely fails for large α (a worst-case S sits
  inside one fiber of f(·, r)), so the achiever cannot cheat. Huge D does not weaken the
  upper bound: it is independent of D, because the seed is counted on the joint space.
* ε ≥ 1 (both halves vacuous: TV ≤ 1 always, denominator 1 − ε ≤ 0) and ε ≤ 0 (achievability
  false as above): excluded by 0 < ε < 1.
* ℓ = 0: the flat source is a single point; achievability returns M = 1 with error 0 and
  the upper bound reads M ≤ 1/(1−ε); both sides hold and neither is vacuous.
* M = 0 or D = 0 (empty output or seed set): excluded by 0 < M and 0 < D, since U_M does
  not exist for M = 0, and with D = 0 both laws are identically zero (division by 0 in ℚ),
  so TV = 0 ≤ ε would hold for every M and the bound would be false.
-/

namespace OMA.S_mo_159365

/-- Total variation distance between two ℚ-valued mass functions on a finite type:
half the L1 distance. For probability mass functions this equals the supremum over
events of the difference of probabilities. -/
def tvd {γ : Type*} [Fintype γ] (p q : γ → ℚ) : ℚ := (∑ y, |p y - q y|) / 2

/-- The joint law of the extractor pair (f x r, r) when x is drawn uniformly from the
flat source S (a set of S.card points; S.card = 2^ℓ is min-entropy ℓ) and r is drawn
uniformly from the seed space Fin D, independently of x. -/
def joint {α : Type*} {D M : ℕ} (f : α → Fin D → Fin M) (S : Finset α) :
    Fin M × Fin D → ℚ :=
  fun p => (∑ x ∈ S, if f x p.2 = p.1 then (1 : ℚ) else 0) / ((S.card : ℚ) * (D : ℚ))

/-- The target law: uniform on the M·D points of Fin M × Fin D, that is, the pair
(U_M, R) of a uniform variable over a set of M points and a fresh uniform seed. -/
def target {D M : ℕ} : Fin M × Fin D → ℚ :=
  fun _ => 1 / ((M : ℚ) * (D : ℚ))

/-- The leftover-hash-lemma entropy loss s(ε) = ⌈log₂(1/ε)⌉: hashing a flat source of
min-entropy ℓ down to 2^m bins costs joint distance at most 2^((m−ℓ)/2 − 1), so
m = ℓ − 2·s(ε) keeps the error below ε. -/
noncomputable def loss (ε : ℚ) : ℕ := Nat.ceil (Real.logb 2 ((ε : ℝ)⁻¹))

/-- The output size certified achievable for flat sources of min-entropy ℓ with error ε:
M = 2^(ℓ − 2·⌈log₂(1/ε)⌉), where truncated ℕ subtraction gives the trivial extractor
of output size 1 when ℓ < 2·⌈log₂(1/ε)⌉. -/
noncomputable def achievableM (ℓ : ℕ) (ε : ℚ) : ℕ := 2 ^ (ℓ - 2 * loss ε)

/-- The extremal pair answering the source question: for every ℓ and every ε in (0, 1),
some strong seeded extractor outputs achievableM ℓ ε points with error ε from every flat
source of min-entropy ℓ, and every strong seeded extractor that achieves error ε from
even one flat source of min-entropy ℓ has output size at most 2^ℓ/(1−ε) (sharp per
source: a seed of one point and f injective on S give TV = 1 − 2^ℓ/M exactly). Together
the largest M lies between 2^(ℓ−2⌈log₂(1/ε)⌉) and 2^ℓ/(1−ε); in particular no extractor
outputs more than the min-entropy 2^ℓ up to the (1−ε) slack. -/
theorem main :
    ∀ (ℓ : ℕ) (ε : ℚ), 0 < ε → ε < 1 →
      (∀ (α : Type) [Fintype α],
        ∃ (D : ℕ), 0 < D ∧ ∃ (f : α → Fin D → Fin (achievableM ℓ ε)),
          ∀ S : Finset α, S.card = 2 ^ ℓ →
            tvd (joint f S) target ≤ ε)
      ∧
      (∀ (M D : ℕ), 0 < M → 0 < D → ∀ (α : Type) (f : α → Fin D → Fin M),
        ∀ S : Finset α, S.card = 2 ^ ℓ →
          tvd (joint f S) target ≤ ε →
          (M : ℚ) ≤ (2 ^ ℓ : ℚ) / (1 - ε)) := by
  sorry

end OMA.S_mo_159365
