import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Int.Interval

/-!
# The maximum Frobenius dimension of a quasi-hereditary Nakayama algebra

Source: https://mathoverflow.net/questions/351323 by Mare (CC BY-SA 4.0).
We use the connected split basic quiver-algebra convention of the numerical
question. Fix an orientation along the line or cycle and lift vertices to ℤ.
The projective at vertex i has basis paths ending at t with i ≤ t < f i.
Thus f i - i is the Kupisch length. Monotonicity is exactly admissibility.
A line is included by cutting the cycle at a simple projective.

Quasi-heredity is detected at a simple of projective dimension zero or two. Such a
simple exists precisely in the quasi-hereditary case (Uematsu–Yamagata,
Prop. 3.1, also Marczinzik–Sen, arXiv:2109.03441, Thm. 1.1). In coordinates translated to that simple, if f 0 = 1 the
simple at zero is projective. Otherwise its first syzygy is the interval
[1,f 0), and its second is [f 0,f 1). The latter is projective exactly when
f (f 0) = f 1. This equation also holds at a simple projective.
-/
namespace OMA.S_mo_351323

structure Presentation (n : ℕ) where
  stop : ℤ → ℤ
  mono : Monotone stop
  periodic : ∀ i, stop (i + (n : ℤ)) = stop i + n
  positive : ∀ i, i < stop i

/-- All possibly nonzero entries of a vertex-preserving map from D(A) to A.
The output path starts at vertex i = row+1 and ends at t. The input is the
dual of the path starting at t and ending at j. Matching these two vertices
is exactly commutation with the primitive idempotents. For a fixed output
path, j-t is the input path length, so distinct lifts count distinct paths. -/
def Entry (f : ℤ → ℤ) (i j t : ℤ) : Prop :=
  i ≤ t ∧ t < f i ∧ t ≤ j ∧ j < f t

/-- A-linear maps D(A) → A in the path bases. Right multiplication by an
arrow extends the output path by that arrow. On the input dual it deletes
the first arrow, sending a dual trivial path to zero. Commuting with the
arrow t → t+1 therefore identifies the two entries when the input at t and
output at t+1 exist. Entries outside the path bases are extended by zero.
The arrows and vertex idempotents generate the algebra. -/
def homSpace (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    Submodule K (Fin n → ℤ → ℤ → K) where
  carrier := {x |
    (∀ (r : Fin n) (j t : ℤ), ¬ Entry a.stop (r.val + 1) j t → x r j t = 0) ∧
    ∀ (r : Fin n) (j t : ℤ), t ≤ j → j < a.stop t →
      (r.val : ℤ) + 1 ≤ t + 1 → t + 1 < a.stop (r.val + 1) →
      x r j t = x r j (t+1)}
  zero_mem' := by constructor <;> intros <;> rfl
  add_mem' := by
    rintro x y ⟨x0,x1⟩ ⟨y0,y1⟩
    constructor
    · intro r j t h
      change x r j t + y r j t = 0
      rw [x0 r j t h, y0 r j t h, add_zero]
    · intro r j t h₁ h₂ h₃ h₄
      exact congrArg₂ (· + ·) (x1 r j t h₁ h₂ h₃ h₄) (y1 r j t h₁ h₂ h₃ h₄)
  smul_mem' := by
    rintro c x ⟨x0,x1⟩
    constructor
    · intro r j t h
      change c • x r j t = 0
      rw [x0 r j t h, smul_zero]
    · intro r j t h₁ h₂ h₃ h₄
      exact congrArg (c • ·) (x1 r j t h₁ h₂ h₃ h₄)

/-- An interval [u,v) has projective cover [u,f u) and syzygy [v,f u).
A zero interval stays zero. -/
def syzygy (f : ℤ → ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 = p.2 then p else (p.2, f p.1)

/-- Global dimension at most d: the d-th syzygies of all simple modules are
projective, including the zero module. The simple at i is the interval [i,i+1). -/
def globalDimLE {n : ℕ} (a : Presentation n) (d : ℕ) : Prop :=
  ∀ i : ℤ, let p := (syzygy a.stop)^[d] (i,i+1)
           p.1 = p.2 ∨ p.2 = a.stop p.1

def globalDimensionQuestion : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ), 0 < n → ∀ a : Presentation n,
    (∃ d, globalDimLE a d) → globalDimLE a (Module.finrank K (homSpace K a))

def hasHeredityVertex {n : ℕ} (a : Presentation n) : Prop :=
  ∃ s : ℤ, a.stop (a.stop s) = a.stop (s+1)

def maximumQuestion : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n →
    (∀ a : Presentation n, hasHeredityVertex a →
      Module.finrank K (homSpace K a) ≤ n ^ 2 + 1) ∧
    (∃ a : Presentation n, hasHeredityVertex a ∧
      Module.finrank K (homSpace K a) = n ^ 2 + 1)

theorem main : globalDimensionQuestion ∧ maximumQuestion := by
  sorry

end OMA.S_mo_351323
