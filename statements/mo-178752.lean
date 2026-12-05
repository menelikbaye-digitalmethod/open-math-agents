import Mathlib

/-! # Can the commuting condition in Jordan-Chevalley decomposition be replaced with this global criterion?
https://mathoverflow.net/questions/178752

The proposed implication is tested on the split symplectic groups in
characteristic two. These are reductive groups, so a counterexample here
answers the question in the negative. The antidiagonal form gives the
standard diagonal torus and upper unitriangular unipotent subgroup; the
predicates use membership in the Lie algebras of their conjugates.
-/
namespace OMA.S_mo_178752

abbrev Mat (m : ℕ) (k : Type) := Matrix (Fin (2*m)) (Fin (2*m)) k

def form (m : ℕ) (k : Type) [Field k] : Mat m k :=
  fun i j => if i.val + j.val + 1 = 2*m then 1 else 0

def sympl (m : ℕ) (k : Type) [Field k] (g : Mat m k) : Prop :=
  g.transpose * form m k * g = form m k

def inLie (m : ℕ) (k : Type) [Field k] (x : Mat m k) : Prop :=
  x.transpose * form m k + form m k * x = 0

def toral (m : ℕ) (k : Type) [Field k] (s : Mat m k) : Prop :=
  ∃ g d : Mat m k, sympl m k g ∧ inLie m k d ∧
    (∀ i j, i ≠ j → d i j = 0) ∧ s * g = g * d

def nilpotentLie (m : ℕ) (k : Type) [Field k] (n : Mat m k) : Prop :=
  ∃ g u : Mat m k, sympl m k g ∧ inLie m k u ∧
    (∀ i j, j ≤ i → u i j = 0) ∧ n * g = g * u

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (m : ℕ)
    (x s n : Mat m k), inLie m k x → toral m k s →
    nilpotentLie m k n → x = s + n →
    (∀ g : Mat m k, sympl m k g → g * x = x * g → g * s = s * g) →
    s * n = n * s := by sorry
end OMA.S_mo_178752
