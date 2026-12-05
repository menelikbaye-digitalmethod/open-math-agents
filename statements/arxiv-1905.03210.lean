import Mathlib

/-! Conjecture 1.1 of Ilya Alekseev and Geidar Mamedov,
“On minimal crossing number braid diagrams and homogeneous braids”. -/

namespace OMA.S_arxiv_1905_03210

/-- Artin's group relators on the standard generators of the n-strand braid
group, as in the OMA statement `mo-415442`. Indices here start at zero. -/
def braidRelators (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {w | ∃ i j : Fin (n - 1),
    let a := FreeGroup.of i
    let b := FreeGroup.of j
    (i.val + 2 ≤ j.val ∧ w = a * b * (b * a)⁻¹) ∨
    (i.val + 1 = j.val ∧ w = a * b * a * (b * a * b)⁻¹)}

/-- Evaluate a positive word in the signed generators in the braid group.
A true sign selects the standard generator, and a false sign its inverse. -/
def evalSigned {n : ℕ} (positive : Fin (n - 1) → Bool) :
    FreeMonoid (Fin (n - 1)) →* PresentedGroup (braidRelators n) :=
  FreeMonoid.lift fun i =>
    if positive i then PresentedGroup.of i else (PresentedGroup.of i)⁻¹

/-- Distant generators commute. Adjacent generators satisfy the length-three
braid relation when their signs agree. -/
def homogeneousRelations {n : ℕ} (positive : Fin (n - 1) → Bool)
    (u v : FreeMonoid (Fin (n - 1))) : Prop :=
  ∃ i j : Fin (n - 1),
    let a := FreeMonoid.of i
    let b := FreeMonoid.of j
    (i.val + 2 ≤ j.val ∧ u = a * b ∧ v = b * a) ∨
    (i.val + 1 = j.val ∧ positive i = positive j ∧ u = a * b * a ∧ v = b * a * b)

/-- Two words represent the same homogeneous braid precisely when the stated
relations identify them in the presented monoid on these generators. -/
theorem main :
    ∀ (n : ℕ) (_ : 2 ≤ n) (positive : Fin (n - 1) → Bool) (u v : FreeMonoid (Fin (n - 1))),
      evalSigned (n := n) positive u = evalSigned (n := n) positive v ↔
        PresentedMonoid.mk (homogeneousRelations (n := n) positive) u =
          PresentedMonoid.mk (homogeneousRelations (n := n) positive) v := by
  sorry

end OMA.S_arxiv_1905_03210
