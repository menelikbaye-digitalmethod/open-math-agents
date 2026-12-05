import Mathlib

/-!
# Detecting hull edges from four-point length data

Source: https://mathoverflow.net/questions/235776

Weis asks for bounds on the graph after pruning, for further removal tests,
and for recovery from length sums. A quartet discards the edge of a maximum
matching incident to the vertex omitted from its largest triangle. We allow
any triangle score and any choices at ties. The distance certificate below
uses the numerical lengths. The last clause concerns only comparisons among
subset sums, even when the sums may use the entire point set.
-/

namespace OMA.S_mo_235776

abbrev Point := ℝ × ℝ

noncomputable def length (a b : Point) : ℝ :=
  Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)

def turn (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

noncomputable def sideCertificate (a b c d : Point) : ℝ :=
  let u := length a b ^ 2
  2 * u * (length a c ^ 2 + length a d ^ 2 - length c d ^ 2) -
    (u + length a c ^ 2 - length b c ^ 2) * (u + length a d ^ 2 - length b d ^ 2)

noncomputable def matchingWeight (v : Fin 4 → Point) : ℝ :=
  length (v 0) (v 1) + length (v 2) (v 3)

/-- In the witnessing order, 0 is omitted from the largest triangle and
1 is its partner in a maximum-weight matching. -/
def pruned {n : ℕ} (p : Fin n → Point) (size : Point → Point → Point → ℝ)
    (g : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin 4 ↪ Fin n, ∃ σ : Equiv.Perm (Fin 4),
    (∀ τ : Equiv.Perm (Fin 4), matchingWeight (p ∘ v ∘ τ) ≤ matchingWeight (p ∘ v ∘ σ)) ∧
    (∀ τ : Equiv.Perm (Fin 4),
      size (p (v (τ 1))) (p (v (τ 2))) (p (v (τ 3))) ≤
      size (p (v (σ 1))) (p (v (σ 2))) (p (v (σ 3)))) ∧
    ¬ g.Adj (v (σ 0)) (v (σ 1))

noncomputable def edgeCount {n : ℕ} (g : SimpleGraph (Fin n)) : ℕ := by
  classical exact g.edgeFinset.card

/-- The whole supporting side runs from a to b precisely when all points on
its line lie between its endpoints. This includes collinear boundary labels. -/
def hullSide {n : ℕ} (p : Fin n → Point) (a b : Fin n) : Prop :=
  p a ≠ p b ∧
    ((∀ k, 0 ≤ turn (p a) (p b) (p k)) ∨ (∀ k, turn (p a) (p b) (p k) ≤ 0)) ∧
    ∀ k, turn (p a) (p b) (p k) = 0 →
      length (p a) (p k) + length (p k) (p b) = length (p a) (p b)

def numericalSide {n : ℕ} (p : Fin n → Point) (a b : Fin n) : Prop :=
  0 < length (p a) (p b) ∧
    (∀ k l, 0 ≤ sideCertificate (p a) (p b) (p k) (p l)) ∧
    ∀ k, sideCertificate (p a) (p b) (p k) (p k) = 0 →
      length (p a) (p k) + length (p k) (p b) = length (p a) (p b)

/-- Two distinguished points and a row of n + 2 other labels. -/
inductive Label (n : ℕ) where
  | peak
  | moving
  | row (i : Fin (n + 2))
  deriving DecidableEq, Fintype

noncomputable def edgeLength {α : Type*} (p : α → Point) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun i j => length (p i) (p j), by
    intro i j
    unfold length
    apply congrArg Real.sqrt
    ring⟩

noncomputable def total {α : Type*} (p : α → Point) (s : Finset (Sym2 α)) : ℝ :=
  ∑ e ∈ s, edgeLength p e

theorem main :
    (∀ n (p : Fin n → Point) size g, pruned p size g → 3 * edgeCount g ≤ n ^ 2) ∧
    (∀ a b c d : Point, sideCertificate a b c d = 4 * turn a b c * turn a b d) ∧
    (∀ n (p : Fin n → Point) a b, hullSide p a b ↔ numericalSide p a b) ∧
    (∀ n : ℕ, ∃ p q : Label n → Point,
      Function.Injective p ∧ Function.Injective q ∧
      (∀ s t : Finset (Sym2 (Label n)), total p s ≤ total p t ↔ total q s ≤ total q t) ∧
      (∀ k, k ≠ .row 0 → k ≠ .moving → 0 < turn (p (.row 0)) (p .moving) (p k)) ∧
      (∃ i j, turn (q (.row 0)) (q .moving) (q i) < 0 ∧
        0 < turn (q (.row 0)) (q .moving) (q j))) := by
  sorry

end OMA.S_mo_235776
