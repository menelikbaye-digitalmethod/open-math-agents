import Mathlib

/-!
# Kostka–Jack numbers with the zero Jack parameter

Source: https://mathoverflow.net/questions/474925
Credit: @Ajaypal260

The monic Jack coefficients are defined by the admissible-tableau formula for the integral
Jack form and its lower-hook normalization. See Knop and Sahi, *A recursion and a combinatorial
formula for Jack polynomials*, Invent. Math. 128 (1997), Theorem 5.1,
https://sites.math.rutgers.edu/~sahi/Reprints/97RecCombJack.pdf.

The coefficient of a monomial symmetric function is the coefficient of the monomial with
its exponents in partition order. Fillings are counted only at that ordered weight.
Homogeneity makes the summation finite: only partitions of the weight of lambda contribute.
The two partition weights may differ. In that case the identity compares zero with zero.

We use complex specializations of rational functions in the Jack parameter. A coefficient
is evaluated after cancellation of common factors, so the hypotheses exclude exactly the
poles of the coefficients appearing on the left. The inverse requires a nonzero parameter,
and the question excludes parameter one. The lower-hook product is nonzero at zero.
-/

namespace OMA.S_mo_474925

def diagram {n : ℕ} (p : n.Partition) : YoungDiagram :=
  YoungDiagram.ofRowLens (p.parts.sort (· ≥ ·)) (Multiset.pairwise_sort _ _).sortedGE

abbrev Box (d : YoungDiagram) := ↥d.cells

/-- Equal entries are prohibited in one column and in the preceding column strictly above. -/
def Admissible {d : YoungDiagram} {r : ℕ} (T : Box d → Fin r) : Prop :=
  ∀ s t : Box d,
    (s.val.2 = t.val.2 ∧ s.val.1 < t.val.1) ∨
      (t.val.2 + 1 = s.val.2 ∧ t.val.1 < s.val.1) →
    T s ≠ T t

/-- A box is critical when it has the same entry as the box immediately to its left. -/
def Critical {d : YoungDiagram} {r : ℕ} (T : Box d → Fin r) (s : Box d) : Prop :=
  ∃ t : Box d, t.val.1 = s.val.1 ∧ t.val.2 + 1 = s.val.2 ∧ T t = T s

def arm (d : YoungDiagram) (s : Box d) : ℕ := d.rowLen s.val.1 - s.val.2 - 1

def leg (d : YoungDiagram) (s : Box d) : ℕ := d.colLen s.val.2 - s.val.1 - 1

/-- A monic Jack coefficient as a rational function of the Jack parameter. -/
noncomputable def kostkaJack (d w : YoungDiagram) : RatFunc ℚ := by
  classical
  let r := w.card + 1
  let tableaux := (Finset.univ : Finset (Box d → Fin r)).filter fun T =>
    Admissible T ∧ ∀ i : Fin r, (Finset.univ.filter fun s : Box d => T s = i).card = w.rowLen i.val
  exact
    (∑ T ∈ tableaux, ∏ s ∈ (Finset.univ.filter fun s : Box d => Critical T s),
      (RatFunc.X * ((arm d s : RatFunc ℚ) + 1) + ((leg d s : RatFunc ℚ) + 1))) /
    (∏ s : Box d, (RatFunc.X * (arm d s : RatFunc ℚ) + ((leg d s : RatFunc ℚ) + 1)))

noncomputable def K (d w : YoungDiagram) (α : ℂ) : ℂ :=
  RatFunc.eval (algebraMap ℚ ℂ) α (kostkaJack d w)

noncomputable def Regular (d w : YoungDiagram) (α : ℂ) : Prop :=
  ((kostkaJack d w).denom.eval₂ (algebraMap ℚ ℂ) α) ≠ 0

theorem main : ∀ (n m : ℕ) (lam : n.Partition) (μ : m.Partition) (α : ℂ),
    α ≠ 0 → α ≠ 1 →
    (∀ κ : n.Partition, Regular (diagram κ) (diagram lam) α ∧
      Regular (diagram κ).transpose (diagram μ) α⁻¹) →
    (∑ κ : n.Partition, K (diagram κ) (diagram lam) α *
      K (diagram κ).transpose (diagram μ) α⁻¹) = K (diagram lam).transpose (diagram μ) 0 := by
  sorry

end OMA.S_mo_474925
