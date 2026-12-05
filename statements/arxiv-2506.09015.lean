import Mathlib

/-!
# Flagged LLT polynomials and Demazure atom positivity

Source: https://arxiv.org/abs/2506.09015 (Jonah Blasiak, Mark Haiman, Jennifer Morse, Anna Pun,
and George H. Seelinger, Flagged LLT polynomials, nonsymmetric plethysm, and nonsymmetric Macdonald
polynomials), Conjecture 6.6.1 (conj:atom-pos-standard).

This file formalizes the Demazure operators pi_i, key polynomials K_a, Demazure atoms A_a,
and the combinatorial formula for flagged LLT polynomials G_{nu, sigma}[x_1, ..., x_l; t]
(Theorem 6.4.10 and Remark 6.4.9) for tuples nu of ordinary (non-ragged-right) skew diagrams
and the standard compatible permutation sigma, and states Conjecture 6.6.1: every such
flagged LLT polynomial expands with coefficients in N[t] in the Demazure atom basis.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2506_09015

noncomputable section

/-- Adjacent transposition swapping coordinates `i` and `i + 1` in `Fin l`. -/
def swapVar {l : ℕ} (i : Fin (l - 1)) (k : Fin l) : Fin l :=
  if k.val = i.val then ⟨i.val + 1, by omega⟩
  else if k.val = i.val + 1 then ⟨i.val, by omega⟩
  else k

/-- Action of the adjacent transposition `s_i` on polynomials. -/
def sOp {l : ℕ} {R : Type*} [CommRing R] (i : Fin (l - 1)) :
    MvPolynomial (Fin l) R →ₐ[R] MvPolynomial (Fin l) R :=
  MvPolynomial.rename (swapVar i)

/-- Action of the isobaric divided difference operator `pi_i` on a single monomial `x^a`. -/
def piMonom {l : ℕ} (i : Fin (l - 1)) (a : Fin l →₀ ℕ) : MvPolynomial (Fin l) ℤ :=
  let i0 : Fin l := ⟨i.val, by omega⟩
  let i1 : Fin l := ⟨i.val + 1, by omega⟩
  let u := a i0
  let v := a i1
  if v ≤ u then
    ∑ k ∈ Finset.range (u - v + 1),
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j =>
          if j = i0 then u - k else if j = i1 then v + k else a j) 1
  else
    - ∑ k ∈ Finset.range (v - u - 1),
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j =>
          if j = i0 then v - 1 - k else if j = i1 then u + 1 + k else a j) 1

/-- The Demazure (isobaric divided difference) operator `pi_i`. -/
def pi {l : ℕ} (i : Fin (l - 1)) (f : MvPolynomial (Fin l) ℤ) : MvPolynomial (Fin l) ℤ :=
  ∑ a ∈ f.support, MvPolynomial.coeff a f • piMonom i a

/-- The Demazure atom operator `piHat_i = pi_i - id`. -/
def piHat {l : ℕ} (i : Fin (l - 1)) (f : MvPolynomial (Fin l) ℤ) : MvPolynomial (Fin l) ℤ :=
  pi i f - f

/-- Weighted sum strictly decreased by adjacent swaps sorting `a` into weakly decreasing order. -/
def sortWeight {l : ℕ} (a : Fin l → ℕ) : ℕ :=
  ∑ p : Fin l, p.val * a p

/-- First adjacent ascent index `i` with `a i < a (i + 1)`, if any. -/
def firstAscent {l : ℕ} (a : Fin l → ℕ) : Option (Fin (l - 1)) :=
  (List.finRange (l - 1)).find? fun i =>
    decide (a ⟨i.val, by omega⟩ < a ⟨i.val + 1, by omega⟩)

/-- Key polynomial (Demazure character) `K_a(x)` for a weak composition `a : Fin l → ℕ`. -/
def demazureKey {l : ℕ} (a : Fin l → ℕ) : MvPolynomial (Fin l) ℤ :=
  match _h : firstAscent a with
  | none => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1
  | some i => pi i (demazureKey (fun k => a (swapVar i k)))
termination_by sortWeight a
decreasing_by
  have hmem := List.find?_some _h
  simp only [decide_eq_true_eq] at hmem
  let i0 : Fin l := ⟨i.val, by omega⟩
  let i1 : Fin l := ⟨i.val + 1, by omega⟩
  have _hlt : a i0 < a i1 := hmem
  unfold sortWeight
  have hswap : ∀ k : Fin l, k ≠ i0 → k ≠ i1 →
      k.val * a (swapVar i k) = k.val * a k := by
    intro k hk0 hk1
    have h1 : k.val ≠ i.val := fun he => hk0 (Fin.ext he)
    have h2 : k.val ≠ i.val + 1 := fun he => hk1 (Fin.ext he)
    simp [swapVar, h1, h2]
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hi0 : swapVar i i0 = i1 := by
    ext; simp [swapVar, i0, i1]
  have hi1 : swapVar i i1 = i0 := by
    ext; simp [swapVar, i0, i1]
  have hsum1 : ∑ p : Fin l, p.val * a (swapVar i p) =
      i0.val * a i1 + i1.val * a i0 +
        ∑ p ∈ (Finset.univ.erase i0).erase i1, p.val * a p := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
    rw [hi0, hi1]
    have hs : ∑ p ∈ (Finset.univ.erase i0).erase i1, p.val * a (swapVar i p) =
        ∑ p ∈ (Finset.univ.erase i0).erase i1, p.val * a p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_erase] at hp
      exact hswap p (Finset.ne_of_mem_erase hp.2) hp.1
    rw [hs]
    omega
  have hsum2 : ∑ p : Fin l, p.val * a p =
      i0.val * a i0 + i1.val * a i1 +
        ∑ p ∈ (Finset.univ.erase i0).erase i1, p.val * a p := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
    omega
  rw [hsum1, hsum2]
  have : i0.val + 1 = i1.val := rfl
  nlinarith

/-- Demazure atom `A_a(x)` for a weak composition `a : Fin l → ℕ`. -/
def demazureAtom {l : ℕ} (a : Fin l → ℕ) : MvPolynomial (Fin l) ℤ :=
  match _h : firstAscent a with
  | none => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1
  | some i => piHat i (demazureAtom (fun k => a (swapVar i k)))
termination_by sortWeight a
decreasing_by
  have hmem := List.find?_some _h
  simp only [decide_eq_true_eq] at hmem
  let i0 : Fin l := ⟨i.val, by omega⟩
  let i1 : Fin l := ⟨i.val + 1, by omega⟩
  have _hlt : a i0 < a i1 := hmem
  unfold sortWeight
  have hswap : ∀ k : Fin l, k ≠ i0 → k ≠ i1 →
      k.val * a (swapVar i k) = k.val * a k := by
    intro k hk0 hk1
    have h1 : k.val ≠ i.val := fun he => hk0 (Fin.ext he)
    have h2 : k.val ≠ i.val + 1 := fun he => hk1 (Fin.ext he)
    simp [swapVar, h1, h2]
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hi0 : swapVar i i0 = i1 := by
    ext; simp [swapVar, i0, i1]
  have hi1 : swapVar i i1 = i0 := by
    ext; simp [swapVar, i0, i1]
  have hsum1 : ∑ p : Fin l, p.val * a (swapVar i p) =
      i0.val * a i1 + i1.val * a i0 +
        ∑ p ∈ (Finset.univ.erase i0).erase i1, p.val * a p := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
    rw [hi0, hi1]
    have hs : ∑ p ∈ (Finset.univ.erase i0).erase i1, p.val * a (swapVar i p) =
        ∑ p ∈ (Finset.univ.erase i0).erase i1, p.val * a p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_erase] at hp
      exact hswap p (Finset.ne_of_mem_erase hp.2) hp.1
    rw [hs]
    omega
  have hsum2 : ∑ p : Fin l, p.val * a p =
      i0.val * a i0 + i1.val * a i1 +
        ∑ p ∈ (Finset.univ.erase i0).erase i1, p.val * a p := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
    omega
  rw [hsum1, hsum2]
  have : i0.val + 1 = i1.val := rfl
  nlinarith

/-- An ordinary (non-ragged-right) skew diagram `beta / alpha` in French notation with `rows > 0`. -/
structure SkewDiagram where
  rows : ℕ
  rows_pos : 0 < rows
  alpha : Fin rows → ℤ
  beta : Fin rows → ℤ
  alpha_anti : Antitone alpha
  beta_anti : Antitone beta
  le : ∀ j, alpha j ≤ beta j

/-- Total number of rows across a tuple of skew diagrams. -/
def totalRows (ν : List SkewDiagram) : ℕ :=
  ∑ c : Fin ν.length, (ν[c]).rows

/-- Global row index in `Fin (totalRows ν)` for component `c` and local row `r`. -/
def globalRow (ν : List SkewDiagram) (c : Fin ν.length) (r : Fin (ν[c]).rows) :
    Fin (totalRows ν) :=
  finSigmaFinEquiv ⟨c, r⟩

/-- End content `beta_j - j` (0-indexed `j`) of each global row in `ν`. -/
def endContent (ν : List SkewDiagram) (g : Fin (totalRows ν)) : ℤ :=
  let cr := finSigmaFinEquiv.symm g
  (ν[cr.1]).beta cr.2 - (cr.2.val : ℤ)

/-- Standard compatible flag bound (0-indexed upper bound in `ℕ`) for global row `g`. -/
def standardFlagBound (ν : List SkewDiagram) (g : Fin (totalRows ν)) : ℕ :=
  (Finset.univ.filter fun g' : Fin (totalRows ν) =>
    endContent ν g < endContent ν g' ∨
      (endContent ν g = endContent ν g' ∧ g < g')).card

/-- A box in a tuple `ν` of ordinary skew diagrams. -/
structure Box (ν : List SkewDiagram) where
  comp : Fin ν.length
  row : Fin (ν[comp]).rows
  col : ℤ
  hcol : (ν[comp]).alpha row < col ∧ col ≤ (ν[comp]).beta row
  deriving DecidableEq

/-- Finite equivalence for `Box ν` to derive `Fintype (Box ν)`. -/
def boxEquiv (ν : List SkewDiagram) :
    Box ν ≃ (c : Fin ν.length) × (r : Fin (ν[c]).rows) ×
      Fin ((ν[c]).beta r - (ν[c]).alpha r).toNat where
  toFun b := ⟨b.comp, b.row, ⟨(b.col - (ν[b.comp]).alpha b.row - 1).toNat, by
    have h1 := b.hcol.1
    have h2 := b.hcol.2
    omega⟩⟩
  invFun p := ⟨p.1, p.2.1, (ν[p.1]).alpha p.2.1 + 1 + (p.2.2.val : ℤ), by
    have hp := p.2.2.isLt
    omega⟩
  left_inv b := by
    rcases b with ⟨comp, row, col, hcol⟩
    simp only [Box.mk.injEq, heq_eq_eq, true_and]
    have h1 := hcol.1
    omega
  right_inv p := by
    rcases p with ⟨c, r, ⟨k, hk⟩⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff]
    omega

instance (ν : List SkewDiagram) : Fintype (Box ν) :=
  Fintype.ofEquiv _ (boxEquiv ν).symm

/-- Content `col - (row + 1)` of a box (where `col` is the northeast x-coordinate). -/
def Box.content {ν : List SkewDiagram} (b : Box ν) : ℤ :=
  b.col - (b.row.val + 1 : ℤ)

/-- Flagged semistandard tableau on `ν` for the standard compatible permutation and single-variable
alphabet `1, ..., totalRows ν` (0-indexed in `Fin (totalRows ν)`). -/
structure FlaggedSSYT (ν : List SkewDiagram) where
  entry : Box ν → Fin (totalRows ν)
  row_mono : ∀ b₁ b₂ : Box ν,
    b₁.comp = b₂.comp → b₁.row.val = b₂.row.val → b₁.col ≤ b₂.col →
      entry b₁ ≤ entry b₂
  col_strict : ∀ b₁ b₂ : Box ν,
    b₁.comp = b₂.comp → b₁.row.val < b₂.row.val → b₁.col = b₂.col →
      entry b₁ < entry b₂
  flag_bound : ∀ b : Box ν,
    (entry b).val ≤ standardFlagBound ν (globalRow ν b.comp b.row)

instance (ν : List SkewDiagram) : Fintype (FlaggedSSYT ν) :=
  Fintype.ofEquiv
    { f : Box ν → Fin (totalRows ν) //
      (∀ b₁ b₂ : Box ν, b₁.comp = b₂.comp → b₁.row.val = b₂.row.val →
        b₁.col ≤ b₂.col → f b₁ ≤ f b₂) ∧
      (∀ b₁ b₂ : Box ν, b₁.comp = b₂.comp → b₁.row.val < b₂.row.val →
        b₁.col = b₂.col → f b₁ < f b₂) ∧
      (∀ b : Box ν, (f b).val ≤ standardFlagBound ν (globalRow ν b.comp b.row)) }
    { toFun := fun ⟨f, h1, h2, h3⟩ => ⟨f, h1, h2, h3⟩
      invFun := fun T => ⟨T.entry, T.row_mono, T.col_strict, T.flag_bound⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Attacking pair predicate on boxes of `ν`. -/
def Attacking {ν : List SkewDiagram} (b₁ b₂ : Box ν) : Prop :=
  (b₁.comp < b₂.comp ∧ b₂.content = b₁.content) ∨
    (b₂.comp < b₁.comp ∧ b₂.content = b₁.content + 1)

instance {ν : List SkewDiagram} (b₁ b₂ : Box ν) : Decidable (Attacking b₁ b₂) := by
  unfold Attacking
  infer_instance

/-- Number of attacking inversions `inv(T)` in a flagged semistandard tableau `T`. -/
def invCount {ν : List SkewDiagram} (T : FlaggedSSYT ν) : ℕ :=
  (Finset.univ.filter fun p : Box ν × Box ν =>
    Attacking p.1 p.2 ∧ T.entry p.2 < T.entry p.1).card

/-- Standard-flag LLT polynomial `G_{nu, sigma}[x_1, ..., x_l; t]` in `(ℤ[t])[x_1, ..., x_l]`. -/
def flaggedLLT (ν : List SkewDiagram) : MvPolynomial (Fin (totalRows ν)) (Polynomial ℤ) :=
  ∑ T : FlaggedSSYT ν,
    MvPolynomial.monomial (∑ b : Box ν, Finsupp.single (T.entry b) 1)
      (Polynomial.X ^ invCount T)

/-- Atom positivity: `f` expands in the Demazure atom basis with coefficients in `ℕ[t]`. -/
def IsAtomPositive {l : ℕ} (f : MvPolynomial (Fin l) (Polynomial ℤ)) : Prop :=
  ∃ (S : Finset (Fin l → ℕ)) (c : (Fin l → ℕ) → Polynomial ℤ),
    (∀ μ ∈ S, ∀ k : ℕ, 0 ≤ (c μ).coeff k) ∧
      f = ∑ μ ∈ S, MvPolynomial.C (c μ) * MvPolynomial.map Polynomial.C (demazureAtom μ)

end

/-- Conjecture 6.6.1 of Blasiak-Haiman-Morse-Pun-Seelinger (arXiv:2506.09015):
every flagged LLT polynomial indexed by ordinary (non-ragged-right) skew diagrams and the
standard compatible permutation is Demazure atom positive. -/
theorem main : ∀ (ν : List SkewDiagram), IsAtomPositive (flaggedLLT ν) := by
  sorry

end OMA.S_arxiv_2506_09015
