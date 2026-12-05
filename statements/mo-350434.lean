import Mathlib

/-!
# Complete invariant of filtered chain complexes under chain homotopy equivalence

Source: https://mathoverflow.net/questions/350434/complete-invariant-of-filtered-chain-complexes-under-chain-homotopy-equivalence
Credit: @xor2k

The question (alesia, MathOverflow 350434, 14 January 2020) reads:
  Betti numbers are a complete invariant of chain complexes of vector spaces modulo chain homotopy
  equivalence.
  Can we similarly find complete invariants for (say, finite dimensional) filtered chain complexes?
  In particular, do the dimensions of the spaces appearing in the spectral sequence give a complete
  invariant?

What is stated: the answer YES to the last sentence, in the following reading. Two finite
dimensional filtered chain complexes of vector spaces over a field are filtered chain homotopy
equivalent if and only if all the spaces `E_r^{p}` in total degree `n` of their spectral sequences
have the same dimensions, for all pages `r ≥ 1`, all filtration degrees `p` and all degrees `n`.
The first sentence of the question (find complete invariants) is open-ended; it is answered by the
statement only in so far as the page dimensions are such an invariant.

This is a known fact, not a new result: it is the normal form (canonical form) of a filtered
complex over a field of S. Barannikov (The framed Morse complex and its invariants, 1994), in
today's words the barcode decomposition of persistent homology for a filtered complex,
together with the known dictionary between the barcode and the pages of the spectral sequence
(for example S. Basu and L. Parida, Spectral sequences, exact couples and persistent homology of
filtrations, 2017).

Reading choices.
* Coefficients: an arbitrary field `k` (the question says vector spaces).
* Finite dimensional: every `C_n` is finite dimensional and `C_n = 0` for all but finitely many
  `n` (the total dimension is finite). The complex is graded by the integers, the differential
  lowers the degree by one.
* Filtration: an increasing family of subcomplexes `F_p C`, `p` an integer, which is finite:
  `F_p C = 0` for some `p` and `F_p C = C` for some `p`. For a finite dimensional complex this is
  the same as exhaustive and separated; a comment on the page (Henrik Rüping) shows that without
  such a condition the claim fails for infinite dimensional complexes, and the asker answered that
  the finiteness requirement was added to make things simple.
* Equivalence: filtered chain homotopy equivalence, that is a chain homotopy equivalence in which
  the two chain maps and the two chain homotopies all preserve the filtration. (If the homotopies
  are not required to preserve the filtration, the pages are not invariant.)
* The spaces of the spectral sequence: `E_r^p = Z_r^p / (Z_{r-1}^{p-1} + d Z_{r-1}^{p+r-1})` with
  `Z_r^p = { x ∈ F_p C : d x ∈ F_{p-r} C }`, the standard formula, taken in every degree `n`
  (in the usual bigrading this is `E_r^{p,q}` with `q = n - p`).
* Pages `r ≥ 1` only: the page `E_0 = F_p / F_{p-1}` is not invariant under filtered homotopy
  equivalence (a pair `x ↦ d x` in one filtration level is filtered contractible), so with `E_0`
  included the dimensions would not be an invariant at all.
-/

namespace OMA.S_mo_350434

open CategoryTheory

/-- A finite increasing filtration of a chain complex of `k`-vector spaces by subcomplexes. -/
structure Filtration {k : Type} [Field k] (C : ChainComplex (ModuleCat k) ℤ) where
  /-- `F p n` is the part of filtration degree at most `p` in degree `n`. -/
  F : ℤ → ∀ n : ℤ, Submodule k (C.X n)
  mono : ∀ p q n, p ≤ q → F p n ≤ F q n
  d_mem : ∀ p i j, ∀ x ∈ F p i, (C.d i j).hom x ∈ F p j
  bot : ∃ p, ∀ n, F p n = ⊥
  top : ∃ p, ∀ n, F p n = ⊤

variable {k : Type} [Field k] {C D : ChainComplex (ModuleCat k) ℤ}

/-- `Z_r^p` in degree `n`: the elements of `F_p C_n` whose boundary lies in `F_{p-r}`. -/
def Z (Φ : Filtration C) (r p n : ℤ) : Submodule k (C.X n) :=
  Φ.F p n ⊓ (Φ.F (p - r) (n - 1)).comap (C.d n (n - 1)).hom

/-- The denominator `Z_{r-1}^{p-1} + d Z_{r-1}^{p+r-1}` of the page `E_r^p` in degree `n`. -/
def B (Φ : Filtration C) (r p n : ℤ) : Submodule k (C.X n) :=
  Z Φ (r - 1) (p - 1) n ⊔ (Z Φ (r - 1) (p + r - 1) (n + 1)).map (C.d (n + 1) n).hom

/-- The dimension of `E_r^p = Z_r^p / (Z_{r-1}^{p-1} + d Z_{r-1}^{p+r-1})` in degree `n`. -/
noncomputable def pageDim (Φ : Filtration C) (r p n : ℤ) : ℕ :=
  Module.finrank k (Z Φ r p n ⧸ (B Φ r p n).comap (Z Φ r p n).subtype)

/-- A chain map that preserves the filtrations. -/
def FiltHom (Φ : Filtration C) (Ψ : Filtration D) (f : C ⟶ D) : Prop :=
  ∀ p n, ∀ x ∈ Φ.F p n, (f.f n).hom x ∈ Ψ.F p n

/-- A chain homotopy that preserves the filtrations. -/
def FiltHtpy (Φ : Filtration C) (Ψ : Filtration D) {f g : C ⟶ D} (h : Homotopy f g) : Prop :=
  ∀ p i j, ∀ x ∈ Φ.F p i, (h.hom i j).hom x ∈ Ψ.F p j

/-- Filtered chain homotopy equivalence: the two maps and the two homotopies are filtered. -/
def FiltHomotopyEquivalent (Φ : Filtration C) (Ψ : Filtration D) : Prop :=
  ∃ e : HomotopyEquiv C D, FiltHom Φ Ψ e.hom ∧ FiltHom Ψ Φ e.inv ∧
    FiltHtpy Φ Φ e.homotopyHomInvId ∧ FiltHtpy Ψ Ψ e.homotopyInvHomId

theorem main : ∀ (k : Type) [Field k] (C D : ChainComplex (ModuleCat k) ℤ),
    (∀ n, FiniteDimensional k (C.X n)) →
    (∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (C.X n)) →
    (∀ n, FiniteDimensional k (D.X n)) →
    (∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (D.X n)) →
    ∀ (Φ : Filtration C) (Ψ : Filtration D),
    (FiltHomotopyEquivalent Φ Ψ ↔
      ∀ r p n : ℤ, 1 ≤ r → pageDim Φ r p n = pageDim Ψ r p n) := by
  sorry

end OMA.S_mo_350434
