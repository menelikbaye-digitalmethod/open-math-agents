import OMAStatements.S_oeis_a195806

namespace OMA.P_oeis_a195806

open OMA.S_oeis_a195806
open scoped Classical

/-!
## Proof of Manuel Kauers & Christoph Koutschan's OEIS A195806 Conjectures

We prove both the six-branch degree-6 quasi-polynomial closed form and the order-14 linear
recurrence for `a195806 n`, the number of `5 × 5 × 5` `0..n` triangular arrays with zero corners
and equal row/diagonal sums for each line length.

1. **Exact 2D Factorization**: Eliminating the 6 linearly dependent cells in terms of
   `(u, v) = (a - j, a - i) ∈ ℤ²` and the 4 independent variables `(g, i, k, l)` reduces the
   6-dimensional lattice point count to a 2D sum over `(u, v) ∈ ℤ²`:
     `a195806 n = ∑ (u, v), (n + 1 - s1 u v)₊² * (n + 1 - s2 u v)₊²`,
   where `s1 u v = max(|u|, |v|, |u - v|)` and `s2 u v = max(|u + v|, |2u - v|, |2v - u|)`.
2. **12-Fold `D₆` Dihedral Symmetry**: Both `s1` and `s2` are invariant under the 12 symmetries
   of the hexagonal lattice `A₂`, collapsing the 2D sum to a single fundamental wedge
   `0 ≤ 2v ≤ u, 2u - v ≤ n` where `s1 = u` and `s2 = 2u - v` are purely linear.
3. **Exact Polynomial Summation**: Splitting `v` by parity and `n = 6q + r` (`0 ≤ r < 6`),
   Faulhaber's degree-5 polynomial sum identity evaluates all 6 branches in closed form.
4. **Order-14 Recurrence**: Follows directly from the 6-branch quasi-polynomial by `ring`.
-/

/-! ### Stage 1: Linear elimination and 2D interval factorization -/

private def span3 (a b c : ℤ) : ℤ :=
  max (max a b) c - min (min a b) c

private def s1 (u v : ℤ) : ℤ :=
  max (max |u| |v|) |u - v|

private def s2 (u v : ℤ) : ℤ :=
  max (max |u + v| |2 * u - v|) |2 * v - u|

private lemma span3_zero_eq (a b : ℤ) :
    span3 0 a b = max (max |a| |b|) |a - b| := by
  unfold span3
  simp only [abs_eq_max_neg]
  omega

private lemma span3_g (u v : ℤ) : span3 0 (-(u + v)) (u - 2 * v) = s2 u v := by
  rw [span3_zero_eq]
  unfold s2
  have h1 : |-(u + v)| = |u + v| := abs_neg _
  have h2 : |u - 2 * v| = |2 * v - u| := by rw [← abs_neg]; ring_nf
  have h3 : |-(u + v) - (u - 2 * v)| = |2 * u - v| := by rw [← abs_neg]; ring_nf
  rw [h1, h2, h3]
  omega

private lemma span3_i (u v : ℤ) : span3 0 (-(u - v)) v = s1 u v := by
  rw [span3_zero_eq]
  unfold s1
  have h1 : |-(u - v)| = |u - v| := abs_neg _
  have h2 : |-(u - v) - v| = |u| := by rw [← abs_neg]; ring_nf
  rw [h1, h2]
  omega

private lemma span3_k (u v : ℤ) : span3 0 (-2 * u + v) (2 * v - u) = s2 u v := by
  rw [span3_zero_eq]
  unfold s2
  have h1 : |-2 * u + v| = |2 * u - v| := by rw [← abs_neg]; ring_nf
  have h2 : |-2 * u + v - (2 * v - u)| = |u + v| := by rw [← abs_neg]; ring_nf
  rw [h1, h2]
  omega

private lemma span3_l (u v : ℤ) : span3 0 (-v) (u - v) = s1 u v := by
  rw [span3_zero_eq]
  unfold s1
  have h1 : |-v| = |v| := abs_neg _
  have h2 : |-v - (u - v)| = |u| := by rw [← abs_neg]; ring_nf
  rw [h1, h2]
  omega

private lemma s1_le_s2 (u v : ℤ) : s1 u v ≤ s2 u v := by
  unfold s1 s2
  simp only [abs_eq_max_neg]
  omega

private lemma abs_le_s2 (u v : ℤ) : |u| ≤ s2 u v ∧ |v| ≤ s2 u v := by
  have h := s1_le_s2 u v
  unfold s1 at h
  omega

private lemma card_interval_three (n : ℕ) (p q : ℤ) :
    Fintype.card {x : Fin (n + 1) //
      0 ≤ (x.val : ℤ) + p ∧ (x.val : ℤ) + p ≤ (n : ℤ) ∧
      0 ≤ (x.val : ℤ) + q ∧ (x.val : ℤ) + q ≤ (n : ℤ)} =
    ((n : ℤ) + 1 - span3 0 p q).toNat := by
  let lo : ℤ := max 0 (max (-p) (-q))
  let hi : ℤ := min (n : ℤ) (min ((n : ℤ) - p) ((n : ℤ) - q))
  let S := Finset.Icc lo hi
  have heq : Fintype.card {x : Fin (n + 1) //
      0 ≤ (x.val : ℤ) + p ∧ (x.val : ℤ) + p ≤ (n : ℤ) ∧
      0 ≤ (x.val : ℤ) + q ∧ (x.val : ℤ) + q ≤ (n : ℤ)} = S.card := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨(x.val : ℤ), Finset.mem_Icc.mpr (by
          dsimp only [lo, hi]; omega)⟩
        invFun := fun ⟨z, hz⟩ =>
          have hz' := Finset.mem_Icc.mp hz
          have hz0 : 0 ≤ z := by dsimp only [lo] at hz'; omega
          have hzn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
          ⟨⟨z.toNat, by dsimp only [lo, hi] at hz'; omega⟩, by
            dsimp only [lo, hi] at hz' ⊢; omega⟩
        left_inv := fun ⟨⟨x, hx⟩, _⟩ => by ext; simp
        right_inv := fun ⟨z, hz⟩ => by
          have hz' := Finset.mem_Icc.mp hz
          ext; dsimp only; exact Int.toNat_of_nonneg (by dsimp only [lo] at hz'; omega) }
  rw [heq, Int.card_Icc]
  congr 1
  dsimp only [lo, hi, span3]
  omega

private lemma isValidTri5_iff_eqs {n : ℕ} (M : TriArray5 n) :
    IsValidTri5 M ↔
      cell M 0 0 (by omega) (by omega) = 0 ∧
      cell M 4 0 (by omega) (by omega) = 0 ∧
      cell M 4 4 (by omega) (by omega) = 0 ∧
      cell M 1 0 (by omega) (by omega) + cell M 1 1 (by omega) (by omega) =
        cell M 3 3 (by omega) (by omega) + cell M 4 3 (by omega) (by omega) ∧
      cell M 1 0 (by omega) (by omega) + cell M 1 1 (by omega) (by omega) =
        cell M 3 0 (by omega) (by omega) + cell M 4 1 (by omega) (by omega) ∧
      cell M 2 0 (by omega) (by omega) + cell M 2 1 (by omega) (by omega) +
        cell M 2 2 (by omega) (by omega) =
        cell M 2 2 (by omega) (by omega) + cell M 3 2 (by omega) (by omega) +
        cell M 4 2 (by omega) (by omega) ∧
      cell M 2 0 (by omega) (by omega) + cell M 2 1 (by omega) (by omega) +
        cell M 2 2 (by omega) (by omega) =
        cell M 2 0 (by omega) (by omega) + cell M 3 1 (by omega) (by omega) +
        cell M 4 2 (by omega) (by omega) ∧
      cell M 3 0 (by omega) (by omega) + cell M 3 1 (by omega) (by omega) +
        cell M 3 2 (by omega) (by omega) + cell M 3 3 (by omega) (by omega) =
        cell M 1 1 (by omega) (by omega) + cell M 2 1 (by omega) (by omega) +
        cell M 3 1 (by omega) (by omega) + cell M 4 1 (by omega) (by omega) ∧
      cell M 3 0 (by omega) (by omega) + cell M 3 1 (by omega) (by omega) +
        cell M 3 2 (by omega) (by omega) + cell M 3 3 (by omega) (by omega) =
        cell M 1 0 (by omega) (by omega) + cell M 2 1 (by omega) (by omega) +
        cell M 3 2 (by omega) (by omega) + cell M 4 3 (by omega) (by omega) ∧
      cell M 4 0 (by omega) (by omega) + cell M 4 1 (by omega) (by omega) +
        cell M 4 2 (by omega) (by omega) + cell M 4 3 (by omega) (by omega) +
        cell M 4 4 (by omega) (by omega) =
        cell M 0 0 (by omega) (by omega) + cell M 1 0 (by omega) (by omega) +
        cell M 2 0 (by omega) (by omega) + cell M 3 0 (by omega) (by omega) +
        cell M 4 0 (by omega) (by omega) ∧
      cell M 4 0 (by omega) (by omega) + cell M 4 1 (by omega) (by omega) +
        cell M 4 2 (by omega) (by omega) + cell M 4 3 (by omega) (by omega) +
        cell M 4 4 (by omega) (by omega) =
        cell M 0 0 (by omega) (by omega) + cell M 1 1 (by omega) (by omega) +
        cell M 2 2 (by omega) (by omega) + cell M 3 3 (by omega) (by omega) +
        cell M 4 4 (by omega) (by omega) := by
  simp only [IsValidTri5, rowSum, diagLSum, diagRSum, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.sum_univ_four, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
  tauto

private abbrev Box (n : ℕ) :=
  {p : ℤ × ℤ // -(n : ℤ) ≤ p.1 ∧ p.1 ≤ (n : ℤ) ∧ -(n : ℤ) ≤ p.2 ∧ p.2 ≤ (n : ℤ)}

private abbrev FiberG (n : ℕ) (u v : ℤ) :=
  {g : Fin (n + 1) //
    0 ≤ (g.val : ℤ) + (-(u + v)) ∧ (g.val : ℤ) + (-(u + v)) ≤ (n : ℤ) ∧
    0 ≤ (g.val : ℤ) + (u - 2 * v) ∧ (g.val : ℤ) + (u - 2 * v) ≤ (n : ℤ)}

private abbrev FiberI (n : ℕ) (u v : ℤ) :=
  {i : Fin (n + 1) //
    0 ≤ (i.val : ℤ) + (-(u - v)) ∧ (i.val : ℤ) + (-(u - v)) ≤ (n : ℤ) ∧
    0 ≤ (i.val : ℤ) + v ∧ (i.val : ℤ) + v ≤ (n : ℤ)}

private abbrev FiberK (n : ℕ) (u v : ℤ) :=
  {k : Fin (n + 1) //
    0 ≤ (k.val : ℤ) + (-2 * u + v) ∧ (k.val : ℤ) + (-2 * u + v) ≤ (n : ℤ) ∧
    0 ≤ (k.val : ℤ) + (2 * v - u) ∧ (k.val : ℤ) + (2 * v - u) ≤ (n : ℤ)}

private abbrev FiberL (n : ℕ) (u v : ℤ) :=
  {l : Fin (n + 1) //
    0 ≤ (l.val : ℤ) + (-v) ∧ (l.val : ℤ) + (-v) ≤ (n : ℤ) ∧
    0 ≤ (l.val : ℤ) + (u - v) ∧ (l.val : ℤ) + (u - v) ≤ (n : ℤ)}

private abbrev ParamType (n : ℕ) :=
  Σ p : Box n, FiberG n p.1.1 p.1.2 × FiberI n p.1.1 p.1.2 ×
    FiberK n p.1.1 p.1.2 × FiberL n p.1.1 p.1.2

private def buildTriArray5 {n : ℕ} (u v : ℤ)
    (g : FiberG n u v) (i : FiberI n u v) (k : FiberK n u v) (l : FiberL n u v) :
    TriArray5 n := fun ⟨(r, c), hcr⟩ =>
  match r.val, c.val with
  | 0, 0 => ⟨0, Nat.zero_lt_succ n⟩
  | 1, 0 => ⟨((i.1.val : ℤ) + v).toNat, by have := i.2; omega⟩
  | 1, 1 => ⟨((l.1.val : ℤ) + (-v)).toNat, by have := l.2; omega⟩
  | 2, 0 => ⟨((k.1.val : ℤ) + (-2 * u + v)).toNat, by have := k.2; omega⟩
  | 2, 1 => ⟨((g.1.val : ℤ) + (u - 2 * v)).toNat, by have := g.2; omega⟩
  | 2, 2 => ⟨((k.1.val : ℤ) + (2 * v - u)).toNat, by have := k.2; omega⟩
  | 3, 0 => ⟨((l.1.val : ℤ) + (u - v)).toNat, by have := l.2; omega⟩
  | 3, 1 => g.1
  | 3, 2 => ⟨((g.1.val : ℤ) + (-(u + v))).toNat, by have := g.2; omega⟩
  | 3, 3 => i.1
  | 4, 0 => ⟨0, Nat.zero_lt_succ n⟩
  | 4, 1 => ⟨((i.1.val : ℤ) + (-(u - v))).toNat, by have := i.2; omega⟩
  | 4, 2 => k.1
  | 4, 3 => l.1
  | 4, 4 => ⟨0, Nat.zero_lt_succ n⟩
  | _, _ => ⟨0, Nat.zero_lt_succ n⟩

private lemma buildTriArray5_valid {n : ℕ} (u v : ℤ)
    (g : FiberG n u v) (i : FiberI n u v) (k : FiberK n u v) (l : FiberL n u v) :
    IsValidTri5 (buildTriArray5 u v g i k l) := by
  rw [isValidTri5_iff_eqs]
  have hg := g.2
  have hi := i.2
  have hk := k.2
  have hl := l.2
  simp only [cell, buildTriArray5]
  have e1 : ((((i.1.val : ℤ) + v).toNat : ℕ) : ℤ) = (i.1.val : ℤ) + v := Int.toNat_of_nonneg (by omega)
  have e2 : ((((l.1.val : ℤ) + -v).toNat : ℕ) : ℤ) = (l.1.val : ℤ) + -v := Int.toNat_of_nonneg (by omega)
  have e3 : ((((k.1.val : ℤ) + (-2 * u + v)).toNat : ℕ) : ℤ) = (k.1.val : ℤ) + (-2 * u + v) := Int.toNat_of_nonneg (by omega)
  have e4 : ((((g.1.val : ℤ) + (u - 2 * v)).toNat : ℕ) : ℤ) = (g.1.val : ℤ) + (u - 2 * v) := Int.toNat_of_nonneg (by omega)
  have e5 : ((((k.1.val : ℤ) + (2 * v - u)).toNat : ℕ) : ℤ) = (k.1.val : ℤ) + (2 * v - u) := Int.toNat_of_nonneg (by omega)
  have e6 : ((((l.1.val : ℤ) + (u - v)).toNat : ℕ) : ℤ) = (l.1.val : ℤ) + (u - v) := Int.toNat_of_nonneg (by omega)
  have e7 : ((((g.1.val : ℤ) + -(u + v)).toNat : ℕ) : ℤ) = (g.1.val : ℤ) + -(u + v) := Int.toNat_of_nonneg (by omega)
  have e8 : ((((i.1.val : ℤ) + -(u - v)).toNat : ℕ) : ℤ) = (i.1.val : ℤ) + -(u - v) := Int.toNat_of_nonneg (by omega)
  simp only [true_and]
  repeat' constructor
  all_goals omega

private lemma fiber_heq {n : ℕ} {p1 p2 : Box n} (hp : p1 = p2)
    (x1 : FiberG n p1.1.1 p1.1.2 × FiberI n p1.1.1 p1.1.2 ×
      FiberK n p1.1.1 p1.1.2 × FiberL n p1.1.1 p1.1.2)
    (x2 : FiberG n p2.1.1 p2.1.2 × FiberI n p2.1.1 p2.1.2 ×
      FiberK n p2.1.1 p2.1.2 × FiberL n p2.1.1 p2.1.2)
    (h1 : x1.1.1 = x2.1.1) (h2 : x1.2.1.1 = x2.2.1.1)
    (h3 : x1.2.2.1.1 = x2.2.2.1.1) (h4 : x1.2.2.2.1 = x2.2.2.2.1) :
    HEq x1 x2 := by
  subst hp
  exact heq_of_eq (Prod.ext (Subtype.ext h1)
    (Prod.ext (Subtype.ext h2) (Prod.ext (Subtype.ext h3) (Subtype.ext h4))))

private def triEquivParam (n : ℕ) :
    {M : TriArray5 n // IsValidTri5 M} ≃ ParamType n where
  toFun := fun ⟨M, hM⟩ =>
    let a : ℕ := cell M 1 0 (by decide) (by decide)
    let b : ℕ := cell M 1 1 (by decide) (by decide)
    let c : ℕ := cell M 2 0 (by decide) (by decide)
    let d : ℕ := cell M 2 1 (by decide) (by decide)
    let e : ℕ := cell M 2 2 (by decide) (by decide)
    let f : ℕ := cell M 3 0 (by decide) (by decide)
    let gF : Fin (n + 1) := M ⟨(⟨3, by decide⟩, ⟨1, by decide⟩), by decide⟩
    let h : ℕ := cell M 3 2 (by decide) (by decide)
    let iF : Fin (n + 1) := M ⟨(⟨3, by decide⟩, ⟨3, by decide⟩), by decide⟩
    let j : ℕ := cell M 4 1 (by decide) (by decide)
    let kF : Fin (n + 1) := M ⟨(⟨4, by decide⟩, ⟨2, by decide⟩), by decide⟩
    let lF : Fin (n + 1) := M ⟨(⟨4, by decide⟩, ⟨3, by decide⟩), by decide⟩
    let u : ℤ := (a : ℤ) - (j : ℤ)
    let v : ℤ := (a : ℤ) - (iF.val : ℤ)
    have hEq := (isValidTri5_iff_eqs M).mp hM
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (M ⟨(⟨1, by decide⟩, ⟨0, by decide⟩), by decide⟩).isLt
    have hb_le : b ≤ n := Nat.lt_succ_iff.mp (M ⟨(⟨1, by decide⟩, ⟨1, by decide⟩), by decide⟩).isLt
    have hc_le : c ≤ n := Nat.lt_succ_iff.mp (M ⟨(⟨2, by decide⟩, ⟨0, by decide⟩), by decide⟩).isLt
    have hd_le : d ≤ n := Nat.lt_succ_iff.mp (M ⟨(⟨2, by decide⟩, ⟨1, by decide⟩), by decide⟩).isLt
    have he_le : e ≤ n := Nat.lt_succ_iff.mp (M ⟨(⟨2, by decide⟩, ⟨2, by decide⟩), by decide⟩).isLt
    have hf_le : f ≤ n := Nat.lt_succ_iff.mp (M ⟨(⟨3, by decide⟩, ⟨0, by decide⟩), by decide⟩).isLt
    have hh_le : h ≤ n := Nat.lt_succ_iff.mp (M ⟨(⟨3, by decide⟩, ⟨2, by decide⟩), by decide⟩).isLt
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (M ⟨(⟨4, by decide⟩, ⟨1, by decide⟩), by decide⟩).isLt
    have hi_le : iF.val ≤ n := Nat.lt_succ_iff.mp iF.isLt
    have hbox : -(n : ℤ) ≤ u ∧ u ≤ (n : ℤ) ∧ -(n : ℤ) ≤ v ∧ v ≤ (n : ℤ) := by omega
    ⟨⟨(u, v), hbox⟩,
      ⟨gF, by
        have hg_eq : (gF.val : ℤ) + (-(u + v)) = (h : ℤ) ∧
            (gF.val : ℤ) + (u - 2 * v) = (d : ℤ) := by
          dsimp only [a, b, c, d, e, f, gF, h, iF, j, kF, lF, u, v, cell] at hEq ⊢
          omega
        dsimp only; omega⟩,
      ⟨iF, by
        have hi_eq : (iF.val : ℤ) + (-(u - v)) = (j : ℤ) ∧
            (iF.val : ℤ) + v = (a : ℤ) := by
          dsimp only [a, b, c, d, e, f, gF, h, iF, j, kF, lF, u, v, cell] at hEq ⊢
          omega
        dsimp only; omega⟩,
      ⟨kF, by
        have hk_eq : (kF.val : ℤ) + (-2 * u + v) = (c : ℤ) ∧
            (kF.val : ℤ) + (2 * v - u) = (e : ℤ) := by
          dsimp only [a, b, c, d, e, f, gF, h, iF, j, kF, lF, u, v, cell] at hEq ⊢
          omega
        dsimp only; omega⟩,
      ⟨lF, by
        have hl_eq : (lF.val : ℤ) + (-v) = (b : ℤ) ∧
            (lF.val : ℤ) + (u - v) = (f : ℤ) := by
          dsimp only [a, b, c, d, e, f, gF, h, iF, j, kF, lF, u, v, cell] at hEq ⊢
          omega
        dsimp only; omega⟩⟩
  invFun := fun ⟨⟨(u, v), _⟩, g, i, k, l⟩ =>
    ⟨buildTriArray5 u v g i k l, buildTriArray5_valid u v g i k l⟩
  left_inv := fun ⟨M, hM⟩ => by
    apply Subtype.ext
    funext ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, hcr⟩
    have hEq := (isValidTri5_iff_eqs M).mp hM
    simp only [cell] at hEq
    apply Fin.ext
    dsimp only [buildTriArray5, cell]
    interval_cases r <;> interval_cases c <;> simp_all <;> omega
  right_inv := fun ⟨⟨(u, v), hbox⟩, ⟨g, hg⟩, ⟨i, hi⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩ => by
    dsimp only at hi
    have hu : (((((i.val : ℤ) + v).toNat : ℕ) : ℤ) - (((i.val : ℤ) + -(u - v)).toNat : ℤ)) = u := by
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring
    have hv : (((((i.val : ℤ) + v).toNat : ℕ) : ℤ) - (i.val : ℤ)) = v := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    refine Sigma.ext (Subtype.ext (Prod.ext hu hv)) ?_
    exact fiber_heq (Subtype.ext (Prod.ext hu hv)) _ _ rfl rfl rfl rfl

private def term (n : ℕ) (u v : ℤ) : ℕ :=
  ((n : ℤ) + 1 - s1 u v).toNat ^ 2 * ((n : ℤ) + 1 - s2 u v).toNat ^ 2

private lemma a195806_eq_box_sum (n : ℕ) :
    a195806 n =
      ∑ p ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)),
        term n p.1 p.2 := by
  unfold a195806
  let S : Finset (ℤ × ℤ) := Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
  let hbox_eq : Box n ≃ S :=
    { toFun := fun ⟨(u, v), h⟩ => ⟨(u, v), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2⟩⟩⟩
      invFun := fun ⟨(u, v), h⟩ =>
        have h' := Finset.mem_product.mp h
        ⟨(u, v), ⟨(Finset.mem_Icc.mp h'.1).1, (Finset.mem_Icc.mp h'.1).2,
          (Finset.mem_Icc.mp h'.2).1, (Finset.mem_Icc.mp h'.2).2⟩⟩
      left_inv := fun ⟨(_, _), _⟩ => rfl
      right_inv := fun ⟨(_, _), _⟩ => rfl }
  let : Fintype (Box n) := Fintype.ofEquiv S hbox_eq.symm
  rw [Fintype.card_congr (triEquivParam n), Fintype.card_sigma]
  rw [Fintype.sum_equiv hbox_eq _ (fun p : S => term n p.1.1 p.1.2)]
  · exact Finset.sum_coe_sort S (fun p => term n p.1 p.2)
  · intro ⟨(u, v), _⟩
    simp only [Fintype.card_prod, card_interval_three, span3_g, span3_i, span3_k, span3_l,
      term, hbox_eq, Equiv.coe_fn_mk]
    ring

/-! ### Stage 2: 12-Fold `D₆` Symmetry Collapse to the Fundamental Wedge -/

private def d6 (i : Fin 12) (p : ℤ × ℤ) : ℤ × ℤ :=
  let u := p.1
  let v := p.2
  match i with
  | ⟨0, _⟩ => (u, v)
  | ⟨1, _⟩ => (-u, -v)
  | ⟨2, _⟩ => (v, u)
  | ⟨3, _⟩ => (-v, -u)
  | ⟨4, _⟩ => (u - v, -v)
  | ⟨5, _⟩ => (v - u, v)
  | ⟨6, _⟩ => (-v, u - v)
  | ⟨7, _⟩ => (v, v - u)
  | ⟨8, _⟩ => (-u, v - u)
  | ⟨9, _⟩ => (u, u - v)
  | ⟨10, _⟩ => (v - u, -u)
  | ⟨11, _⟩ => (u - v, u)

private lemma s1_eq_of_perm {a b c x y z : ℤ}
    (h : max (max |a| |b|) |c| = max (max |x| |y|) |z|) :
    max (max |a| |b|) |c| = max (max |x| |y|) |z| := h

private lemma max3_comm_12 (a b c : ℤ) : max (max a b) c = max (max b a) c := by
  rw [max_comm a b]

private lemma max3_rot (a b c : ℤ) : max (max a b) c = max (max b c) a := by
  rw [max_assoc, max_comm a]

private lemma d6_s1 (i : Fin 12) (p : ℤ × ℤ) :
    s1 (d6 i p).1 (d6 i p).2 = s1 p.1 p.2 := by
  rcases p with ⟨u, v⟩
  fin_cases i <;> dsimp only [d6, s1]
  · simp only [abs_neg, show -u - -v = -(u - v) by ring]
  · rw [max_comm |v| |u|, show v - u = -(u - v) by ring, abs_neg]
  · simp only [abs_neg, show -v - -u = u - v by ring, max_comm |v| |u|]
  · rw [show u - v - -v = u by ring, abs_neg, max3_rot, max_comm |v| |u|]
  · rw [show v - u - v = -u by ring, show v - u = -(u - v) by ring, abs_neg, abs_neg,
      max3_rot, max_comm |v| |u|]
  · rw [show -v - (u - v) = -u by ring, abs_neg, abs_neg, max3_rot, max3_rot]
  · rw [show v - (v - u) = u by ring, show v - u = -(u - v) by ring, abs_neg,
      max3_rot, max3_rot]
  · rw [show -u - (v - u) = -v by ring, show v - u = -(u - v) by ring, abs_neg, abs_neg, abs_neg,
      max_assoc, max_comm |u - v| |v|, ← max_assoc]
  · rw [show u - (u - v) = v by ring, max_assoc, max_comm |u - v| |v|, ← max_assoc]
  · rw [show v - u - -u = v by ring, show v - u = -(u - v) by ring, abs_neg, abs_neg,
      max_comm |u - v| |u|, max_assoc, max_comm |u - v| |v|, ← max_assoc]
  · rw [show u - v - u = -v by ring, abs_neg, max_assoc, max_comm |u| |v|, ← max_assoc,
      max_comm |u - v| |v|, max_assoc, max_comm |u - v| |u|, ← max_assoc, max_comm |v| |u|]

private lemma d6_s2 (i : Fin 12) (p : ℤ × ℤ) :
    s2 (d6 i p).1 (d6 i p).2 = s2 p.1 p.2 := by
  rcases p with ⟨u, v⟩
  fin_cases i <;> dsimp only [d6, s2]
  · rw [show -u + -v = -(u + v) by ring, show 2 * -u - -v = -(2 * u - v) by ring,
      show 2 * -v - -u = -(2 * v - u) by ring, abs_neg, abs_neg, abs_neg]
  · rw [show v + u = u + v by ring, max_assoc, max_comm |2 * v - u| |2 * u - v|, ← max_assoc]
  · rw [show -v + -u = -(u + v) by ring, show 2 * -v - -u = -(2 * v - u) by ring,
      show 2 * -u - -v = -(2 * u - v) by ring, abs_neg, abs_neg, abs_neg,
      max_assoc, max_comm |2 * v - u| |2 * u - v|, ← max_assoc]
  · rw [show u - v + -v = -(2 * v - u) by ring, show 2 * (u - v) - -v = 2 * u - v by ring,
      show 2 * -v - (u - v) = -(u + v) by ring, abs_neg, abs_neg,
      max_comm |2 * v - u| |2 * u - v|, max3_rot, max3_rot]
  · rw [show v - u + v = 2 * v - u by ring, show 2 * (v - u) - v = -(2 * u - v) by ring,
      show 2 * v - (v - u) = u + v by ring, abs_neg,
      max_comm |2 * v - u| |2 * u - v|, max3_rot, max3_rot]
  · rw [show -v + (u - v) = -(2 * v - u) by ring, show 2 * -v - (u - v) = -(u + v) by ring,
      show 2 * (u - v) - -v = 2 * u - v by ring, abs_neg, abs_neg, max3_rot]
  · rw [show v + (v - u) = 2 * v - u by ring, show 2 * v - (v - u) = u + v by ring,
      show 2 * (v - u) - v = -(2 * u - v) by ring, abs_neg, max3_rot]
  · rw [show -u + (v - u) = -(2 * u - v) by ring, show 2 * -u - (v - u) = -(u + v) by ring,
      show 2 * (v - u) - -u = 2 * v - u by ring, abs_neg, abs_neg, max_comm |2 * u - v| |u + v|]
  · rw [show u + (u - v) = 2 * u - v by ring, show 2 * u - (u - v) = u + v by ring,
      show 2 * (u - v) - u = -(2 * v - u) by ring, abs_neg, max_comm |2 * u - v| |u + v|]
  · rw [show v - u + -u = -(2 * u - v) by ring, show 2 * (v - u) - -u = 2 * v - u by ring,
      show 2 * -u - (v - u) = -(u + v) by ring, abs_neg, abs_neg, max3_rot, max3_rot]
  · rw [show u - v + u = 2 * u - v by ring, show 2 * (u - v) - u = -(2 * v - u) by ring,
      show 2 * u - (u - v) = u + v by ring, abs_neg, max3_rot, max3_rot]

private lemma d6_term (n : ℕ) (i : Fin 12) (p : ℤ × ℤ) :
    term n (d6 i p).1 (d6 i p).2 = term n p.1 p.2 := by
  simp only [term, d6_s1, d6_s2]

private def ray1 (i : Fin 6) (u : ℤ) : ℤ × ℤ :=
  match i.val with
  | 0 => (u, 0)
  | 1 => (-u, 0)
  | 2 => (0, u)
  | 3 => (0, -u)
  | 4 => (u, u)
  | _ => (-u, -u)

private def ray2 (i : Fin 6) (v : ℤ) : ℤ × ℤ :=
  match i.val with
  | 0 => (2 * v, v)
  | 1 => (-2 * v, -v)
  | 2 => (v, 2 * v)
  | 3 => (-v, -2 * v)
  | 4 => (v, -v)
  | _ => (-v, v)

private lemma ray1_s1_s2 (i : Fin 6) {u : ℤ} (hu : 0 ≤ u) :
    s1 (ray1 i u).1 (ray1 i u).2 = u ∧ s2 (ray1 i u).1 (ray1 i u).2 = 2 * u := by
  fin_cases i <;> simp only [ray1, s1, s2, abs_eq_max_neg] <;> omega

private lemma ray2_s1_s2 (i : Fin 6) {v : ℤ} (hv : 0 ≤ v) :
    s1 (ray2 i v).1 (ray2 i v).2 = 2 * v ∧ s2 (ray2 i v).1 (ray2 i v).2 = 3 * v := by
  fin_cases i <;> simp only [ray2, s1, s2, abs_eq_max_neg] <;> omega

private lemma wedge_s1_s2 {u v : ℤ} (hv : 0 < v) (huv : 2 * v < u) :
    s1 u v = u ∧ s2 u v = 2 * u - v := by
  simp only [s1, s2, abs_eq_max_neg]
  omega

private def wedgeInt (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (n / 3)).biUnion fun v =>
    (Finset.Icc (2 * v + 1) ((n + v) / 2)).image fun u => (v, u)

private lemma mem_wedgeInt {n : ℕ} {p : ℕ × ℕ} :
    p ∈ wedgeInt n ↔ 1 ≤ p.1 ∧ 2 * p.1 < p.2 ∧ 2 * p.2 - p.1 ≤ n := by
  unfold wedgeInt
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨hv1, hv3⟩, u, ⟨hu1, hu2⟩, hEq⟩
    cases hEq
    omega
  · rintro ⟨hp1, hp2, hp3⟩
    refine ⟨p.1, ⟨hp1, by omega⟩, p.2, ⟨by omega, by omega⟩, rfl⟩

private lemma s2_le_iff {x y m : ℤ} :
    s2 x y ≤ m ↔
      -m ≤ x + y ∧ x + y ≤ m ∧ -m ≤ 2 * x - y ∧ 2 * x - y ≤ m ∧
      -m ≤ 2 * y - x ∧ 2 * y - x ≤ m := by
  unfold s2
  simp only [abs_eq_max_neg]
  omega

private def wedgeFormula (n : ℕ) : ℕ :=
  (n + 1) ^ 4
  + 6 * ∑ u ∈ Finset.Icc 1 (n / 2), (n + 1 - u) ^ 2 * (n + 1 - 2 * u) ^ 2
  + 6 * ∑ v ∈ Finset.Icc 1 (n / 3), (n + 1 - 2 * v) ^ 2 * (n + 1 - 3 * v) ^ 2
  + 12 * ∑ v ∈ Finset.Icc 1 (n / 3),
      ∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
        (n + 1 - u) ^ 2 * (n + 1 + v - 2 * u) ^ 2

private def S0_set : Finset (ℤ × ℤ) := {(0, 0)}

private def S1_set (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin 6)).biUnion fun i =>
    (Finset.Icc 1 (n / 2)).image fun (u : ℕ) => ray1 i (u : ℤ)

private def S2_set (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin 6)).biUnion fun i =>
    (Finset.Icc 1 (n / 3)).image fun (v : ℕ) => ray2 i (v : ℤ)

private def S3_set (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin 12)).biUnion fun i =>
    (wedgeInt n).image fun p => d6 i ((p.2 : ℤ), (p.1 : ℤ))

private lemma mem_S1_set (n : ℕ) (p : ℤ × ℤ) :
    p ∈ S1_set n ↔
      s2 p.1 p.2 ≤ (n : ℤ) ∧ (p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2) ∧ ¬(p.1 = 0 ∧ p.2 = 0) := by
  rcases p with ⟨x, y⟩
  simp only [S1_set, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, u, hu, hEq⟩
    rw [Finset.mem_Icc] at hu
    have hs := ray1_s1_s2 i (Int.natCast_nonneg u)
    have hs2 : s2 x y = 2 * (u : ℤ) := by
      have h1 : (ray1 i (u : ℤ)).1 = x := congrArg Prod.fst hEq
      have h2 : (ray1 i (u : ℤ)).2 = y := congrArg Prod.snd hEq
      rw [← h1, ← h2]
      exact hs.2
    fin_cases i <;> simp only [ray1, Prod.mk.injEq] at hEq <;> omega
  · rintro ⟨hs2, hline, hne⟩
    rw [s2_le_iff] at hs2
    rcases hline with hx0 | hy0 | hxy
    · by_cases hy : 0 < y
      · exact ⟨2, y.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray1]; omega⟩
      · exact ⟨3, (-y).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray1]; omega⟩
    · by_cases hx : 0 < x
      · exact ⟨0, x.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray1]; omega⟩
      · exact ⟨1, (-x).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray1]; omega⟩
    · by_cases hx : 0 < x
      · exact ⟨4, x.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray1]; omega⟩
      · exact ⟨5, (-x).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray1]; omega⟩

private lemma mem_S2_set (n : ℕ) (p : ℤ × ℤ) :
    p ∈ S2_set n ↔
      s2 p.1 p.2 ≤ (n : ℤ) ∧ (p.1 = 2 * p.2 ∨ p.2 = 2 * p.1 ∨ p.1 = -p.2) ∧ ¬(p.1 = 0 ∧ p.2 = 0) := by
  rcases p with ⟨x, y⟩
  simp only [S2_set, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, v, hv, hEq⟩
    rw [Finset.mem_Icc] at hv
    have hs := ray2_s1_s2 i (Int.natCast_nonneg v)
    have hs2 : s2 x y = 3 * (v : ℤ) := by
      have h1 : (ray2 i (v : ℤ)).1 = x := congrArg Prod.fst hEq
      have h2 : (ray2 i (v : ℤ)).2 = y := congrArg Prod.snd hEq
      rw [← h1, ← h2]
      exact hs.2
    fin_cases i <;> simp only [ray2, Prod.mk.injEq] at hEq <;> omega
  · rintro ⟨hs2, hline, hne⟩
    rw [s2_le_iff] at hs2
    rcases hline with h1 | h2 | h3
    · by_cases hy : 0 < y
      · exact ⟨0, y.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray2]; omega⟩
      · exact ⟨1, (-y).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray2]; omega⟩
    · by_cases hx : 0 < x
      · exact ⟨2, x.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray2]; omega⟩
      · exact ⟨3, (-x).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray2]; omega⟩
    · by_cases hx : 0 < x
      · exact ⟨4, x.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray2]; omega⟩
      · exact ⟨5, (-x).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ray2]; omega⟩

private lemma mem_S3_set (n : ℕ) (p : ℤ × ℤ) :
    p ∈ S3_set n ↔
      s2 p.1 p.2 ≤ (n : ℤ) ∧
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧ p.1 ≠ 2 * p.2 ∧ p.2 ≠ 2 * p.1 ∧ p.1 ≠ -p.2 := by
  rcases p with ⟨x, y⟩
  simp only [S3_set, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, mem_wedgeInt]
  constructor
  · rintro ⟨i, ⟨v, u⟩, ⟨hv1, huv, h2u⟩, hEq⟩
    have hs := wedge_s1_s2 (u := (u : ℤ)) (v := (v : ℤ)) (by omega) (by omega)
    have hs2 := d6_s2 i ((u : ℤ), (v : ℤ))
    rw [hEq] at hs2
    have hle : s2 x y ≤ (n : ℤ) := by rw [hs2, hs.2]; omega
    fin_cases i <;> simp only [d6, Prod.mk.injEq] at hEq <;> omega
  · rintro ⟨hs2, hx0, hy0, hxy, hx2y, hy2x, hxny⟩
    rw [s2_le_iff] at hs2
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · rcases lt_or_gt_of_ne hy0 with hyneg | hypos
      · rcases lt_or_gt_of_ne hxy with hlt | hgt
        · rcases lt_or_gt_of_ne hx2y with hx2 | hx2
          · exact ⟨1, ((-y).toNat, (-x).toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
          · exact ⟨8, ((y - x).toNat, (-x).toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
        · rcases lt_or_gt_of_ne hy2x with hy2 | hy2
          · exact ⟨3, ((-x).toNat, (-y).toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
          · exact ⟨10, ((x - y).toNat, (-y).toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
      · have hne : x + y ≠ 0 := by omega
        rcases lt_or_gt_of_ne hne with hsum | hsum
        · exact ⟨5, (y.toNat, (y - x).toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
        · exact ⟨6, ((-x).toNat, (y - x).toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
    · rcases lt_or_gt_of_ne hy0 with hyneg | hypos
      · have hne : x + y ≠ 0 := by omega
        rcases lt_or_gt_of_ne hne with hsum | hsum
        · exact ⟨7, (x.toNat, (x - y).toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
        · exact ⟨4, ((-y).toNat, (x - y).toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
      · rcases lt_or_gt_of_ne hxy with hlt | hgt
        · rcases lt_or_gt_of_ne hy2x with hy2 | hy2
          · exact ⟨11, ((y - x).toNat, y.toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
          · exact ⟨2, (x.toNat, y.toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
        · rcases lt_or_gt_of_ne hx2y with hx2 | hx2
          · exact ⟨9, ((x - y).toNat, x.toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩
          · exact ⟨0, (y.toNat, x.toNat), ⟨by omega, by omega, by omega⟩, by simp [d6]; omega⟩

private lemma a195806_eq_wedgeFormula (n : ℕ) : a195806 n = wedgeFormula n := by
  rw [a195806_eq_box_sum]
  let BoxF : Finset (ℤ × ℤ) :=
    Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
  let Active : Finset (ℤ × ℤ) := BoxF.filter (fun p => s2 p.1 p.2 ≤ (n : ℤ))
  have hActive_sum : ∑ p ∈ BoxF, term n p.1 p.2 = ∑ p ∈ Active, term n p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · have : ((n : ℤ) + 1 - s2 p.1 p.2).toNat = 0 := by omega
      simp [term, this]
  rw [hActive_sum]
  let S0 := S0_set
  let S1 := S1_set n
  let S2 := S2_set n
  let S3 := S3_set n
  have hmem_S0 : ∀ p : ℤ × ℤ, p ∈ S0 ↔ p.1 = 0 ∧ p.2 = 0 := by
    intro ⟨x, y⟩; simp [S0, S0_set]
  have hmem_S1 := mem_S1_set n
  have hmem_S2 := mem_S2_set n
  have hmem_S3 := mem_S3_set n
  have hActive_eq : Active = ((S0 ∪ S1) ∪ S2) ∪ S3 := by
    ext ⟨x, y⟩
    simp only [Active, BoxF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_union, hmem_S0, S1, S2, S3, hmem_S1, hmem_S2, hmem_S3]
    have habs := abs_le_s2 x y
    simp only [abs_eq_max_neg] at habs
    have h00 : s2 0 0 = 0 := by simp [s2]
    constructor
    · rintro ⟨_, hs2⟩
      by_cases h0 : x = 0 ∧ y = 0
      · exact Or.inl (Or.inl (Or.inl h0))
      · by_cases h1 : x = 0 ∨ y = 0 ∨ x = y
        · exact Or.inl (Or.inl (Or.inr ⟨hs2, h1, h0⟩))
        · by_cases h2 : x = 2 * y ∨ y = 2 * x ∨ x = -y
          · exact Or.inl (Or.inr ⟨hs2, h2, h0⟩)
          · exact Or.inr ⟨hs2, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rintro (((h0 | h1) | h2) | h3)
      · rcases h0 with ⟨rfl, rfl⟩; omega
      · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h1.1⟩
      · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h2.1⟩
      · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h3.1⟩
  have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun p h0 h1 => by
    rw [hmem_S0] at h0; rw [show S1 = S1_set n from rfl, hmem_S1] at h1; exact h1.2.2 h0
  have hd01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun p h01 h2 => by
    rw [Finset.mem_union, hmem_S0, show S1 = S1_set n from rfl, hmem_S1] at h01
    rw [show S2 = S2_set n from rfl, hmem_S2] at h2
    rcases h01 with h0 | h1
    · exact h2.2.2 h0
    · omega
  have hd012_3 : Disjoint ((S0 ∪ S1) ∪ S2) S3 := Finset.disjoint_left.mpr fun p h012 h3 => by
    rw [Finset.mem_union, Finset.mem_union, hmem_S0, show S1 = S1_set n from rfl, hmem_S1,
      show S2 = S2_set n from rfl, hmem_S2] at h012
    rw [show S3 = S3_set n from rfl, hmem_S3] at h3
    omega
  rw [hActive_eq, Finset.sum_union hd012_3, Finset.sum_union hd01_2, Finset.sum_union hd01]
  -- Evaluate each of the 4 sums
  have hsum0 : ∑ p ∈ S0, term n p.1 p.2 = (n + 1) ^ 4 := by
    simp only [S0, S0_set, Finset.sum_singleton, term]
    have h1 : s1 0 0 = 0 := by simp [s1]
    have h2 : s2 0 0 = 0 := by simp [s2]
    rw [h1, h2]
    have : ((n : ℤ) + 1 - 0).toNat = n + 1 := by omega
    rw [this]; ring
  have hsum1 : ∑ p ∈ S1, term n p.1 p.2 =
      6 * ∑ u ∈ Finset.Icc 1 (n / 2), (n + 1 - u) ^ 2 * (n + 1 - 2 * u) ^ 2 := by
    dsimp only [S1, S1_set]
    rw [Finset.sum_biUnion]
    · have hbranch : ∀ i : Fin 6,
          ∑ p ∈ (Finset.Icc 1 (n / 2)).image (fun (u : ℕ) => ray1 i (u : ℤ)), term n p.1 p.2 =
            ∑ u ∈ Finset.Icc 1 (n / 2), (n + 1 - u) ^ 2 * (n + 1 - 2 * u) ^ 2 := by
        intro i
        rw [Finset.sum_image (g := fun u : ℕ => ray1 i (u : ℤ))]
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hu' := Finset.mem_Icc.mp hu
          have hs := ray1_s1_s2 i (Int.natCast_nonneg u)
          simp only [term, hs.1, hs.2]
          have e1 : ((n : ℤ) + 1 - (u : ℤ)).toNat = n + 1 - u := by omega
          have e2 : ((n : ℤ) + 1 - 2 * (u : ℤ)).toNat = n + 1 - 2 * u := by omega
          rw [e1, e2]
        · intro u1 _ u2 _ hEq
          fin_cases i <;> simp only [ray1, Prod.mk.injEq] at hEq <;> omega
      simp_rw [hbranch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨u1, hu1, rfl⟩
      rcases h2 with ⟨u2, hu2, hEq⟩
      rw [Finset.mem_Icc] at hu1 hu2
      apply hij
      fin_cases i <;> fin_cases j <;> simp only [ray1, Prod.mk.injEq] at hEq <;>
        first | rfl | omega
  have hsum2 : ∑ p ∈ S2, term n p.1 p.2 =
      6 * ∑ v ∈ Finset.Icc 1 (n / 3), (n + 1 - 2 * v) ^ 2 * (n + 1 - 3 * v) ^ 2 := by
    dsimp only [S2, S2_set]
    rw [Finset.sum_biUnion]
    · have hbranch : ∀ i : Fin 6,
          ∑ p ∈ (Finset.Icc 1 (n / 3)).image (fun (v : ℕ) => ray2 i (v : ℤ)), term n p.1 p.2 =
            ∑ v ∈ Finset.Icc 1 (n / 3), (n + 1 - 2 * v) ^ 2 * (n + 1 - 3 * v) ^ 2 := by
        intro i
        rw [Finset.sum_image (g := fun v : ℕ => ray2 i (v : ℤ))]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hv' := Finset.mem_Icc.mp hv
          have hs := ray2_s1_s2 i (Int.natCast_nonneg v)
          simp only [term, hs.1, hs.2]
          have e1 : ((n : ℤ) + 1 - 2 * (v : ℤ)).toNat = n + 1 - 2 * v := by omega
          have e2 : ((n : ℤ) + 1 - 3 * (v : ℤ)).toNat = n + 1 - 3 * v := by omega
          rw [e1, e2]
        · intro v1 _ v2 _ hEq
          fin_cases i <;> simp only [ray2, Prod.mk.injEq] at hEq <;> omega
      simp_rw [hbranch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨v1, hv1, rfl⟩
      rcases h2 with ⟨v2, hv2, hEq⟩
      rw [Finset.mem_Icc] at hv1 hv2
      apply hij
      fin_cases i <;> fin_cases j <;> simp only [ray2, Prod.mk.injEq] at hEq <;>
        first | rfl | omega
  have hsum3 : ∑ p ∈ S3, term n p.1 p.2 =
      12 * ∑ v ∈ Finset.Icc 1 (n / 3),
        ∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
          (n + 1 - u) ^ 2 * (n + 1 + v - 2 * u) ^ 2 := by
    dsimp only [S3, S3_set]
    rw [Finset.sum_biUnion]
    · have hbranch : ∀ i : Fin 12,
          ∑ p ∈ (wedgeInt n).image (fun q => d6 i ((q.2 : ℤ), (q.1 : ℤ))), term n p.1 p.2 =
            ∑ v ∈ Finset.Icc 1 (n / 3),
              ∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
                (n + 1 - u) ^ 2 * (n + 1 + v - 2 * u) ^ 2 := by
        intro i
        rw [Finset.sum_image (g := fun q : ℕ × ℕ => d6 i ((q.2 : ℤ), (q.1 : ℤ)))]
        · have hcongr : ∑ q ∈ wedgeInt n, term n (d6 i ((q.2 : ℤ), (q.1 : ℤ))).1
              (d6 i ((q.2 : ℤ), (q.1 : ℤ))).2 =
            ∑ q ∈ wedgeInt n, (n + 1 - q.2) ^ 2 * (n + 1 + q.1 - 2 * q.2) ^ 2 := by
            refine Finset.sum_congr rfl fun ⟨v, u⟩ hvu => ?_
            rw [mem_wedgeInt] at hvu
            rw [d6_term]
            have hs := wedge_s1_s2 (u := (u : ℤ)) (v := (v : ℤ)) (by omega) (by omega)
            simp only [term, hs.1, hs.2]
            have e1 : ((n : ℤ) + 1 - (u : ℤ)).toNat = n + 1 - u := by omega
            have e2 : ((n : ℤ) + 1 - (2 * (u : ℤ) - (v : ℤ))).toNat = n + 1 + v - 2 * u := by omega
            rw [e1, e2]
          rw [hcongr]
          unfold wedgeInt
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_image (fun u1 _ u2 _ h => (Prod.mk.inj h).2)]
          · intro v1 _ v2 _ hne
            exact Finset.disjoint_left.mpr fun p h1 h2 => by
              simp only [Finset.mem_image] at h1 h2
              rcases h1 with ⟨_, _, rfl⟩
              rcases h2 with ⟨_, _, hEq⟩
              exact hne (Prod.mk.inj hEq).1.symm
        · intro ⟨v1, u1⟩ _ ⟨v2, u2⟩ _ hEq
          fin_cases i <;> simp only [d6, Prod.mk.injEq] at hEq <;> (ext <;> omega)
      simp_rw [hbranch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨⟨v1, u1⟩, hvu1, rfl⟩
      rcases h2 with ⟨⟨v2, u2⟩, hvu2, hEq⟩
      rw [mem_wedgeInt] at hvu1 hvu2
      apply hij
      fin_cases i <;> fin_cases j <;> simp only [d6, Prod.mk.injEq] at hEq <;>
        first | rfl | omega
  rw [hsum0, hsum1, hsum2, hsum3]
  rfl

/-! ### Stage 3: Faulhaber degree-5 summation and the six quasi-polynomial branches -/

private def sumPoly5Closed (c0 c1 c2 c3 c4 c5 m : ℤ) : ℤ :=
  60 * c0 * m
  + 30 * c1 * m * (m + 1)
  + 10 * c2 * m * (m + 1) * (2 * m + 1)
  + 15 * c3 * m ^ 2 * (m + 1) ^ 2
  + 2 * c4 * m * (m + 1) * (2 * m + 1) * (3 * m ^ 2 + 3 * m - 1)
  + 5 * c5 * m ^ 2 * (m + 1) ^ 2 * (2 * m ^ 2 + 2 * m - 1)

private lemma sum_poly5 (c0 c1 c2 c3 c4 c5 : ℤ) (m : ℕ) :
    60 * ∑ w ∈ Finset.Icc 1 m,
      (c0 + c1 * (w : ℤ) + c2 * (w : ℤ) ^ 2 + c3 * (w : ℤ) ^ 3 +
        c4 * (w : ℤ) ^ 4 + c5 * (w : ℤ) ^ 5) =
    sumPoly5Closed c0 c1 c2 c3 c4 c5 (m : ℤ) := by
  induction m with
  | zero => simp [sumPoly5Closed]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    unfold sumPoly5Closed
    push_cast
    ring

private def F_poly (a b m : ℤ) : ℤ :=
  sumPoly5Closed (a ^ 2 * b ^ 2) (-(4 * a ^ 2 * b + 2 * a * b ^ 2))
    (4 * a ^ 2 + 8 * a * b + b ^ 2) (-(8 * a + 4 * b)) 4 0 m

private lemma sum_F_poly (a b : ℤ) (m : ℕ) :
    60 * ∑ u ∈ Finset.Icc 1 m, (a - (u : ℤ)) ^ 2 * (b - 2 * (u : ℤ)) ^ 2 =
    F_poly a b (m : ℤ) := by
  have hcongr : ∀ u : ℕ, (a - (u : ℤ)) ^ 2 * (b - 2 * (u : ℤ)) ^ 2 =
      a ^ 2 * b ^ 2 + (-(4 * a ^ 2 * b + 2 * a * b ^ 2)) * (u : ℤ) +
      (4 * a ^ 2 + 8 * a * b + b ^ 2) * (u : ℤ) ^ 2 + (-(8 * a + 4 * b)) * (u : ℤ) ^ 3 +
      4 * (u : ℤ) ^ 4 + 0 * (u : ℤ) ^ 5 := fun u => by ring
  simp_rw [hcongr]
  exact sum_poly5 _ _ _ _ _ _ m

private def G_poly (a m : ℤ) : ℤ :=
  sumPoly5Closed (a ^ 4) (-10 * a ^ 3) (37 * a ^ 2) (-60 * a) 36 0 m

private lemma sum_G_poly (a : ℤ) (m : ℕ) :
    60 * ∑ v ∈ Finset.Icc 1 m, (a - 2 * (v : ℤ)) ^ 2 * (a - 3 * (v : ℤ)) ^ 2 =
    G_poly a (m : ℤ) := by
  have hcongr : ∀ v : ℕ, (a - 2 * (v : ℤ)) ^ 2 * (a - 3 * (v : ℤ)) ^ 2 =
      a ^ 4 + (-10 * a ^ 3) * (v : ℤ) + (37 * a ^ 2) * (v : ℤ) ^ 2 +
      (-60 * a) * (v : ℤ) ^ 3 + 36 * (v : ℤ) ^ 4 + 0 * (v : ℤ) ^ 5 := fun v => by ring
  simp_rw [hcongr]
  exact sum_poly5 _ _ _ _ _ _ m

private def H_c0 (a U0 d : ℤ) : ℤ :=
  -16 * d + 420 * d ^ 3 - 1080 * d ^ 4 + 736 * d ^ 5 - 8 * U0 + 10 * U0 * d ^ 2 +
  60 * U0 ^ 2 * d + 30 * U0 ^ 2 * d ^ 2 + 80 * U0 ^ 3 + 120 * U0 ^ 3 * d +
  20 * U0 ^ 3 * d ^ 2 + 120 * U0 ^ 4 + 60 * U0 ^ 4 * d + 48 * U0 ^ 5 +
  520 * a * d ^ 2 - 1800 * a * d ^ 3 + 1520 * a * d ^ 4 - 100 * a * U0 * d -
  60 * a * U0 * d ^ 2 - 180 * a * U0 ^ 2 - 300 * a * U0 ^ 2 * d -
  60 * a * U0 ^ 2 * d ^ 2 - 360 * a * U0 ^ 3 - 200 * a * U0 ^ 3 * d -
  180 * a * U0 ^ 4 + 260 * a ^ 2 * d - 1080 * a ^ 2 * d ^ 2 + 1240 * a ^ 2 * d ^ 3 +
  130 * a ^ 2 * U0 + 240 * a ^ 2 * U0 * d + 60 * a ^ 2 * U0 * d ^ 2 +
  390 * a ^ 2 * U0 ^ 2 + 240 * a ^ 2 * U0 ^ 2 * d + 260 * a ^ 2 * U0 ^ 3 -
  360 * a ^ 3 * d + 480 * a ^ 3 * d ^ 2 - 180 * a ^ 3 * U0 - 120 * a ^ 3 * U0 * d -
  180 * a ^ 3 * U0 ^ 2 + 120 * a ^ 4 * d + 60 * a ^ 4 * U0

private def H_c1 (a U0 d : ℤ) : ℤ :=
  24 - 2510 * d ^ 2 + 8640 * d ^ 3 - 7360 * d ^ 4 + 80 * U0 * d + 60 * U0 * d ^ 2 +
  120 * U0 ^ 2 + 240 * U0 ^ 2 * d + 60 * U0 ^ 2 * d ^ 2 + 240 * U0 ^ 3 +
  160 * U0 ^ 3 * d + 120 * U0 ^ 4 - 2180 * a * d + 10740 * a * d ^ 2 -
  12160 * a * d ^ 3 - 160 * a * U0 - 360 * a * U0 * d - 120 * a * U0 * d ^ 2 -
  480 * a * U0 ^ 2 - 360 * a * U0 ^ 2 * d - 320 * a * U0 ^ 3 - 390 * a ^ 2 +
  4560 * a ^ 2 * d - 7380 * a ^ 2 * d ^ 2 + 300 * a ^ 2 * U0 + 240 * a ^ 2 * U0 * d +
  300 * a ^ 2 * U0 ^ 2 + 540 * a ^ 3 - 2040 * a ^ 3 * d - 120 * a ^ 3 * U0 -
  180 * a ^ 4

private def H_c2 (a U0 d : ℤ) : ℤ :=
  5060 * d - 25890 * d ^ 2 + 29440 * d ^ 3 + 40 * U0 + 120 * U0 * d +
  60 * U0 * d ^ 2 + 120 * U0 ^ 2 + 120 * U0 ^ 2 * d + 80 * U0 ^ 3 + 2100 * a -
  21660 * a * d + 36420 * a * d ^ 2 - 120 * a * U0 - 120 * a * U0 * d -
  120 * a * U0 ^ 2 - 4410 * a ^ 2 + 14880 * a ^ 2 * d + 60 * a ^ 2 * U0 +
  1980 * a ^ 3

private def H_c3 (a d : ℤ) : ℤ :=
  -3360 + 34560 * d - 58860 * d ^ 2 + 14400 * a - 48600 * a * d - 9900 * a ^ 2

private def H_c4 (a d : ℤ) : ℤ :=
  -17280 + 58860 * d + 24300 * a

private lemma F_poly_diff_eq_H (a U0 d w : ℤ) :
    F_poly a (a + (2 * w - d)) (U0 + w) - F_poly a (a + (2 * w - d)) (2 * (2 * w - d)) =
      H_c0 a U0 d + H_c1 a U0 d * w + H_c2 a U0 d * w ^ 2 +
      H_c3 a d * w ^ 3 + H_c4 a d * w ^ 4 + (-23544) * w ^ 5 := by
  unfold F_poly sumPoly5Closed H_c0 H_c1 H_c2 H_c3 H_c4
  ring

private lemma sum_H_poly (a U0 d : ℤ) (m : ℕ) :
    60 * ∑ w ∈ Finset.Icc 1 m,
      (F_poly a (a + (2 * (w : ℤ) - d)) (U0 + (w : ℤ)) -
        F_poly a (a + (2 * (w : ℤ) - d)) (2 * (2 * (w : ℤ) - d))) =
    sumPoly5Closed (H_c0 a U0 d) (H_c1 a U0 d) (H_c2 a U0 d)
      (H_c3 a d) (H_c4 a d) (-23544) (m : ℤ) := by
  simp_rw [F_poly_diff_eq_H]
  exact sum_poly5 _ _ _ _ _ _ m

private lemma sum_Icc_split {f : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b) :
    ∑ u ∈ Finset.Icc (a + 1) b, f u =
      (∑ u ∈ Finset.Icc 1 b, f u) - ∑ u ∈ Finset.Icc 1 a, f u := by
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]
  ring

private lemma sum_Icc_even_odd (f : ℕ → ℤ) (M : ℕ) :
    ∑ v ∈ Finset.Icc 1 M, f v =
      (∑ w ∈ Finset.Icc 1 (M / 2), f (2 * w)) +
      ∑ w ∈ Finset.Icc 1 ((M + 1) / 2), f (2 * w - 1) := by
  let E : Finset ℕ := (Finset.Icc 1 (M / 2)).image (fun w => 2 * w)
  let O : Finset ℕ := (Finset.Icc 1 ((M + 1) / 2)).image (fun w => 2 * w - 1)
  have hunion : Finset.Icc 1 M = E ∪ O := by
    ext v
    simp only [E, O, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hv1, hvM⟩
      by_cases he : v % 2 = 0
      · exact Or.inl ⟨v / 2, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inr ⟨(v + 1) / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> omega
  have hdisj : Disjoint E O := Finset.disjoint_left.mpr fun v h1 h2 => by
    simp only [E, O, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h1 with ⟨w1, hw1, rfl⟩
    rcases h2 with ⟨w2, hw2, hEq⟩
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun w1 _ w2 _ h => by omega),
    Finset.sum_image (fun w1 hw1 w2 hw2 h => by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hw1 hw2; omega)]

private lemma wedgeFormula_int_eval (n : ℕ) :
    300 * (wedgeFormula n : ℤ) =
      300 * ((n : ℤ) + 1) ^ 4
      + 30 * F_poly ((n : ℤ) + 1) ((n : ℤ) + 1) ((n / 2 : ℕ) : ℤ)
      + 30 * G_poly ((n : ℤ) + 1) ((n / 3 : ℕ) : ℤ)
      + sumPoly5Closed (H_c0 ((n : ℤ) + 1) ((n / 2 : ℕ) : ℤ) 0)
          (H_c1 ((n : ℤ) + 1) ((n / 2 : ℕ) : ℤ) 0)
          (H_c2 ((n : ℤ) + 1) ((n / 2 : ℕ) : ℤ) 0)
          (H_c3 ((n : ℤ) + 1) 0) (H_c4 ((n : ℤ) + 1) 0) (-23544) (((n / 3) / 2 : ℕ) : ℤ)
      + sumPoly5Closed (H_c0 ((n : ℤ) + 1) (((n - 1) / 2 : ℕ) : ℤ) 1)
          (H_c1 ((n : ℤ) + 1) (((n - 1) / 2 : ℕ) : ℤ) 1)
          (H_c2 ((n : ℤ) + 1) (((n - 1) / 2 : ℕ) : ℤ) 1)
          (H_c3 ((n : ℤ) + 1) 1) (H_c4 ((n : ℤ) + 1) 1) (-23544) ((((n / 3) + 1) / 2 : ℕ) : ℤ) := by
  cases n with
  | zero =>
    unfold wedgeFormula F_poly G_poly sumPoly5Closed H_c0 H_c1 H_c2 H_c3 H_c4
    norm_num
  | succ m =>
    set n : ℕ := m + 1
    have hn1 : 1 ≤ n := by omega
    have hW_cast : (wedgeFormula n : ℤ) =
        ((n : ℤ) + 1) ^ 4
        + 6 * ∑ u ∈ Finset.Icc 1 (n / 2),
            ((n + 1 - u : ℕ) : ℤ) ^ 2 * ((n + 1 - 2 * u : ℕ) : ℤ) ^ 2
        + 6 * ∑ v ∈ Finset.Icc 1 (n / 3),
            ((n + 1 - 2 * v : ℕ) : ℤ) ^ 2 * ((n + 1 - 3 * v : ℕ) : ℤ) ^ 2
        + 12 * ∑ v ∈ Finset.Icc 1 (n / 3),
            ∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
              ((n + 1 - u : ℕ) : ℤ) ^ 2 * ((n + 1 + v - 2 * u : ℕ) : ℤ) ^ 2 := by
      unfold wedgeFormula; push_cast; rfl
    rw [hW_cast]
    -- Rewrite Nat subtractions inside the sums to Int subtractions
    have hS1 : (∑ u ∈ Finset.Icc 1 (n / 2),
        ((n + 1 - u : ℕ) : ℤ) ^ 2 * ((n + 1 - 2 * u : ℕ) : ℤ) ^ 2) =
      ∑ u ∈ Finset.Icc 1 (n / 2),
        (((n : ℤ) + 1) - (u : ℤ)) ^ 2 * (((n : ℤ) + 1) - 2 * (u : ℤ)) ^ 2 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := Finset.mem_Icc.mp hu
      have e1 : ((n + 1 - u : ℕ) : ℤ) = (n : ℤ) + 1 - (u : ℤ) := by omega
      have e2 : ((n + 1 - 2 * u : ℕ) : ℤ) = (n : ℤ) + 1 - 2 * (u : ℤ) := by omega
      rw [e1, e2]
    have hS2 : (∑ v ∈ Finset.Icc 1 (n / 3),
        ((n + 1 - 2 * v : ℕ) : ℤ) ^ 2 * ((n + 1 - 3 * v : ℕ) : ℤ) ^ 2) =
      ∑ v ∈ Finset.Icc 1 (n / 3),
        (((n : ℤ) + 1) - 2 * (v : ℤ)) ^ 2 * (((n : ℤ) + 1) - 3 * (v : ℤ)) ^ 2 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := Finset.mem_Icc.mp hv
      have e1 : ((n + 1 - 2 * v : ℕ) : ℤ) = (n : ℤ) + 1 - 2 * (v : ℤ) := by omega
      have e2 : ((n + 1 - 3 * v : ℕ) : ℤ) = (n : ℤ) + 1 - 3 * (v : ℤ) := by omega
      rw [e1, e2]
    have hS3_inner : ∀ v ∈ Finset.Icc 1 (n / 3),
        60 * (∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
          ((n + 1 - u : ℕ) : ℤ) ^ 2 * ((n + 1 + v - 2 * u : ℕ) : ℤ) ^ 2) =
        F_poly ((n : ℤ) + 1) ((n : ℤ) + 1 + (v : ℤ)) (((n + v) / 2 : ℕ) : ℤ) -
        F_poly ((n : ℤ) + 1) ((n : ℤ) + 1 + (v : ℤ)) ((2 * v : ℕ) : ℤ) := by
      intro v hv
      have hv' := Finset.mem_Icc.mp hv
      have hcongr : (∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
          ((n + 1 - u : ℕ) : ℤ) ^ 2 * ((n + 1 + v - 2 * u : ℕ) : ℤ) ^ 2) =
        ∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
          (((n : ℤ) + 1) - (u : ℤ)) ^ 2 * ((((n : ℤ) + 1) + (v : ℤ)) - 2 * (u : ℤ)) ^ 2 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := Finset.mem_Icc.mp hu
        have e1 : ((n + 1 - u : ℕ) : ℤ) = (n : ℤ) + 1 - (u : ℤ) := by omega
        have e2 : ((n + 1 + v - 2 * u : ℕ) : ℤ) = (n : ℤ) + 1 + (v : ℤ) - 2 * (u : ℤ) := by omega
        rw [e1, e2]
      rw [hcongr, sum_Icc_split (by omega : 2 * v ≤ (n + v) / 2), mul_sub,
        sum_F_poly, sum_F_poly]
    have hS3 : 300 * (12 * ∑ v ∈ Finset.Icc 1 (n / 3),
        ∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
          ((n + 1 - u : ℕ) : ℤ) ^ 2 * ((n + 1 + v - 2 * u : ℕ) : ℤ) ^ 2) =
      sumPoly5Closed (H_c0 ((n : ℤ) + 1) ((n / 2 : ℕ) : ℤ) 0)
          (H_c1 ((n : ℤ) + 1) ((n / 2 : ℕ) : ℤ) 0)
          (H_c2 ((n : ℤ) + 1) ((n / 2 : ℕ) : ℤ) 0)
          (H_c3 ((n : ℤ) + 1) 0) (H_c4 ((n : ℤ) + 1) 0) (-23544) (((n / 3) / 2 : ℕ) : ℤ)
      + sumPoly5Closed (H_c0 ((n : ℤ) + 1) (((n - 1) / 2 : ℕ) : ℤ) 1)
          (H_c1 ((n : ℤ) + 1) (((n - 1) / 2 : ℕ) : ℤ) 1)
          (H_c2 ((n : ℤ) + 1) (((n - 1) / 2 : ℕ) : ℤ) 1)
          (H_c3 ((n : ℤ) + 1) 1) (H_c4 ((n : ℤ) + 1) 1) (-23544) ((((n / 3) + 1) / 2 : ℕ) : ℤ) := by
      have hfactor : 300 * (12 * ∑ v ∈ Finset.Icc 1 (n / 3),
          ∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
            ((n + 1 - u : ℕ) : ℤ) ^ 2 * ((n + 1 + v - 2 * u : ℕ) : ℤ) ^ 2) =
        60 * ∑ v ∈ Finset.Icc 1 (n / 3),
          (60 * ∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
            ((n + 1 - u : ℕ) : ℤ) ^ 2 * ((n + 1 + v - 2 * u : ℕ) : ℤ) ^ 2) := by
        rw [← Finset.mul_sum]; ring
      rw [hfactor]
      have hinner_eq : (∑ v ∈ Finset.Icc 1 (n / 3),
          (60 * ∑ u ∈ Finset.Icc (2 * v + 1) ((n + v) / 2),
            ((n + 1 - u : ℕ) : ℤ) ^ 2 * ((n + 1 + v - 2 * u : ℕ) : ℤ) ^ 2)) =
        ∑ v ∈ Finset.Icc 1 (n / 3),
          (F_poly ((n : ℤ) + 1) ((n : ℤ) + 1 + (v : ℤ)) (((n + v) / 2 : ℕ) : ℤ) -
           F_poly ((n : ℤ) + 1) ((n : ℤ) + 1 + (v : ℤ)) ((2 * v : ℕ) : ℤ)) :=
        Finset.sum_congr rfl hS3_inner
      rw [hinner_eq, sum_Icc_even_odd, mul_add]
      have hEven : (∑ w ∈ Finset.Icc 1 ((n / 3) / 2),
          (F_poly ((n : ℤ) + 1) ((n : ℤ) + 1 + ((2 * w : ℕ) : ℤ)) (((n + 2 * w) / 2 : ℕ) : ℤ) -
           F_poly ((n : ℤ) + 1) ((n : ℤ) + 1 + ((2 * w : ℕ) : ℤ)) ((2 * (2 * w) : ℕ) : ℤ))) =
        ∑ w ∈ Finset.Icc 1 ((n / 3) / 2),
          (F_poly ((n : ℤ) + 1) (((n : ℤ) + 1) + (2 * (w : ℤ) - 0)) (((n / 2 : ℕ) : ℤ) + (w : ℤ)) -
           F_poly ((n : ℤ) + 1) (((n : ℤ) + 1) + (2 * (w : ℤ) - 0)) (2 * (2 * (w : ℤ) - 0))) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        have hdiv : (((n + 2 * w) / 2 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) + (w : ℤ) := by omega
        have h2w : ((2 * w : ℕ) : ℤ) = 2 * (w : ℤ) - 0 := by omega
        have h4w : ((2 * (2 * w) : ℕ) : ℤ) = 2 * (2 * (w : ℤ) - 0) := by omega
        rw [hdiv, h2w, h4w]
      have hOdd : (∑ w ∈ Finset.Icc 1 (((n / 3) + 1) / 2),
          (F_poly ((n : ℤ) + 1) ((n : ℤ) + 1 + ((2 * w - 1 : ℕ) : ℤ)) (((n + (2 * w - 1)) / 2 : ℕ) : ℤ) -
           F_poly ((n : ℤ) + 1) ((n : ℤ) + 1 + ((2 * w - 1 : ℕ) : ℤ)) ((2 * (2 * w - 1) : ℕ) : ℤ))) =
        ∑ w ∈ Finset.Icc 1 (((n / 3) + 1) / 2),
          (F_poly ((n : ℤ) + 1) (((n : ℤ) + 1) + (2 * (w : ℤ) - 1)) ((((n - 1) / 2 : ℕ) : ℤ) + (w : ℤ)) -
           F_poly ((n : ℤ) + 1) (((n : ℤ) + 1) + (2 * (w : ℤ) - 1)) (2 * (2 * (w : ℤ) - 1))) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hw' := Finset.mem_Icc.mp hw
        have hdiv : (((n + (2 * w - 1)) / 2 : ℕ) : ℤ) = (((n - 1) / 2 : ℕ) : ℤ) + (w : ℤ) := by omega
        have h2w : ((2 * w - 1 : ℕ) : ℤ) = 2 * (w : ℤ) - 1 := by omega
        have h4w : ((2 * (2 * w - 1) : ℕ) : ℤ) = 2 * (2 * (w : ℤ) - 1) := by omega
        rw [hdiv, h2w, h4w]
      rw [hEven, hOdd, sum_H_poly, sum_H_poly]
    have hF1 := sum_F_poly ((n : ℤ) + 1) ((n : ℤ) + 1) (n / 2)
    have hG1 := sum_G_poly ((n : ℤ) + 1) (n / 3)
    rw [hS1, hS2]
    linarith [hF1, hG1, hS3]

private lemma closed_form_all (q : ℕ) :
    a195806 (6 * q) =
      1 + 25 * q + 158 * q ^ 2 + 650 * q ^ 3 + 2275 * q ^ 4 + 4680 * q ^ 5 + 4680 * q ^ 6 ∧
    a195806 (6 * q + 1) =
      16 + 198 * q + 1133 * q ^ 2 + 3900 * q ^ 3 + 8125 * q ^ 4 + 9360 * q ^ 5 + 4680 * q ^ 6 ∧
    a195806 (6 * q + 2) =
      105 + 1087 * q + 4922 * q ^ 2 + 12350 * q ^ 3 + 17875 * q ^ 4 + 14040 * q ^ 5 + 4680 * q ^ 6 ∧
    a195806 (6 * q + 3) =
      496 + 4148 * q + 14783 * q ^ 2 + 28600 * q ^ 3 + 31525 * q ^ 4 + 18720 * q ^ 5 + 4680 * q ^ 6 ∧
    a195806 (6 * q + 4) =
      1759 + 12121 * q + 35258 * q ^ 2 + 55250 * q ^ 3 + 49075 * q ^ 4 + 23400 * q ^ 5 + 4680 * q ^ 6 ∧
    a195806 (6 * q + 5) =
      (1 + q) ^ 2 * (5052 + 19370 * q + 28405 * q ^ 2 + 18720 * q ^ 3 + 4680 * q ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- r = 0
    cases q with
    | zero =>
      rw [a195806_eq_wedgeFormula]
      unfold wedgeFormula; norm_num
    | succ q' =>
      set q := q' + 1
      have h := wedgeFormula_int_eval (6 * q)
      rw [← a195806_eq_wedgeFormula] at h
      have d1 : (6 * q) / 2 = 3 * q := by omega
      have d2 : (6 * q) / 3 = 2 * q := by omega
      have d3 : (2 * q) / 2 = q := by omega
      have d4 : (6 * q - 1) / 2 = 3 * q - 1 := by omega
      have d5 : (2 * q + 1) / 2 = q := by omega
      rw [d1, d2, d3, d4, d5] at h
      have hsub : ((3 * q - 1 : ℕ) : ℤ) = 3 * (q : ℤ) - 1 := by omega
      rw [hsub] at h
      have hpoly : 300 * (a195806 (6 * q) : ℤ) =
          300 * ((1 + 25 * q + 158 * q ^ 2 + 650 * q ^ 3 + 2275 * q ^ 4 +
            4680 * q ^ 5 + 4680 * q ^ 6 : ℕ) : ℤ) := by
        rw [h]
        unfold F_poly G_poly sumPoly5Closed H_c0 H_c1 H_c2 H_c3 H_c4
        push_cast
        ring
      omega
  · -- r = 1
    have h := wedgeFormula_int_eval (6 * q + 1)
    rw [← a195806_eq_wedgeFormula] at h
    have d1 : (6 * q + 1) / 2 = 3 * q := by omega
    have d2 : (6 * q + 1) / 3 = 2 * q := by omega
    have d3 : (2 * q) / 2 = q := by omega
    have d4 : (6 * q + 1 - 1) / 2 = 3 * q := by omega
    have d5 : (2 * q + 1) / 2 = q := by omega
    rw [d1, d2, d3, d4, d5] at h
    have hpoly : 300 * (a195806 (6 * q + 1) : ℤ) =
        300 * ((16 + 198 * q + 1133 * q ^ 2 + 3900 * q ^ 3 + 8125 * q ^ 4 +
          9360 * q ^ 5 + 4680 * q ^ 6 : ℕ) : ℤ) := by
      rw [h]
      unfold F_poly G_poly sumPoly5Closed H_c0 H_c1 H_c2 H_c3 H_c4
      push_cast
      ring
    omega
  · -- r = 2
    have h := wedgeFormula_int_eval (6 * q + 2)
    rw [← a195806_eq_wedgeFormula] at h
    have d1 : (6 * q + 2) / 2 = 3 * q + 1 := by omega
    have d2 : (6 * q + 2) / 3 = 2 * q := by omega
    have d3 : (2 * q) / 2 = q := by omega
    have d4 : (6 * q + 2 - 1) / 2 = 3 * q := by omega
    have d5 : (2 * q + 1) / 2 = q := by omega
    rw [d1, d2, d3, d4, d5] at h
    have hpoly : 300 * (a195806 (6 * q + 2) : ℤ) =
        300 * ((105 + 1087 * q + 4922 * q ^ 2 + 12350 * q ^ 3 + 17875 * q ^ 4 +
          14040 * q ^ 5 + 4680 * q ^ 6 : ℕ) : ℤ) := by
      rw [h]
      unfold F_poly G_poly sumPoly5Closed H_c0 H_c1 H_c2 H_c3 H_c4
      push_cast
      ring
    omega
  · -- r = 3
    have h := wedgeFormula_int_eval (6 * q + 3)
    rw [← a195806_eq_wedgeFormula] at h
    have d1 : (6 * q + 3) / 2 = 3 * q + 1 := by omega
    have d2 : (6 * q + 3) / 3 = 2 * q + 1 := by omega
    have d3 : (2 * q + 1) / 2 = q := by omega
    have d4 : (6 * q + 3 - 1) / 2 = 3 * q + 1 := by omega
    have d5 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [d1, d2, d3, d4, d5] at h
    have hpoly : 300 * (a195806 (6 * q + 3) : ℤ) =
        300 * ((496 + 4148 * q + 14783 * q ^ 2 + 28600 * q ^ 3 + 31525 * q ^ 4 +
          18720 * q ^ 5 + 4680 * q ^ 6 : ℕ) : ℤ) := by
      rw [h]
      unfold F_poly G_poly sumPoly5Closed H_c0 H_c1 H_c2 H_c3 H_c4
      push_cast
      ring
    omega
  · -- r = 4
    have h := wedgeFormula_int_eval (6 * q + 4)
    rw [← a195806_eq_wedgeFormula] at h
    have d1 : (6 * q + 4) / 2 = 3 * q + 2 := by omega
    have d2 : (6 * q + 4) / 3 = 2 * q + 1 := by omega
    have d3 : (2 * q + 1) / 2 = q := by omega
    have d4 : (6 * q + 4 - 1) / 2 = 3 * q + 1 := by omega
    have d5 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [d1, d2, d3, d4, d5] at h
    have hpoly : 300 * (a195806 (6 * q + 4) : ℤ) =
        300 * ((1759 + 12121 * q + 35258 * q ^ 2 + 55250 * q ^ 3 + 49075 * q ^ 4 +
          23400 * q ^ 5 + 4680 * q ^ 6 : ℕ) : ℤ) := by
      rw [h]
      unfold F_poly G_poly sumPoly5Closed H_c0 H_c1 H_c2 H_c3 H_c4
      push_cast
      ring
    omega
  · -- r = 5
    have h := wedgeFormula_int_eval (6 * q + 5)
    rw [← a195806_eq_wedgeFormula] at h
    have d1 : (6 * q + 5) / 2 = 3 * q + 2 := by omega
    have d2 : (6 * q + 5) / 3 = 2 * q + 1 := by omega
    have d3 : (2 * q + 1) / 2 = q := by omega
    have d4 : (6 * q + 5 - 1) / 2 = 3 * q + 2 := by omega
    have d5 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [d1, d2, d3, d4, d5] at h
    have hpoly : 300 * (a195806 (6 * q + 5) : ℤ) =
        300 * (((1 + q) ^ 2 * (5052 + 19370 * q + 28405 * q ^ 2 +
          18720 * q ^ 3 + 4680 * q ^ 4) : ℕ) : ℤ) := by
      rw [h]
      unfold F_poly G_poly sumPoly5Closed H_c0 H_c1 H_c2 H_c3 H_c4
      push_cast
      ring
    omega

/-! ### Stage 4: Order-14 linear recurrence -/

private lemma a195806_mod_eval (n : ℕ) :
    let q := n / 6
    (n % 6 = 0 → (a195806 n : ℤ) = 1 + 25 * q + 158 * q ^ 2 + 650 * q ^ 3 +
      2275 * q ^ 4 + 4680 * q ^ 5 + 4680 * q ^ 6) ∧
    (n % 6 = 1 → (a195806 n : ℤ) = 16 + 198 * q + 1133 * q ^ 2 + 3900 * q ^ 3 +
      8125 * q ^ 4 + 9360 * q ^ 5 + 4680 * q ^ 6) ∧
    (n % 6 = 2 → (a195806 n : ℤ) = 105 + 1087 * q + 4922 * q ^ 2 + 12350 * q ^ 3 +
      17875 * q ^ 4 + 14040 * q ^ 5 + 4680 * q ^ 6) ∧
    (n % 6 = 3 → (a195806 n : ℤ) = 496 + 4148 * q + 14783 * q ^ 2 + 28600 * q ^ 3 +
      31525 * q ^ 4 + 18720 * q ^ 5 + 4680 * q ^ 6) ∧
    (n % 6 = 4 → (a195806 n : ℤ) = 1759 + 12121 * q + 35258 * q ^ 2 + 55250 * q ^ 3 +
      49075 * q ^ 4 + 23400 * q ^ 5 + 4680 * q ^ 6) ∧
    (n % 6 = 5 → (a195806 n : ℤ) = (1 + q) ^ 2 * (5052 + 19370 * q + 28405 * q ^ 2 +
      18720 * q ^ 3 + 4680 * q ^ 4)) := by
  intro q
  have h := closed_form_all q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hr
  · have : n = 6 * q := by omega
    rw [this, h.1]; push_cast; ring
  · have : n = 6 * q + 1 := by omega
    rw [this, h.2.1]; push_cast; ring
  · have : n = 6 * q + 2 := by omega
    rw [this, h.2.2.1]; push_cast; ring
  · have : n = 6 * q + 3 := by omega
    rw [this, h.2.2.2.1]; push_cast; ring
  · have : n = 6 * q + 4 := by omega
    rw [this, h.2.2.2.2.1]; push_cast; ring
  · have : n = 6 * q + 5 := by omega
    rw [this, h.2.2.2.2.2]; push_cast; ring

private lemma recurrence_all (n : ℕ) :
    (a195806 n : ℤ) - 3 * (a195806 (n + 1) : ℤ) + 2 * (a195806 (n + 2) : ℤ)
    - (a195806 (n + 3) : ℤ) + 6 * (a195806 (n + 4) : ℤ) - 5 * (a195806 (n + 5) : ℤ)
    - 3 * (a195806 (n + 6) : ℤ) + 3 * (a195806 (n + 8) : ℤ) + 5 * (a195806 (n + 9) : ℤ)
    - 6 * (a195806 (n + 10) : ℤ) + (a195806 (n + 11) : ℤ) - 2 * (a195806 (n + 12) : ℤ)
    + 3 * (a195806 (n + 13) : ℤ) - (a195806 (n + 14) : ℤ) = 0 := by
  set q := n / 6
  set r := n % 6
  have hr : r < 6 := Nat.mod_lt n (by omega)
  have hn : n = 6 * q + r := by omega
  have hq0 := closed_form_all q
  have hq1 := closed_form_all (q + 1)
  have hq2 := closed_form_all (q + 2)
  have hq3 := closed_form_all (q + 3)
  rw [hn]
  interval_cases r
  · -- r = 0
    have e0 : 6 * q + 0 = 6 * q := by omega
    have e1 : 6 * q + 0 + 1 = 6 * q + 1 := by omega
    have e2 : 6 * q + 0 + 2 = 6 * q + 2 := by omega
    have e3 : 6 * q + 0 + 3 = 6 * q + 3 := by omega
    have e4 : 6 * q + 0 + 4 = 6 * q + 4 := by omega
    have e5 : 6 * q + 0 + 5 = 6 * q + 5 := by omega
    have e6 : 6 * q + 0 + 6 = 6 * (q + 1) := by omega
    have e8 : 6 * q + 0 + 8 = 6 * (q + 1) + 2 := by omega
    have e9 : 6 * q + 0 + 9 = 6 * (q + 1) + 3 := by omega
    have e10 : 6 * q + 0 + 10 = 6 * (q + 1) + 4 := by omega
    have e11 : 6 * q + 0 + 11 = 6 * (q + 1) + 5 := by omega
    have e12 : 6 * q + 0 + 12 = 6 * (q + 2) := by omega
    have e13 : 6 * q + 0 + 13 = 6 * (q + 2) + 1 := by omega
    have e14 : 6 * q + 0 + 14 = 6 * (q + 2) + 2 := by omega
    rw [e0, e1, e2, e3, e4, e5, e6, e8, e9, e10, e11, e12, e13, e14,
      hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
      hq1.1, hq1.2.2.1, hq1.2.2.2.1, hq1.2.2.2.2.1, hq1.2.2.2.2.2,
      hq2.1, hq2.2.1, hq2.2.2.1]
    push_cast; ring
  · -- r = 1
    have e0 : 6 * q + 1 = 6 * q + 1 := rfl
    have e1 : 6 * q + 1 + 1 = 6 * q + 2 := by omega
    have e2 : 6 * q + 1 + 2 = 6 * q + 3 := by omega
    have e3 : 6 * q + 1 + 3 = 6 * q + 4 := by omega
    have e4 : 6 * q + 1 + 4 = 6 * q + 5 := by omega
    have e5 : 6 * q + 1 + 5 = 6 * (q + 1) := by omega
    have e6 : 6 * q + 1 + 6 = 6 * (q + 1) + 1 := by omega
    have e8 : 6 * q + 1 + 8 = 6 * (q + 1) + 3 := by omega
    have e9 : 6 * q + 1 + 9 = 6 * (q + 1) + 4 := by omega
    have e10 : 6 * q + 1 + 10 = 6 * (q + 1) + 5 := by omega
    have e11 : 6 * q + 1 + 11 = 6 * (q + 2) := by omega
    have e12 : 6 * q + 1 + 12 = 6 * (q + 2) + 1 := by omega
    have e13 : 6 * q + 1 + 13 = 6 * (q + 2) + 2 := by omega
    have e14 : 6 * q + 1 + 14 = 6 * (q + 2) + 3 := by omega
    rw [e1, e2, e3, e4, e5, e6, e8, e9, e10, e11, e12, e13, e14,
      hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
      hq1.1, hq1.2.1, hq1.2.2.2.1, hq1.2.2.2.2.1, hq1.2.2.2.2.2,
      hq2.1, hq2.2.1, hq2.2.2.1, hq2.2.2.2.1]
    push_cast; ring
  · -- r = 2
    have e1 : 6 * q + 2 + 1 = 6 * q + 3 := by omega
    have e2 : 6 * q + 2 + 2 = 6 * q + 4 := by omega
    have e3 : 6 * q + 2 + 3 = 6 * q + 5 := by omega
    have e4 : 6 * q + 2 + 4 = 6 * (q + 1) := by omega
    have e5 : 6 * q + 2 + 5 = 6 * (q + 1) + 1 := by omega
    have e6 : 6 * q + 2 + 6 = 6 * (q + 1) + 2 := by omega
    have e8 : 6 * q + 2 + 8 = 6 * (q + 1) + 4 := by omega
    have e9 : 6 * q + 2 + 9 = 6 * (q + 1) + 5 := by omega
    have e10 : 6 * q + 2 + 10 = 6 * (q + 2) := by omega
    have e11 : 6 * q + 2 + 11 = 6 * (q + 2) + 1 := by omega
    have e12 : 6 * q + 2 + 12 = 6 * (q + 2) + 2 := by omega
    have e13 : 6 * q + 2 + 13 = 6 * (q + 2) + 3 := by omega
    have e14 : 6 * q + 2 + 14 = 6 * (q + 2) + 4 := by omega
    rw [e1, e2, e3, e4, e5, e6, e8, e9, e10, e11, e12, e13, e14,
      hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
      hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2.2.1, hq1.2.2.2.2.2,
      hq2.1, hq2.2.1, hq2.2.2.1, hq2.2.2.2.1, hq2.2.2.2.2.1]
    push_cast; ring
  · -- r = 3
    have e1 : 6 * q + 3 + 1 = 6 * q + 4 := by omega
    have e2 : 6 * q + 3 + 2 = 6 * q + 5 := by omega
    have e3 : 6 * q + 3 + 3 = 6 * (q + 1) := by omega
    have e4 : 6 * q + 3 + 4 = 6 * (q + 1) + 1 := by omega
    have e5 : 6 * q + 3 + 5 = 6 * (q + 1) + 2 := by omega
    have e6 : 6 * q + 3 + 6 = 6 * (q + 1) + 3 := by omega
    have e8 : 6 * q + 3 + 8 = 6 * (q + 1) + 5 := by omega
    have e9 : 6 * q + 3 + 9 = 6 * (q + 2) := by omega
    have e10 : 6 * q + 3 + 10 = 6 * (q + 2) + 1 := by omega
    have e11 : 6 * q + 3 + 11 = 6 * (q + 2) + 2 := by omega
    have e12 : 6 * q + 3 + 12 = 6 * (q + 2) + 3 := by omega
    have e13 : 6 * q + 3 + 13 = 6 * (q + 2) + 4 := by omega
    have e14 : 6 * q + 3 + 14 = 6 * (q + 2) + 5 := by omega
    rw [e1, e2, e3, e4, e5, e6, e8, e9, e10, e11, e12, e13, e14,
      hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
      hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2.1, hq1.2.2.2.2.2,
      hq2.1, hq2.2.1, hq2.2.2.1, hq2.2.2.2.1, hq2.2.2.2.2.1, hq2.2.2.2.2.2]
    push_cast; ring
  · -- r = 4
    have e1 : 6 * q + 4 + 1 = 6 * q + 5 := by omega
    have e2 : 6 * q + 4 + 2 = 6 * (q + 1) := by omega
    have e3 : 6 * q + 4 + 3 = 6 * (q + 1) + 1 := by omega
    have e4 : 6 * q + 4 + 4 = 6 * (q + 1) + 2 := by omega
    have e5 : 6 * q + 4 + 5 = 6 * (q + 1) + 3 := by omega
    have e6 : 6 * q + 4 + 6 = 6 * (q + 1) + 4 := by omega
    have e8 : 6 * q + 4 + 8 = 6 * (q + 2) := by omega
    have e9 : 6 * q + 4 + 9 = 6 * (q + 2) + 1 := by omega
    have e10 : 6 * q + 4 + 10 = 6 * (q + 2) + 2 := by omega
    have e11 : 6 * q + 4 + 11 = 6 * (q + 2) + 3 := by omega
    have e12 : 6 * q + 4 + 12 = 6 * (q + 2) + 4 := by omega
    have e13 : 6 * q + 4 + 13 = 6 * (q + 2) + 5 := by omega
    have e14 : 6 * q + 4 + 14 = 6 * (q + 3) := by omega
    rw [e1, e2, e3, e4, e5, e6, e8, e9, e10, e11, e12, e13, e14,
      hq0.2.2.2.2.1, hq0.2.2.2.2.2,
      hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2.1, hq1.2.2.2.2.1,
      hq2.1, hq2.2.1, hq2.2.2.1, hq2.2.2.2.1, hq2.2.2.2.2.1, hq2.2.2.2.2.2,
      hq3.1]
    push_cast; ring
  · -- r = 5
    have e1 : 6 * q + 5 + 1 = 6 * (q + 1) := by omega
    have e2 : 6 * q + 5 + 2 = 6 * (q + 1) + 1 := by omega
    have e3 : 6 * q + 5 + 3 = 6 * (q + 1) + 2 := by omega
    have e4 : 6 * q + 5 + 4 = 6 * (q + 1) + 3 := by omega
    have e5 : 6 * q + 5 + 5 = 6 * (q + 1) + 4 := by omega
    have e6 : 6 * q + 5 + 6 = 6 * (q + 1) + 5 := by omega
    have e8 : 6 * q + 5 + 8 = 6 * (q + 2) + 1 := by omega
    have e9 : 6 * q + 5 + 9 = 6 * (q + 2) + 2 := by omega
    have e10 : 6 * q + 5 + 10 = 6 * (q + 2) + 3 := by omega
    have e11 : 6 * q + 5 + 11 = 6 * (q + 2) + 4 := by omega
    have e12 : 6 * q + 5 + 12 = 6 * (q + 2) + 5 := by omega
    have e13 : 6 * q + 5 + 13 = 6 * (q + 3) := by omega
    have e14 : 6 * q + 5 + 14 = 6 * (q + 3) + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e8, e9, e10, e11, e12, e13, e14,
      hq0.2.2.2.2.2,
      hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2.1, hq1.2.2.2.2.1, hq1.2.2.2.2.2,
      hq2.2.1, hq2.2.2.1, hq2.2.2.2.1, hq2.2.2.2.2.1, hq2.2.2.2.2.2,
      hq3.1, hq3.2.1]
    push_cast; ring

end OMA.P_oeis_a195806

theorem OMA.solution : type_of% @OMA.S_oeis_a195806.main :=
  ⟨OMA.P_oeis_a195806.recurrence_all, OMA.P_oeis_a195806.closed_form_all⟩
