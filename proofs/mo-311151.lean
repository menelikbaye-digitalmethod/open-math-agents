import OMAStatements.S_mo_311151
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MvPolynomial Matrix Module

namespace OMA.S_mo_311151

private theorem map_compound {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n k : ℕ} (g : Matrix (Fin n) (Fin n) R) :
    (compound g : Matrix (WedgeIndex n k) (WedgeIndex n k) R).map f = compound (g.map f) := by
  ext i j
  exact f.map_det _

private theorem compound_smul {R : Type*} [CommRing R] {n k : ℕ}
    (c : R) (g : Matrix (Fin n) (Fin n) R) :
    (compound (c • g) : Matrix (WedgeIndex n k) (WedgeIndex n k) R) =
      c ^ k • compound g := by
  ext i j
  simp [compound, Matrix.submatrix_smul]

private theorem adjugate_of_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.GeneralLinearGroup ι ℝ) :
    (↑g : Matrix ι ι ℝ).adjugate = (↑g : Matrix ι ι ℝ).det • (↑(g⁻¹) : Matrix ι ι ℝ) := by
  calc
    _ = ((↑g : Matrix ι ι ℝ).adjugate * ↑g) * ↑(g⁻¹) := by
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = _ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

private noncomputable def values {ι κ : Type*} (g : Matrix ι ι ℝ) (a : Matrix κ κ ℝ) :
    Variables ι κ → ℝ :=
  Sum.elim (fun ij => g ij.1 ij.2) (fun ij => a ij.1 ij.2)

private theorem eval_column {n k d : ℕ} (e : Entries (WedgeIndex n k) →₀ ℕ)
    (he : e.sum (fun _ m => m) ≤ d) (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (a : Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ) :
    eval (values (↑g) a) (equationColumn n k d e) =
    ((↑g : Matrix (Fin n) (Fin n) ℝ).det ^ k) ^ d *
      (e.prod (fun ij m => (compound (↑g) * a * compound (↑(g⁻¹)) :
        Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ) ij.1 ij.2 ^ m) -
       e.prod (fun ij m => a ij.1 ij.2 ^ m)) := by
  classical
  let f := eval (values (↑g : Matrix (Fin n) (Fin n) ℝ) a)
  let G := genericLeft (Fin n) (WedgeIndex n k)
  let A := genericRight (Fin n) (WedgeIndex n k)
  let B : Matrix (WedgeIndex n k) (WedgeIndex n k) _ := compound G * A * compound G.adjugate
  let c := (↑g : Matrix (Fin n) (Fin n) ℝ).det ^ k
  let b : Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ :=
    compound (↑g) * a * compound (↑(g⁻¹))
  have hG : G.map f = ↑g := by
    ext i j
    simp [G, f, genericLeft, values]
  have hA : A.map f = a := by
    ext i j
    simp [A, f, genericRight, values]
  have hAdj : G.adjugate.map f = (↑g : Matrix (Fin n) (Fin n) ℝ).adjugate := by
    calc
      _ = (G.map f).adjugate := f.map_adjugate G
      _ = _ := by rw [hG]
  have hB : B.map f = c • b := by
    simp only [B, Matrix.map_mul, map_compound, hG, hA, hAdj]
    rw [adjugate_of_unit g, compound_smul, Matrix.mul_smul]
  have hD : f (G.det ^ k) = c := by
    rw [map_pow, f.map_det]
    change (G.map f).det ^ k = _
    rw [hG]
  change f ((G.det ^ k) ^ (d - e.sum (fun _ m => m)) *
    e.prod (fun ij m => B ij.1 ij.2 ^ m) -
    (G.det ^ k) ^ d * e.prod (fun ij m => A ij.1 ij.2 ^ m)) = _
  simp only [map_sub, map_mul, map_pow, hD, Finsupp.prod, map_prod]
  change c ^ (d - e.sum (fun _ m => m)) *
    (∏ ij ∈ e.support, ((B.map f) ij.1 ij.2) ^ e ij) -
    c ^ d * (∏ ij ∈ e.support, ((A.map f) ij.1 ij.2) ^ e ij) = _
  rw [hB, hA]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add]
  change c ^ (d - e.sum (fun _ m => m) + e.sum (fun _ m => m)) *
    (∏ ij ∈ e.support, b ij.1 ij.2 ^ e ij) -
    c ^ d * (∏ ij ∈ e.support, a ij.1 ij.2 ^ e ij) = _
  rw [Nat.sub_add_cancel he, mul_sub]

private theorem evaluation_formula {n k d : ℕ} (p : MvPolynomial (Entries (WedgeIndex n k)) ℝ)
    (hp : p.totalDegree ≤ d) (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (a : Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ) :
    eval (values (↑g) a) (∑ e ∈ p.support, C (p.coeff e) * equationColumn n k d e) =
      ((↑g : Matrix (Fin n) (Fin n) ℝ).det ^ k) ^ d *
        (eval (fun ij => (compound (↑g) * a * compound (↑(g⁻¹)) :
          Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ) ij.1 ij.2) p -
         eval (fun ij => a ij.1 ij.2) p) := by
  classical
  simp only [map_sum, map_mul, eval_C]
  conv_rhs => rw [eval_eq, eval_eq]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [eval_column e ((MvPolynomial.le_totalDegree he).trans hp)]
  simp only [Finsupp.prod]
  ring

set_option maxHeartbeats 900000 in
private theorem classify {n k d : ℕ} (p : MvPolynomial (Entries (WedgeIndex n k)) ℝ)
    (hp : p.totalDegree ≤ d) :
    Invariant p ↔ ∀ r : Variables (Fin n) (WedgeIndex n k) →₀ ℕ,
      ∑ e ∈ p.support, p.coeff e * (equationColumn n k d e).coeff r = 0 := by
  classical
  let q := ∑ e ∈ p.support, C (p.coeff e) * equationColumn n k d e
  have hcoeff (r) : q.coeff r =
      ∑ e ∈ p.support, p.coeff e * (equationColumn n k d e).coeff r := by
    simp [q, coeff_sum, coeff_C_mul]
  constructor
  · intro h r
    let G := genericLeft (Fin n) (WedgeIndex n k)
    have hdet (g₀ : Matrix (Fin n) (Fin n) ℝ) (a₀ : Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ) :
        eval (values g₀ a₀) G.det = g₀.det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      exact eval_X (Sum.inl (i, j))
    have hnz : G.det ≠ 0 := by
      intro hz
      have hh := hdet 1 0
      rw [hz, map_zero, Matrix.det_one] at hh
      exact zero_ne_one hh
    have hprod : q * G.det = 0 := by
      apply MvPolynomial.funext
      intro x
      let g : Matrix (Fin n) (Fin n) ℝ := fun i j => x (.inl (i, j))
      let a : Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ := fun i j => x (.inr (i, j))
      have hx : values g a = x := by
        funext t
        cases t <;> rfl
      rw [← hx, map_mul, map_zero, hdet]
      by_cases hg : g.det = 0
      · rw [hg, mul_zero]
      · let u := Matrix.GeneralLinearGroup.mkOfDetNeZero g hg
        change eval (values (↑u : Matrix (Fin n) (Fin n) ℝ) a) q * g.det = 0
        change eval (values (↑u : Matrix (Fin n) (Fin n) ℝ) a)
          (∑ e ∈ p.support, C (p.coeff e) * equationColumn n k d e) * g.det = 0
        rw [evaluation_formula p hp u a, h u a, sub_self, mul_zero, zero_mul]
    have hzero : q = 0 := (mul_eq_zero.mp hprod).resolve_right hnz
    rw [← hcoeff, hzero, coeff_zero]
  · intro h g a
    have hq : q = 0 := by
      ext r
      rw [hcoeff, h, coeff_zero]
    have hev := evaluation_formula p hp g a
    change eval (values (↑g) a) q = _ at hev
    rw [hq, map_zero] at hev
    have hne : (((↑g : Matrix (Fin n) (Fin n) ℝ).det ^ k) ^ d) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (Matrix.GeneralLinearGroup.det_ne_zero g))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left hne)



open scoped Kronecker

private abbrev PairIndex (n : ℕ) := Fin n × Fin n

private def orderedPair {n : ℕ} (s : WedgeIndex n 2) : PairIndex n :=
  (Set.powersetCard.ofFinEmbEquiv.symm s 0, Set.powersetCard.ofFinEmbEquiv.symm s 1)

private theorem orderedPair_lt {n : ℕ} (s : WedgeIndex n 2) :
    (orderedPair s).1 < (orderedPair s).2 :=
  (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide)

private theorem orderedPair_injective {n : ℕ} : Function.Injective (@orderedPair n) := by
  intro s t h
  apply Set.powersetCard.ofFinEmbEquiv.symm.injective
  apply DFunLike.ext
  intro i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private def pairSubset {n : ℕ} {i j : Fin n} (h : i < j) : WedgeIndex n 2 :=
  Set.powersetCard.ofFinEmbEquiv
    (OrderEmbedding.ofStrictMono (Fin.cons i (fun _ : Fin 1 => j)) (by
      intro s t hst
      fin_cases s <;> fin_cases t <;> simp_all))

@[local simp] private theorem orderedPair_pairSubset {n : ℕ} {i j : Fin n} (h : i < j) :
    orderedPair (pairSubset h) = (i, j) := by
  simp [orderedPair, pairSubset, OrderEmbedding.ofStrictMono]

private def alternatingInclusion {R : Type*} [Ring R] {n : ℕ} :
    Matrix (PairIndex n) (WedgeIndex n 2) R :=
  fun ij s => (if ij = orderedPair s then 1 else 0) -
    (if ij = (orderedPair s).swap then 1 else 0)

private theorem kronecker_inclusion {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) :
    (g ⊗ₖ g) * alternatingInclusion = alternatingInclusion * (compound g :
      Matrix (WedgeIndex n 2) (WedgeIndex n 2) ℝ) := by
  classical
  ext ij s
  rcases ij with ⟨i, j⟩
  let a := (orderedPair s).1
  let b := (orderedPair s).2
  have hleft : ((g ⊗ₖ g) * (alternatingInclusion : Matrix (PairIndex n) (WedgeIndex n 2) ℝ)) (i, j) s =
      g i a * g j b - g i b * g j a := by
    simp [Matrix.mul_apply, alternatingInclusion, mul_sub, Finset.sum_sub_distrib,
      a, b]
  rw [hleft]
  have hminor (t : WedgeIndex n 2) :
      compound g t s = g (orderedPair t).1 a * g (orderedPair t).2 b -
        g (orderedPair t).1 b * g (orderedPair t).2 a := by
    simp [compound, Matrix.det_fin_two, orderedPair, a, b]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hp (t : WedgeIndex n 2) : ((i, j) = orderedPair t) ↔ pairSubset hij = t := by
      rw [← orderedPair_pairSubset hij, orderedPair_injective.eq_iff]
    have hn (t : WedgeIndex n 2) : (i, j) ≠ (orderedPair t).swap := by
      intro h
      have ht := orderedPair_lt t
      have hi := congrArg Prod.fst h
      have hj := congrArg Prod.snd h
      change i = (orderedPair t).2 at hi
      change j = (orderedPair t).1 at hj
      rw [← hi, ← hj] at ht
      exact (not_lt_of_ge hij.le) ht
    simp [Matrix.mul_apply, alternatingInclusion, hp, hn, hminor, eq_comm]
  · have hp (t : WedgeIndex n 2) : (i, i) ≠ orderedPair t := by
      intro h
      have ht := orderedPair_lt t
      rw [← h] at ht
      exact (lt_irrefl i) ht
    have hn (t : WedgeIndex n 2) : (i, i) ≠ (orderedPair t).swap := by
      intro h
      exact hp t (by simpa using congrArg Prod.swap h)
    simp [Matrix.mul_apply, alternatingInclusion, hp, hn, mul_comm]
  · have hp (t : WedgeIndex n 2) : (i, j) ≠ orderedPair t := by
      intro h
      have ht := orderedPair_lt t
      rw [← h] at ht
      exact (not_lt_of_ge hji.le) ht
    have hn (t : WedgeIndex n 2) : ((i, j) = (orderedPair t).swap) ↔ pairSubset hji = t := by
      rw [← Prod.swap_inj, Prod.swap_swap]
      change ((j, i) = orderedPair t) ↔ _
      rw [← orderedPair_pairSubset hji, orderedPair_injective.eq_iff]
    simp [Matrix.mul_apply, alternatingInclusion, hp, hn, hminor, eq_comm]
    ring

private theorem compound_transpose {n k : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) :
    compound gᵀ = (compound g : Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ)ᵀ := by
  ext i j
  exact Matrix.det_transpose (g.submatrix (Set.powersetCard.ofFinEmbEquiv.symm j)
    (Set.powersetCard.ofFinEmbEquiv.symm i))

private theorem inclusion_kronecker {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) :
    (alternatingInclusion : Matrix (PairIndex n) (WedgeIndex n 2) ℝ)ᵀ * (g ⊗ₖ g) =
      compound g * alternatingInclusionᵀ := by
  have h := congrArg Matrix.transpose (kronecker_inclusion gᵀ)
  have hk : (gᵀ ⊗ₖ gᵀ)ᵀ = g ⊗ₖ g := by ext ⟨i, j⟩ ⟨a, b⟩; rfl
  simpa only [Matrix.transpose_mul, hk, compound_transpose, Matrix.transpose_transpose] using h

private def partialTrace {R : Type*} [AddCommMonoid R] {n : ℕ}
    (a : Matrix (PairIndex n) (PairIndex n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j => ∑ l : Fin n, a (i, l) (j, l)

private theorem trace_partial_mul {n : ℕ} (a : Matrix (PairIndex n) (PairIndex n) ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) :
    (partialTrace a * g).trace = (a * (g ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTrace,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [Finset.sum_mul, mul_ite]

private theorem partialTrace_conj {n : ℕ} (g h : Matrix (Fin n) (Fin n) ℝ)
    (hg : h * g = 1) (a : Matrix (PairIndex n) (PairIndex n) ℝ) :
    partialTrace ((g ⊗ₖ g) * a * (h ⊗ₖ h)) = g * partialTrace a * h := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro z
  rw [trace_partial_mul]
  calc
    (((g ⊗ₖ g) * a * (h ⊗ₖ h)) * (z ⊗ₖ 1)).trace =
        (a * ((h * z * g) ⊗ₖ 1)).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (g ⊗ₖ g),
        Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, hg]
    _ = ((g * partialTrace a * h) * z).trace := by
      rw [← trace_partial_mul]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm g]
      simp only [Matrix.mul_assoc]

private def contraction {R : Type*} [Ring R] {n : ℕ}
    (a : Matrix (WedgeIndex n 2) (WedgeIndex n 2) R) : Matrix (Fin n) (Fin n) R :=
  partialTrace (alternatingInclusion * a * alternatingInclusionᵀ)

private theorem contraction_conj {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (a : Matrix (WedgeIndex n 2) (WedgeIndex n 2) ℝ) :
    contraction (compound (↑g) * a * compound (↑(g⁻¹))) =
      (↑g : Matrix (Fin n) (Fin n) ℝ) * contraction a * (↑(g⁻¹) : Matrix (Fin n) (Fin n) ℝ) := by
  let E : Matrix (PairIndex n) (WedgeIndex n 2) ℝ := alternatingInclusion
  let G : Matrix (Fin n) (Fin n) ℝ := ↑g
  let H : Matrix (Fin n) (Fin n) ℝ := ↑(g⁻¹)
  let C := (compound G : Matrix (WedgeIndex n 2) (WedgeIndex n 2) ℝ)
  let D := (compound H : Matrix (WedgeIndex n 2) (WedgeIndex n 2) ℝ)
  have hleft : E * C = (G ⊗ₖ G) * E := (kronecker_inclusion G).symm
  have hright : D * Eᵀ = Eᵀ * (H ⊗ₖ H) := (inclusion_kronecker H).symm
  change partialTrace (E * (C * a * D) * Eᵀ) =
    G * partialTrace (E * a * Eᵀ) * H
  calc
    _ = partialTrace (((E * C) * a) * (D * Eᵀ)) := by
      simp only [Matrix.mul_assoc]
    _ = partialTrace ((G ⊗ₖ G) * (E * a * Eᵀ) * (H ⊗ₖ H)) := by
      rw [hleft, hright]
      simp only [Matrix.mul_assoc]
    _ = _ := partialTrace_conj G H (Units.inv_mul g) _

private noncomputable def contractionPolynomial (n : ℕ) :
    MvPolynomial (Entries (WedgeIndex n 2)) ℝ :=
  let A : Matrix (WedgeIndex n 2) (WedgeIndex n 2)
      (MvPolynomial (Entries (WedgeIndex n 2)) ℝ) := fun i j => X (i, j)
  (contraction A * contraction A).trace

private theorem eval_contractionPolynomial {n : ℕ}
    (a : Matrix (WedgeIndex n 2) (WedgeIndex n 2) ℝ) :
    eval (fun ij => a ij.1 ij.2) (contractionPolynomial n) =
      (contraction a * contraction a).trace := by
  let f := eval (fun ij : Entries (WedgeIndex n 2) => a ij.1 ij.2)
  let A : Matrix (WedgeIndex n 2) (WedgeIndex n 2)
      (MvPolynomial (Entries (WedgeIndex n 2)) ℝ) := fun i j => X (i, j)
  have hA : A.map f = a := by ext i j; exact eval_X (i, j)
  let E : Matrix (PairIndex n) (WedgeIndex n 2) (MvPolynomial (Entries (WedgeIndex n 2)) ℝ) :=
    alternatingInclusion
  have hE : E.map f = alternatingInclusion := by
    ext i j
    simp only [E, Matrix.map_apply, alternatingInclusion, map_sub, apply_ite f, map_one, map_zero]
  have hC : (contraction A).map f = contraction a := by
    change (partialTrace (E * A * Eᵀ)).map f = _
    have hmap (B : Matrix (PairIndex n) (PairIndex n) (MvPolynomial (Entries (WedgeIndex n 2)) ℝ)) :
        (partialTrace B).map f = partialTrace (B.map f) := by
      ext i j
      simp only [partialTrace, Matrix.map_apply, map_sum]
    have hEt : Eᵀ.map f = (E.map f)ᵀ := rfl
    rw [hmap, Matrix.map_mul, Matrix.map_mul, hA, hEt, hE]
    rfl
  change f (contraction A * contraction A).trace = _
  rw [AddMonoidHom.map_trace f, Matrix.map_mul, hC]

private theorem contraction_degree (n : ℕ) : (contractionPolynomial n).totalDegree ≤ 2 := by
  let A : Matrix (WedgeIndex n 2) (WedgeIndex n 2)
      (MvPolynomial (Entries (WedgeIndex n 2)) ℝ) := fun i j => X (i, j)
  let E : Matrix (PairIndex n) (WedgeIndex n 2) (MvPolynomial (Entries (WedgeIndex n 2)) ℝ) :=
    alternatingInclusion
  have hE (i : PairIndex n) (j : WedgeIndex n 2) : (E i j).totalDegree ≤ 0 := by
    change ((if i = orderedPair j then 1 else 0) -
      (if i = (orderedPair j).swap then 1 else 0) :
        MvPolynomial (Entries (WedgeIndex n 2)) ℝ).totalDegree ≤ 0
    have hone : (1 : MvPolynomial (Entries (WedgeIndex n 2)) ℝ).totalDegree = 0 :=
      totalDegree_one
    have hneg : (-1 : MvPolynomial (Entries (WedgeIndex n 2)) ℝ).totalDegree = 0 := by
      have hc := totalDegree_C (σ := Entries (WedgeIndex n 2)) (-1 : ℝ)
      simpa only [map_neg, C_1] using hc
    split <;> split <;> simp [hone, hneg]
  have hC (i j : Fin n) : ((contraction A) i j).totalDegree ≤ 1 := by
    change (∑ l : Fin n, (E * A * Eᵀ) (i, l) (j, l)).totalDegree ≤ 1
    apply totalDegree_finsetSum_le
    intro l _
    rw [Matrix.mul_apply]
    apply totalDegree_finsetSum_le
    intro s _
    apply (totalDegree_mul _ _).trans
    have ht := hE (j, l) s
    change (∑ t : WedgeIndex n 2, E (i, l) t * A t s).totalDegree +
      (E (j, l) s).totalDegree ≤ 1
    rw [Nat.le_zero.mp ht, Nat.add_zero]
    apply totalDegree_finsetSum_le
    intro t _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hE (i, l) t)
      (totalDegree_X (R := ℝ) (t, s)).le)
  change (contraction A * contraction A).trace.totalDegree ≤ 2
  apply totalDegree_finsetSum_le
  intro i _
  change ((contraction A * contraction A) i i).totalDegree ≤ 2
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hC i j) (hC j i))

private theorem contraction_invariant (n : ℕ) : Invariant (contractionPolynomial n) := by
  intro g a
  rw [eval_contractionPolynomial, eval_contractionPolynomial, contraction_conj]
  let G : Matrix (Fin n) (Fin n) ℝ := ↑g
  let H : Matrix (Fin n) (Fin n) ℝ := ↑(g⁻¹)
  let B := contraction a
  have hHG : H * G = 1 := Units.inv_mul g
  change ((G * B * H) * (G * B * H)).trace = (B * B).trace
  calc
    _ = (G * (B * ((H * G) * (B * H)))).trace := by simp only [Matrix.mul_assoc]
    _ = (G * ((B * B) * H)).trace := by rw [hHG, Matrix.one_mul, Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm G, Matrix.mul_assoc, hHG, Matrix.mul_one]

private theorem contraction_add {R : Type*} [Ring R] {n : ℕ}
    (a b : Matrix (WedgeIndex n 2) (WedgeIndex n 2) R) :
    contraction (a + b) = contraction a + contraction b := by
  ext i j
  simp [contraction, Matrix.mul_add, Matrix.add_mul, partialTrace, Finset.sum_add_distrib]

private theorem contraction_single {n : ℕ} (s : WedgeIndex n 2) :
    contraction (Matrix.single s s (1 : ℝ)) =
      Matrix.single (orderedPair s).1 (orderedPair s).1 1 +
      Matrix.single (orderedPair s).2 (orderedPair s).2 1 := by
  classical
  let i := (orderedPair s).1
  let j := (orderedPair s).2
  have hne : i ≠ j := (orderedPair_lt s).ne
  have hs : orderedPair s = (i, j) := rfl
  have hprod (a b : PairIndex n) :
      ((alternatingInclusion : Matrix (PairIndex n) (WedgeIndex n 2) ℝ) *
        Matrix.single s s (1 : ℝ) * (alternatingInclusion : Matrix (PairIndex n) (WedgeIndex n 2) ℝ)ᵀ) a b =
      alternatingInclusion a s * alternatingInclusion b s := by
    let E : Matrix (PairIndex n) (WedgeIndex n 2) ℝ := alternatingInclusion
    change ((E * Matrix.single s s (1 : ℝ)) * Eᵀ) a b = E a s * E b s
    have hterm (t : WedgeIndex n 2) :
        (E * Matrix.single s s (1 : ℝ)) a t = if t = s then E a s else 0 := by
      by_cases h : t = s
      · subst t
        simp
      · simp [h, Matrix.mul_single_apply_of_ne]
    change (∑ t, (E * Matrix.single s s (1 : ℝ)) a t * E b t) = _
    simp only [hterm, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ext a b
  let E : Matrix (PairIndex n) (WedgeIndex n 2) ℝ := alternatingInclusion
  change (∑ l : Fin n, (E * Matrix.single s s (1 : ℝ) * Eᵀ) (a,l) (b,l)) = _
  simp only [show ∀ l : Fin n, (E * Matrix.single s s (1 : ℝ) * Eᵀ) (a,l) (b,l) =
    alternatingInclusion (a,l) s * alternatingInclusion (b,l) s from fun l => hprod (a,l) (b,l)]
  simp only [alternatingInclusion, hs, Prod.swap_prod_mk, Prod.mk.injEq, Matrix.add_apply,
    Matrix.single_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    simp_all [Matrix.single, eq_comm]

private theorem perm_conj_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (s : ι) :
    σ.permMatrix ℝ * Matrix.single s s (1 : ℝ) * σ⁻¹.permMatrix ℝ =
      Matrix.single (σ.symm s) (σ.symm s) 1 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.permMatrix,
    PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

private theorem inclusion_gram_same_second {n : ℕ} (i j l : Fin n) :
    let E : Matrix (PairIndex n) (WedgeIndex n 2) ℝ := alternatingInclusion
    (E * Eᵀ) (i, l) (j, l) = if i = j ∧ i ≠ l then 1 else 0 := by
  classical
  intro E
  have hnotSwap {a b : Fin n} (h : a < b) (s : WedgeIndex n 2) :
      (a, b) ≠ (orderedPair s).swap := by
    intro he
    have h₁ : a = (orderedPair s).2 := congrArg Prod.fst he
    have h₂ : b = (orderedPair s).1 := congrArg Prod.snd he
    have hs := orderedPair_lt s
    rw [← h₁, ← h₂] at hs
    exact (not_lt_of_ge h.le) hs
  have hlt {a b : Fin n} (h : a < b) (s : WedgeIndex n 2) :
      E (a, b) s = if s = pairSubset h then 1 else 0 := by
    have he : ((a, b) = orderedPair s) ↔ pairSubset h = s := by
      rw [← orderedPair_pairSubset h, orderedPair_injective.eq_iff]
    simp [E, alternatingInclusion, hnotSwap h s, he, eq_comm]
  have hgt {a b : Fin n} (h : b < a) (s : WedgeIndex n 2) :
      E (a, b) s = if s = pairSubset h then -1 else 0 := by
    have hp : (a, b) ≠ orderedPair s := by
      intro he
      exact hnotSwap h s (by simpa using congrArg Prod.swap he)
    have hn : ((a, b) = (orderedPair s).swap) ↔ pairSubset h = s := by
      rw [← Prod.swap_inj, Prod.swap_swap]
      change ((b, a) = orderedPair s) ↔ _
      rw [← orderedPair_pairSubset h, orderedPair_injective.eq_iff]
    simp only [E, alternatingInclusion, hp, ↓reduceIte, zero_sub, hn, neg_ite, neg_zero]
    simp [eq_comm]
  have hsame (a : Fin n) (s : WedgeIndex n 2) : E (a, a) s = 0 := by
    have hp : (a, a) ≠ orderedPair s := by
      intro he
      have hs := orderedPair_lt s
      rw [← he] at hs
      exact (lt_irrefl a) hs
    have hn : (a, a) ≠ (orderedPair s).swap := by
      intro he
      exact hp (by simpa using congrArg Prod.swap he)
    simp [E, alternatingInclusion, hp, hn]
  rw [Matrix.mul_apply]
  change (∑ s, E (i,l) s * E (j,l) s) = _
  rcases lt_trichotomy i l with hil | rfl | hli
  · simp only [hlt hil, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul]
    simp [E, alternatingInclusion, hil.ne, hil.ne', eq_comm]
  · simp [hsame]
  · simp only [hgt hli, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      neg_one_mul]
    simp [E, alternatingInclusion, hli.ne, hli.ne', eq_comm]

private theorem contraction_compound_diagonal {n : ℕ} (f : Fin n → ℝ) :
    contraction (compound (Matrix.diagonal f)) =
      Matrix.diagonal (fun i => ∑ l : Fin n, if i = l then 0 else f i * f l) := by
  let D := Matrix.diagonal f
  let E : Matrix (PairIndex n) (WedgeIndex n 2) ℝ := alternatingInclusion
  change partialTrace (E * compound D * Eᵀ) = _
  rw [← kronecker_inclusion D, Matrix.mul_assoc]
  change partialTrace ((Matrix.diagonal f ⊗ₖ Matrix.diagonal f) * (E * Eᵀ)) = _
  rw [Matrix.diagonal_kronecker_diagonal]
  ext i j
  have hgram (l : Fin n) : (E * Eᵀ) (i, l) (j, l) =
      if i = j ∧ i ≠ l then 1 else 0 := inclusion_gram_same_second i j l
  simp only [partialTrace, Matrix.diagonal_mul, Matrix.diagonal_apply]
  simp_rw [hgram]
  by_cases h : i = j
  · subst j
    simp only [true_and, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hil : i = l <;> simp [hil]
  · simp [h]

private theorem evaluation_contraction_diagonal {n : ℕ} (f : Fin n → ℝ) :
    eval (fun ij => (compound (Matrix.diagonal f) : Matrix (WedgeIndex n 2) (WedgeIndex n 2) ℝ)
      ij.1 ij.2) (contractionPolynomial n) =
      ∑ i : Fin n, (∑ l : Fin n, if i = l then 0 else f i * f l) ^ 2 := by
  rw [eval_contractionPolynomial, contraction_compound_diagonal,
    Matrix.diagonal_mul_diagonal']
  simp [Matrix.trace, pow_two]

private theorem contraction_does_not_factor_through_det :
    ∃ g h : Matrix (Fin 5) (Fin 5) ℝ, g.det = 1 ∧ h.det = 1 ∧
      eval (fun ij => (compound g : Matrix (WedgeIndex 5 2) (WedgeIndex 5 2) ℝ) ij.1 ij.2)
        (contractionPolynomial 5) ≠
      eval (fun ij => (compound h : Matrix (WedgeIndex 5 2) (WedgeIndex 5 2) ℝ) ij.1 ij.2)
        (contractionPolynomial 5) := by
  let f : Fin 5 → ℝ := fun _ => 1
  let s : Fin 5 → ℝ := fun i => if i.val < 2 then -1 else 1
  refine ⟨Matrix.diagonal f, Matrix.diagonal s, ?_, ?_, ?_⟩
  · simp [f]
  · norm_num [Matrix.det_diagonal, s, Fin.prod_univ_succ, Fin.val_succ]
  · have hsum (w : Fin 5 → ℝ) (i : Fin 5) :
        (∑ l, if i = l then 0 else w i * w l) = w i * ((∑ l, w l) - w i) := by
      classical
      calc
        _ = ∑ l, (w i * w l - if l = i then w i * w i else 0) := by
          apply Finset.sum_congr rfl
          intro l _
          by_cases h : i = l <;> simp [h, eq_comm]
        _ = _ := by simp [Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
    rw [evaluation_contraction_diagonal, evaluation_contraction_diagonal]
    simp_rw [hsum]
    have hf : (∑ i, f i) = 5 := by simp [f]
    have hs : (∑ i, s i) = 1 := by norm_num [s, Fin.sum_univ_succ, Fin.val_succ]
    rw [hf, hs]
    norm_num [f, s, Fin.sum_univ_succ, Fin.val_succ]

private theorem extra_invariant :
    ∃ p : MvPolynomial (Entries (WedgeIndex 5 2)) ℝ, p.totalDegree ≤ 2 ∧
      Invariant p ∧ ¬ FullyInvariant p ∧
      ∃ g h : Matrix (Fin 5) (Fin 5) ℝ, g.det = 1 ∧ h.det = 1 ∧
        evalCompound p g ≠ evalCompound p h := by
  classical
  let s := pairSubset (show (0 : Fin 5) < 1 by decide)
  let t := pairSubset (show (0 : Fin 5) < 2 by decide)
  let u := pairSubset (show (2 : Fin 5) < 3 by decide)
  have hst : s ≠ t := by
    intro h
    have := congrArg orderedPair h
    simp [s, t, Fin.ext_iff] at this
  have hsu : s ≠ u := by
    intro h
    have := congrArg orderedPair h
    simp [s, u, Fin.ext_iff] at this
  let σ := Equiv.swap t u
  let G : Matrix.GeneralLinearGroup (WedgeIndex 5 2) ℝ :=
    ⟨σ.permMatrix ℝ, σ⁻¹.permMatrix ℝ,
      by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
      by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
  let A : Matrix (WedgeIndex 5 2) (WedgeIndex 5 2) ℝ :=
    Matrix.single s s 1 + Matrix.single t t 1
  let B : Matrix (WedgeIndex 5 2) (WedgeIndex 5 2) ℝ :=
    Matrix.single s s 1 + Matrix.single u u 1
  have hconj : (↑G : Matrix (WedgeIndex 5 2) (WedgeIndex 5 2) ℝ) * A *
      (↑(G⁻¹) : Matrix (WedgeIndex 5 2) (WedgeIndex 5 2) ℝ) = B := by
    change σ.permMatrix ℝ * A * σ⁻¹.permMatrix ℝ = B
    simp only [A, B, Matrix.mul_add, Matrix.add_mul, perm_conj_single]
    simp [σ, Equiv.swap_apply_of_ne_of_ne hst hsu]
  refine ⟨contractionPolynomial 5, contraction_degree 5, contraction_invariant 5, ?_,
    contraction_does_not_factor_through_det⟩
  intro h
  have he := h G A
  change eval (fun ij => ((↑G : Matrix (WedgeIndex 5 2) (WedgeIndex 5 2) ℝ) * A *
      (↑(G⁻¹) : Matrix (WedgeIndex 5 2) (WedgeIndex 5 2) ℝ)) ij.1 ij.2)
      (contractionPolynomial 5) = _ at he
  rw [hconj, eval_contractionPolynomial, eval_contractionPolynomial] at he
  simp only [A, B, contraction_add, contraction_single, s, t, u,
      orderedPair_pairSubset] at he
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add] at he
  norm_num [Matrix.single_mul_single_of_ne, Fin.ext_iff] at he


private theorem mem_boundedMonomials {ι : Type*} [Fintype ι] {d : ℕ}
    (e : ι →₀ ℕ) (he : e.sum (fun _ m => m) ≤ d) :
    e ∈ boundedMonomials ι d := by
  classical
  have hentry (i : ι) : e i ≤ d := by
    by_cases hi : i ∈ e.support
    · exact (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) hi).trans he
    · simp [Finsupp.notMem_support_iff.mp hi]
  unfold boundedMonomials
  refine Finset.mem_filter.mpr ⟨?_, he⟩
  refine Finset.mem_image.mpr ⟨fun i => ⟨e i, Nat.lt_succ_of_le (hentry i)⟩,
    Finset.mem_univ _, ?_⟩
  ext i
  rfl

private theorem classify_finite {n k d : ℕ} (p : MvPolynomial (Entries (WedgeIndex n k)) ℝ)
    (hp : p.totalDegree ≤ d) :
    Invariant p ↔ ∀ r ∈ equationRows n k d,
      ∑ e ∈ p.support, p.coeff e * (equationColumn n k d e).coeff r = 0 := by
  classical
  rw [classify (d := d) p hp]
  refine ⟨fun h r _ => h r, fun h r => ?_⟩
  by_cases hr : r ∈ equationRows n k d
  · exact h r hr
  · apply Finset.sum_eq_zero
    intro e he
    have hm := mem_boundedMonomials (d := d) e ((MvPolynomial.le_totalDegree he).trans hp)
    have hz : r ∉ (equationColumn n k d e).support := by
      intro hs
      exact hr (Finset.mem_biUnion.mpr ⟨e, hm, hs⟩)
    rw [MvPolynomial.notMem_support_iff.mp hz, mul_zero]

open scoped ExteriorAlgebra

private noncomputable def standardBasis (n : ℕ) : Basis (Fin n) ℝ (Fin n → ℝ) :=
  Pi.basisFun ℝ (Fin n)

private theorem compound_toMatrix {n k : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.toMatrix ((standardBasis n).exteriorPower k) ((standardBasis n).exteriorPower k)
      (exteriorPower.map k (g.toLin (standardBasis n) (standardBasis n))) = compound g := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply,
    Matrix.submatrix_apply, Module.Basis.coord_apply]
  have h := congrFun (congrFun (LinearMap.toMatrix_toLin (standardBasis n) (standardBasis n) g)
    (Set.powersetCard.ofFinEmbEquiv.symm s i)) (Set.powersetCard.ofFinEmbEquiv.symm t j)
  simpa only [LinearMap.toMatrix_apply] using h

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev W (n k : ℕ) := ⋀[ℝ]^k (V n)

private def fullSet (n : ℕ) : WedgeIndex n n :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono (id : Fin n → Fin n) strictMono_id)

private theorem fullSet_eq {n : ℕ} (s : WedgeIndex n n) : s = fullSet n := by
  have hs (t : WedgeIndex n n) : t.val = Finset.univ :=
    Finset.eq_univ_of_card t.val (by simp)
  exact Subtype.ext ((hs s).trans (hs (fullSet n)).symm)

private theorem top_exterior_map {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (x : W n n) :
    exteriorPower.map n (g.toLin (standardBasis n) (standardBasis n)) x = g.det • x := by
  let b := (standardBasis n).exteriorPower n
  have hm : exteriorPower.map n (g.toLin (standardBasis n) (standardBasis n)) =
      g.det • (LinearMap.id : W n n →ₗ[ℝ] W n n) := by
    apply (LinearMap.toMatrix b b).injective
    rw [map_smul, LinearMap.toMatrix_id, compound_toMatrix]
    ext s t
    rw [fullSet_eq s, fullSet_eq t]
    simp [fullSet, compound, Matrix.submatrix, OrderEmbedding.ofStrictMono]
    rfl
  rw [hm]
  rfl

private def wedgeMul {n k : ℕ} (x y : W n k) : W n (k+k) :=
  ⟨x.val * y.val, by
    simpa only [ExteriorAlgebra.exteriorPower, pow_add] using Submodule.mul_mem_mul x.prop y.prop⟩

private noncomputable def wedgePair (k : ℕ) : LinearMap.BilinForm ℝ (W (k+k) k) :=
  let b := (standardBasis (k+k)).exteriorPower (k+k)
  LinearMap.mk₂ ℝ (fun x y => b.coord (fullSet (k+k)) (wedgeMul x y))
    (by intros; rw [← map_add]; congr 1; apply Subtype.ext; exact add_mul ..)
    (by intros; rw [← map_smul]; congr 1; apply Subtype.ext; exact smul_mul_assoc ..)
    (by intros; rw [← map_add]; congr 1; apply Subtype.ext; exact mul_add ..)
    (by intros; rw [← map_smul]; congr 1; apply Subtype.ext; exact mul_smul_comm ..)

private theorem exterior_map_coe {n k : ℕ} (f : V n →ₗ[ℝ] V n) (x : W n k) :
    (exteriorPower.map k f x).val = ExteriorAlgebra.map f x.val := by
  let h₁ := (⋀[ℝ]^k (V n)).subtype.comp (exteriorPower.map k f)
  let h₂ := (ExteriorAlgebra.map f).toLinearMap.comp (⋀[ℝ]^k (V n)).subtype
  have h : h₁ = h₂ := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℝ k (V n))
    rintro _ ⟨v, rfl⟩
    simp [h₁, h₂, ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun h x

private theorem wedgePair_cong {k : ℕ} (g : Matrix (Fin (k+k)) (Fin (k+k)) ℝ)
    (x y : W (k+k) k) :
    let f := exteriorPower.map k (g.toLin (standardBasis (k+k)) (standardBasis (k+k)))
    wedgePair k (f x) (f y) = g.det * wedgePair k x y := by
  intro f
  let F := g.toLin (standardBasis (k+k)) (standardBasis (k+k))
  have hxy : wedgeMul (f x) (f y) = exteriorPower.map (k+k) F (wedgeMul x y) := by
    apply Subtype.ext
    change (exteriorPower.map k F x).val * (exteriorPower.map k F y).val =
      (exteriorPower.map (k+k) F (wedgeMul x y)).val
    rw [exterior_map_coe, exterior_map_coe, exterior_map_coe]
    exact (map_mul (ExteriorAlgebra.map F) x.val y.val).symm
  change ((standardBasis (k+k)).exteriorPower (k+k)).coord _ (wedgeMul (f x) (f y)) =
    g.det * ((standardBasis (k+k)).exteriorPower (k+k)).coord _ (wedgeMul x y)
  rw [hxy, top_exterior_map, map_smul, smul_eq_mul]


private noncomputable def pairingMatrix (k : ℕ) :
    Matrix (WedgeIndex (k+k) k) (WedgeIndex (k+k) k) ℝ :=
  LinearMap.BilinForm.toMatrix ((standardBasis (k+k)).exteriorPower k) (wedgePair k)

private theorem pairingMatrix_cong {k : ℕ} (g : Matrix (Fin (k+k)) (Fin (k+k)) ℝ) :
    (compound g : Matrix (WedgeIndex (k+k) k) (WedgeIndex (k+k) k) ℝ)ᵀ *
      pairingMatrix k * compound g = g.det • pairingMatrix k := by
  let b := (standardBasis (k+k)).exteriorPower k
  let f := exteriorPower.map k (g.toLin (standardBasis (k+k)) (standardBasis (k+k)))
  have hp : (wedgePair k).comp f f = g.det • wedgePair k := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact wedgePair_cong g x y
  have h := congrArg (LinearMap.BilinForm.toMatrix b) hp
  rw [LinearMap.BilinForm.toMatrix_comp b b, map_smul] at h
  change (LinearMap.toMatrix b b f)ᵀ * pairingMatrix k * LinearMap.toMatrix b b f = _ at h
  simpa only [b, f, compound_toMatrix, pairingMatrix] using h

private theorem pairingMatrix_zero_of_overlap {k : ℕ} {s t : WedgeIndex (k+k) k}
    (h : ¬Disjoint s.val t.val) : pairingMatrix k s t = 0 := by
  rw [pairingMatrix, LinearMap.BilinForm.toMatrix_apply]
  let b := (standardBasis (k+k)).exteriorPower (k+k)
  change b.coord (fullSet (k+k)) (wedgeMul
    ((standardBasis (k+k)).exteriorPower k s)
    ((standardBasis (k+k)).exteriorPower k t)) = 0
  suffices wedgeMul ((standardBasis (k+k)).exteriorPower k s)
      ((standardBasis (k+k)).exteriorPower k t) = 0 by rw [this, map_zero]
  apply Subtype.ext
  simpa only [wedgeMul, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe, Submodule.coe_zero]
    using ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint ℝ (standardBasis (k+k)) s t h

private theorem pairingMatrix_ne_zero_of_disjoint {k : ℕ} {s t : WedgeIndex (k+k) k}
    (h : Disjoint s.val t.val) : pairingMatrix k s t ≠ 0 := by
  rw [pairingMatrix, LinearMap.BilinForm.toMatrix_apply]
  let b := (standardBasis (k+k)).exteriorPower (k+k)
  let ε : ℤˣ := (Set.powersetCard.permOfDisjoint h).sign
  change b.coord (fullSet (k+k)) (wedgeMul
    ((standardBasis (k+k)).exteriorPower k s)
    ((standardBasis (k+k)).exteriorPower k t)) ≠ 0
  have he : wedgeMul ((standardBasis (k+k)).exteriorPower k s)
      ((standardBasis (k+k)).exteriorPower k t) = (ε : ℤ) • b (fullSet (k+k)) := by
    apply Subtype.ext
    have hmul := ExteriorAlgebra.ιMulti_family_mul_of_disjoint ℝ
      (standardBasis (k+k)) s t h
    rw [fullSet_eq (Set.powersetCard.disjUnion h)] at hmul
    simpa only [wedgeMul, b, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
      Submodule.coe_smul_of_tower, Units.smul_def, ε] using hmul
  rw [he, map_zsmul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, zsmul_eq_mul, mul_one]
  exact_mod_cast Units.ne_zero ε


private def quadraticForm {ι R : Type*} [Fintype ι] [CommRing R]
    (j a : Matrix ι ι R) : R :=
  (aᵀ * j * a * jᵀ).trace

private theorem quadraticForm_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : Matrix ι ι ℝ) (f : ι → ℝ) :
    quadraticForm j (Matrix.diagonal f) = ∑ s, ∑ t, f s * f t * (j s t) ^ 2 := by
  unfold quadraticForm
  rw [Matrix.diagonal_transpose]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := Matrix.diagonal f * j * Matrix.diagonal f),
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, pow_two]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

private theorem quadraticForm_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : Matrix ι ι ℝ) (s t : ι) :
    quadraticForm j (Matrix.single s s 1 + Matrix.single t t 1) =
      (j s s) ^ 2 + (j s t) ^ 2 + ((j t s) ^ 2 + (j t t) ^ 2) := by
  rw [← Matrix.diagonal_single, ← Matrix.diagonal_single]
  rw [show Matrix.diagonal (Pi.single s (1 : ℝ)) + Matrix.diagonal (Pi.single t (1 : ℝ)) =
    Matrix.diagonal (Pi.single s 1 + Pi.single t 1) from Matrix.diagonal_add _ _]
  rw [quadraticForm_diagonal]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul]
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

private def lower (k : ℕ) : WedgeIndex (k+k) k :=
  Set.powersetCard.ofFinEmbEquiv (Fin.castAddOrderEmb k)

private def upper (k : ℕ) : WedgeIndex (k+k) k :=
  Set.powersetCard.ofFinEmbEquiv (Fin.natAddOrderEmb k)

private theorem lower_upper_disjoint (k : ℕ) : Disjoint (lower k).val (upper k).val := by
  apply Finset.disjoint_left.mpr
  intro x hxs hxt
  have hs : x ∈ Set.range (Fin.castAddOrderEmb k : Fin k ↪o Fin (k+k)) :=
    (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).mp hxs
  have ht : x ∈ Set.range (Fin.natAddOrderEmb k : Fin k ↪o Fin (k+k)) :=
    (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).mp hxt
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := ht
  have he := congrArg Fin.val (hi.trans hj.symm)
  change i.val = k + j.val at he
  omega

private noncomputable def pairingNorm (k : ℕ) : ℝ :=
  quadraticForm (pairingMatrix k) 1

private theorem pairingNorm_pos (k : ℕ) : 0 < pairingNorm k := by
  rw [pairingNorm, ← Matrix.diagonal_one, quadraticForm_diagonal]
  simp only [one_mul]
  apply Finset.sum_pos'
  · intro s _
    apply Finset.sum_nonneg
    intro t _
    exact sq_nonneg _
  · use lower k, Finset.mem_univ _
    apply Finset.sum_pos'
    · intro t _
      exact sq_nonneg _
    · use upper k, Finset.mem_univ _
      exact sq_pos_of_ne_zero (pairingMatrix_ne_zero_of_disjoint (lower_upper_disjoint k))

private theorem pairing_proportional {k : ℕ} (g : Matrix (Fin (k+k)) (Fin (k+k)) ℝ) :
    quadraticForm (pairingMatrix k) (compound g) = g.det * pairingNorm k := by
  unfold pairingNorm
  unfold quadraticForm
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, pairingMatrix_cong,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem pairingForm_conj {k : ℕ} (g : Matrix.GeneralLinearGroup (Fin (k+k)) ℝ)
    (a : Matrix (WedgeIndex (k+k) k) (WedgeIndex (k+k) k) ℝ) :
    quadraticForm (pairingMatrix k) (compound (↑g) * a * compound (↑(g⁻¹))) =
      quadraticForm (pairingMatrix k) a := by
  let G : Matrix (Fin (k+k)) (Fin (k+k)) ℝ := ↑g
  let H : Matrix (Fin (k+k)) (Fin (k+k)) ℝ := ↑(g⁻¹)
  let C : Matrix (WedgeIndex (k+k) k) (WedgeIndex (k+k) k) ℝ := compound G
  let D : Matrix (WedgeIndex (k+k) k) (WedgeIndex (k+k) k) ℝ := compound H
  let J := pairingMatrix k
  have hC : Cᵀ * J * C = G.det • J := pairingMatrix_cong G
  have hD : D * Jᵀ * Dᵀ = H.det • Jᵀ := by
    have h := congrArg Matrix.transpose (pairingMatrix_cong Hᵀ)
    simp only [compound_transpose, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.det_transpose, Matrix.transpose_smul] at h
    simpa only [C, D, J, Matrix.mul_assoc] using h
  have hdet : H.det * G.det = 1 := by
    rw [← Matrix.det_mul, show H * G = 1 from Units.inv_mul g, Matrix.det_one]
  change quadraticForm J (C * a * D) = _
  unfold quadraticForm
  simp only [Matrix.transpose_mul]
  calc
    _ = (Dᵀ * ((aᵀ * (Cᵀ * J * C) * a) * (D * Jᵀ))).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((aᵀ * (Cᵀ * J * C) * a) * (D * Jᵀ * Dᵀ)).trace := by
      rw [Matrix.trace_mul_comm Dᵀ]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      simp only [hC, hD, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hdet, one_smul]
      rfl

private noncomputable def determinantExtension (k : ℕ) :
    MvPolynomial (Entries (WedgeIndex (k+k) k)) ℝ :=
  let A : Matrix (WedgeIndex (k+k) k) (WedgeIndex (k+k) k) _ := fun i j => X (i, j)
  C (pairingNorm k)⁻¹ * quadraticForm ((pairingMatrix k).map C) A

private theorem eval_determinantExtension {k : ℕ}
    (a : Matrix (WedgeIndex (k+k) k) (WedgeIndex (k+k) k) ℝ) :
    eval (fun ij => a ij.1 ij.2) (determinantExtension k) =
      (pairingNorm k)⁻¹ * quadraticForm (pairingMatrix k) a := by
  let f := eval (fun ij : Entries (WedgeIndex (k+k) k) => a ij.1 ij.2)
  let A : Matrix (WedgeIndex (k+k) k) (WedgeIndex (k+k) k)
      (MvPolynomial (Entries (WedgeIndex (k+k) k)) ℝ) := fun i j => X (i, j)
  let J := (pairingMatrix k).map (C : ℝ →+* MvPolynomial (Entries (WedgeIndex (k+k) k)) ℝ)
  have hA : A.map f = a := by ext i j; exact eval_X (i, j)
  have hJ : J.map f = pairingMatrix k := by ext i j; exact eval_C _
  have htA : Aᵀ.map f = (A.map f)ᵀ := rfl
  have htJ : Jᵀ.map f = (J.map f)ᵀ := rfl
  change f (C (pairingNorm k)⁻¹ * quadraticForm J A) = _
  rw [map_mul, eval_C, quadraticForm, AddMonoidHom.map_trace f, Matrix.map_mul, Matrix.map_mul,
    Matrix.map_mul, htA, hA, htJ, hJ]
  rfl


private theorem lower_mem {k : ℕ} {x : Fin (k+k)} :
    x ∈ (lower k).val ↔ x.val < k := by
  change x ∈ Set.powersetCard.ofFinEmbEquiv (Fin.castAddOrderEmb k) ↔ _
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · intro h
    exact ⟨⟨x.val, h⟩, Fin.ext rfl⟩

private def shifted (k : ℕ) (hk : 1 < k) : WedgeIndex (k+k) k :=
  Set.powersetCard.ofFinEmbEquiv ((Fin.succOrderEmb k).trans
    (Fin.castLEOrderEmb (show k+1 ≤ k+k by omega)))

private theorem shifted_mem {k : ℕ} (hk : 1 < k) {x : Fin (k+k)} :
    x ∈ (shifted k hk).val ↔ 0 < x.val ∧ x.val ≤ k := by
  unfold shifted
  change x ∈ Set.powersetCard.ofFinEmbEquiv _ ↔ _
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    change 0 < i.val + 1 ∧ i.val + 1 ≤ k
    omega
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
    change x.val - 1 + 1 = x.val
    omega

private theorem detExtension_degree (k : ℕ) : (determinantExtension k).totalDegree ≤ 2 := by
  let I := WedgeIndex (k+k) k
  let R := MvPolynomial (Entries I) ℝ
  let A : Matrix I I R := fun i j => X (i, j)
  let J : Matrix I I R := (pairingMatrix k).map C
  have hmul (X Y : Matrix I I R) (a b : ℕ)
      (hX : ∀ i j, (X i j).totalDegree ≤ a) (hY : ∀ i j, (Y i j).totalDegree ≤ b)
      (i j : I) : ((X * Y) i j).totalDegree ≤ a + b := by
    rw [Matrix.mul_apply]
    apply totalDegree_finsetSum_le
    intro l _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hX i l) (hY l j))
  have hA (i j : I) : (A i j).totalDegree ≤ 1 := (totalDegree_X (i,j)).le
  have hJ (i j : I) : (J i j).totalDegree ≤ 0 := (totalDegree_C _).le
  change (C (pairingNorm k)⁻¹ * (Aᵀ * J * A * Jᵀ).trace).totalDegree ≤ 2
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro i _
  exact hmul _ _ 2 0 (hmul _ _ 1 1 (hmul _ _ 1 0 (fun l m => hA m l) hJ) hA)
    (fun l m => hJ m l) i i

private theorem detExtension_invariant (k : ℕ) : Invariant (determinantExtension k) := by
  intro g a
  rw [eval_determinantExtension, eval_determinantExtension, pairingForm_conj]

private theorem detExtension_agrees (k : ℕ) (g : Matrix (Fin (k+k)) (Fin (k+k)) ℝ) :
    eval (fun ij => (compound g : Matrix (WedgeIndex (k+k) k) (WedgeIndex (k+k) k) ℝ) ij.1 ij.2)
      (determinantExtension k) = g.det := by
  rw [eval_determinantExtension, pairing_proportional, mul_comm g.det, ← mul_assoc,
    inv_mul_cancel₀ (pairingNorm_pos k).ne', one_mul]

private theorem detExtension_not_fullyInvariant (k : ℕ) (hk : 1 < k) :
    ¬ FullyInvariant (determinantExtension k) := by
  classical
  let I := WedgeIndex (k+k) k
  let s : I := lower k
  let t : I := upper k
  let u : I := shifted k hk
  have hdis : Disjoint s.val t.val := lower_upper_disjoint k
  have hself (v : I) : ¬ Disjoint v.val v.val := by
    intro h
    have he := (Finset.disjoint_self_iff_empty _).mp h
    have hv : v.val.card = k := v.prop
    rw [he, Finset.card_empty] at hv
    omega
  have hst : s ≠ t := fun h => hself s (h ▸ hdis)
  have hsu : s ≠ u := by
    let x : Fin (k+k) := ⟨k, by omega⟩
    have hx : x ∈ u.val := (shifted_mem hk).mpr ⟨show 0 < k by omega, le_rfl⟩
    intro h
    have hs : x ∈ s.val := h ▸ hx
    exact (Nat.lt_irrefl k) (lower_mem.mp hs)
  have hOverlap : ¬ Disjoint s.val u.val := by
    intro h
    let x : Fin (k+k) := ⟨1, by omega⟩
    exact Finset.disjoint_left.mp h (lower_mem (x := x) |>.mpr hk)
      ((shifted_mem hk (x := x)).mpr ⟨show (0 : ℕ) < 1 by decide, hk.le⟩)
  let σ := Equiv.swap t u
  let G : Matrix.GeneralLinearGroup I ℝ :=
    ⟨σ.permMatrix ℝ, σ⁻¹.permMatrix ℝ,
      by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
      by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
  let a : Matrix I I ℝ := Matrix.single s s 1 + Matrix.single t t 1
  let b : Matrix I I ℝ := Matrix.single s s 1 + Matrix.single u u 1
  have hconj : (↑G : Matrix I I ℝ) * a * (↑(G⁻¹) : Matrix I I ℝ) = b := by
    change σ.permMatrix ℝ * a * σ⁻¹.permMatrix ℝ = b
    simp only [a, b, Matrix.mul_add, Matrix.add_mul, perm_conj_single]
    simp [σ, Equiv.swap_apply_of_ne_of_ne hst hsu]
  change ¬ FullyInvariant (determinantExtension k)
  intro h
  have he := h G a
  change eval (fun ij => ((↑G : Matrix I I ℝ) * a * (↑(G⁻¹) : Matrix I I ℝ)) ij.1 ij.2)
    (determinantExtension k) = eval (fun ij => a ij.1 ij.2) (determinantExtension k) at he
  rw [hconj, eval_determinantExtension, eval_determinantExtension] at he
  have hb : quadraticForm (pairingMatrix k) b = 0 := by
    unfold b
    rw [quadraticForm_two _ s u, pairingMatrix_zero_of_overlap (hself s),
      pairingMatrix_zero_of_overlap (hself u), pairingMatrix_zero_of_overlap hOverlap,
      pairingMatrix_zero_of_overlap (fun ho => hOverlap ho.symm)]
    norm_num
  have ha : 0 < quadraticForm (pairingMatrix k) a := by
    unfold a
    rw [quadraticForm_two _ s t]
    have hp := sq_pos_of_ne_zero (pairingMatrix_ne_zero_of_disjoint hdis)
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) hp)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hb, mul_zero] at he
  exact (mul_pos (inv_pos.mpr (pairingNorm_pos k)) ha).ne' he.symm

end OMA.S_mo_311151

open OMA.S_mo_311151 in
theorem OMA.solution : type_of% @OMA.S_mo_311151.main := by
  constructor
  · intro n k d _ _ p hp
    exact classify_finite (n := n) (k := k) (d := d) p hp
  · exact ⟨extra_invariant, fun k hk => ⟨determinantExtension k, detExtension_degree k,
      detExtension_invariant k, detExtension_not_fullyInvariant k hk, detExtension_agrees k⟩⟩

