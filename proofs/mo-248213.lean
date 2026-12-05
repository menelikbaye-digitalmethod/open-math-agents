import OMAStatements.S_mo_248213
import Mathlib

/-
The claim is true, and the proof below is a direct reduction argument (the page has no answer;
the two comments only sketch a route through root subgroups and a citation).

Write `S(a, b, c, d)`, `Hm(l, m)` and `W` for the three kinds of matrices of the question
(`gS`, `gH`, `gW`), and let `H` be the subgroup of `Sp(4; ℤ)` they generate. All computations are
done with `4 × 4` integer matrices; `InH M` says that `M` is symplectic and that the element of
`Sp(4; ℤ)` it defines lies in `H`.

0. Bridge to Mathlib (`J_eq`, `mem_iff`, `mem_iff'`). Cutting a `4 × 4` matrix into blocks
   (`toBlock`) is multiplicative and injective, and Mathlib's `J` is `toBlock J4`. Hence
   `toBlock M` is in Mathlib's symplectic group iff `M * J4 * Mᵀ = J4` iff `Mᵀ * J4 * M = J4`.
   The three kinds of matrices are symplectic (`isSp_gS`, `isSp_gH`, `isSp_gW`), so they are
   `InH`, and `InH` is closed under products (`inH_mul`).

1. `H` moves every integer vector to a multiple of the first basis vector (`red_all`). The three
   matrices act on a column `(x0, x1, x2, x3)` by
     `S(a, b, c, d)`:  `(a x0 + b x2, x1, c x0 + d x2, x3)`,
     `Hm(l, m)`:       `(x0 + m x3, l x0 + x1 + m x2, x2 - l x3, x3)`,
     `W`:              `(x1, x0, x3, x2)`.
   By Bezout (`bez`) there is a matrix in `SL(2; ℤ)` whose second row kills `(x0, x2)`; applying
   the corresponding `S` makes the third coordinate zero. Applying `W`, then such an `S` for the
   pair `(x1, x3)`, gives a vector `(p, q, 0, 0)`. On such vectors `Hm(l, 0) * W` acts by
   `(p, q, 0, 0) ↦ (q, p + l q, 0, 0)`, so with `l = -(p / q)` it is one step of the Euclidean
   algorithm `(p, q) ↦ (q, p mod q)`. Induction on `|q|` (`red_euclid`) ends at `(g, 0, 0, 0)`.

2. Let `M` be symplectic. Applying step 1 to the first column of `M` gives `h` in `H` such that
   `N = h * M` has first column `(g, 0, 0, 0)` (`col_eq`). The entry `(1, 3)` of the identity
   `Nᵀ * J4 * N = J4` reads `g * N 2 2 = 1`, so `g = 1` or `g = -1` (`corner_unit`). If `g = -1`,
   multiply on the left by `S(-1, 0, 0, -1)` (`neg_fix`). So we may assume that the first column
   of `N` is the first basis vector (`reduce_col`).

3. A symplectic matrix `N` whose first column is the first basis vector lies in `H`
   (`stab_inH`). The entries `(1, 2)`, `(1, 3)`, `(1, 4)` of `Nᵀ * J4 * N = J4` say that the
   third row of `N` is `(0, 0, 1, 0)`. The entry `(2, 4)` says `N 1 1 * N 3 3 - N 1 3 * N 3 1 = 1`,
   and the entries `(2, 3)` and `(4, 3)` express `N 0 1` and `N 0 3` through the other entries.
   With these relations one checks entry by entry that
     `N = S(1, N 0 2, 0, 1) * W * Hm(-(N 3 2), N 1 2) * S(N 1 1, N 1 3, N 3 1, N 3 3) * W`,
   a product of matrices of the three kinds. (Indices inside `N i j` start at 0.)

4. Conclusion (`key`): for `g` in `Sp(4; ℤ)` with matrix `M`, steps 2 and 3 give `h` in `H` with
   `h * M` in `H`, hence `g = h⁻¹ * (h * g)` is in `H`. So `H` is the whole group.
-/

namespace OMA.P_mo_248213

open OMA.S_mo_248213
open scoped Matrix

/-- Integer `4 × 4` matrices. -/
abbrev M4 : Type := Matrix (Fin 4) (Fin 4) ℤ

/-- The symplectic group `Sp(4; ℤ)` of Mathlib. -/
abbrev G : Type := Matrix.symplecticGroup (Fin 2) ℤ

/-- Mathlib's matrix `J` written as a `4 × 4` matrix. -/
def J4 : M4 := !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- The symplectic condition for a `4 × 4` matrix. -/
def IsSp (M : M4) : Prop := M * J4 * Mᵀ = J4

theorem J_eq : Matrix.J (Fin 2) ℤ = toBlock J4 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.J, toBlock, J4, finSumFinEquiv]

theorem toBlock_mul (M N : M4) : toBlock (M * N) = toBlock M * toBlock N := by
  unfold toBlock
  rw [Matrix.submatrix_mul_equiv]

theorem toBlock_inj {M N : M4} (h : toBlock M = toBlock N) : M = N := by
  ext i j
  have := congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  simpa [toBlock] using this

theorem toBlock_transpose (M : M4) : (toBlock M)ᵀ = toBlock Mᵀ := rfl

theorem mem_iff (M : M4) : toBlock M ∈ Matrix.symplecticGroup (Fin 2) ℤ ↔ IsSp M := by
  rw [SymplecticGroup.mem_iff, J_eq, toBlock_transpose, ← toBlock_mul, ← toBlock_mul]
  exact ⟨fun h => toBlock_inj h, fun h => congrArg toBlock h⟩

theorem mem_iff' (M : M4) :
    toBlock M ∈ Matrix.symplecticGroup (Fin 2) ℤ ↔ Mᵀ * J4 * M = J4 := by
  rw [SymplecticGroup.mem_iff', J_eq, toBlock_transpose, ← toBlock_mul, ← toBlock_mul]
  exact ⟨fun h => toBlock_inj h, fun h => congrArg toBlock h⟩

theorem isSp_gS (a b c d : ℤ) (h : a * d - b * c = 1) : IsSp (gS a b c d) := by
  unfold IsSp gS J4
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> linarith

theorem isSp_gH (l m : ℤ) : IsSp (gH l m) := by
  unfold IsSp gH J4
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem isSp_gW : IsSp gW := by
  unfold IsSp gW J4
  decide

/-- The subgroup generated by the matrices of the question. -/
def H : Subgroup G :=
  Subgroup.closure
    {g : Matrix.symplecticGroup (Fin 2) ℤ |
      ∃ M : Matrix (Fin 4) (Fin 4) ℤ,
        IsGen M ∧ (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) = toBlock M}

/-- `M` is symplectic and, seen as an element of `Sp(4; ℤ)`, lies in `H`. -/
def InH (M : M4) : Prop :=
  ∃ h : toBlock M ∈ Matrix.symplecticGroup (Fin 2) ℤ, (⟨toBlock M, h⟩ : G) ∈ H

theorem inH_mul {M N : M4} (hM : InH M) (hN : InH N) : InH (M * N) := by
  obtain ⟨h1, h1'⟩ := hM
  obtain ⟨h2, h2'⟩ := hN
  have hmem : toBlock (M * N) ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
    rw [toBlock_mul]; exact mul_mem h1 h2
  refine ⟨hmem, ?_⟩
  have : (⟨toBlock (M * N), hmem⟩ : G) = ⟨toBlock M, h1⟩ * ⟨toBlock N, h2⟩ :=
    Subtype.ext (toBlock_mul M N)
  rw [this]
  exact H.mul_mem h1' h2'

theorem inH_of_isGen {M : M4} (hg : IsGen M) (hs : IsSp M) : InH M :=
  ⟨(mem_iff M).2 hs, Subgroup.subset_closure ⟨M, hg, rfl⟩⟩

theorem inH_gS (a b c d : ℤ) (h : a * d - b * c = 1) : InH (gS a b c d) :=
  inH_of_isGen (Or.inl ⟨a, b, c, d, h, rfl⟩) (isSp_gS a b c d h)

theorem inH_gH (l m : ℤ) : InH (gH l m) :=
  inH_of_isGen (Or.inr (Or.inl ⟨l, m, rfl⟩)) (isSp_gH l m)

theorem inH_gW : InH gW :=
  inH_of_isGen (Or.inr (Or.inr rfl)) isSp_gW

theorem gS_one : gS 1 0 0 1 = 1 := by
  unfold gS
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem inH_one : InH (1 : M4) := by
  rw [← gS_one]; exact inH_gS 1 0 0 1 (by norm_num)

theorem mulVec_gS (a b c d x0 x1 x2 x3 : ℤ) :
    (gS a b c d).mulVec ![x0, x1, x2, x3] = ![a * x0 + b * x2, x1, c * x0 + d * x2, x3] := by
  ext i
  fin_cases i <;> simp [gS, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem mulVec_gH (l m x0 x1 x2 x3 : ℤ) :
    (gH l m).mulVec ![x0, x1, x2, x3] =
      ![x0 + m * x3, l * x0 + x1 + m * x2, x2 - l * x3, x3] := by
  ext i
  fin_cases i <;> simp [gH, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem mulVec_gW (x0 x1 x2 x3 : ℤ) : gW.mulVec ![x0, x1, x2, x3] = ![x1, x0, x3, x2] := by
  ext i
  fin_cases i <;> simp [gW, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The vector `v` can be moved to a multiple of the first basis vector by an element of `H`. -/
def Red (v : Fin 4 → ℤ) : Prop :=
  ∃ h : M4, InH h ∧ ∃ g : ℤ, h.mulVec v = ![g, 0, 0, 0]

theorem red_step {v : Fin 4 → ℤ} {h : M4} (hh : InH h) (hr : Red (h.mulVec v)) : Red v := by
  obtain ⟨h', hh', g, hg⟩ := hr
  exact ⟨h' * h, inH_mul hh' hh, g, by rw [← Matrix.mulVec_mulVec]; exact hg⟩

theorem red_base (p : ℤ) : Red ![p, 0, 0, 0] :=
  ⟨1, inH_one, p, by simp⟩

theorem red_euclid : ∀ (n : ℕ) (p q : ℤ), q.natAbs ≤ n → Red ![p, q, 0, 0] := by
  intro n
  induction n with
  | zero =>
    intro p q hq
    have hq0 : q = 0 := by omega
    subst hq0
    exact red_base p
  | succ n ih =>
    intro p q hq
    by_cases hq0 : q = 0
    · subst hq0; exact red_base p
    · apply red_step inH_gW
      rw [mulVec_gW]
      apply red_step (inH_gH (-(p / q)) 0)
      rw [mulVec_gH]
      have hv : ![q + 0 * 0, -(p / q) * q + p + 0 * 0, 0 - -(p / q) * 0, 0]
          = ![q, p % q, 0, 0] := by
        have : -(p / q) * q + p + 0 * 0 = p % q := by
          rw [Int.emod_def]; ring
        rw [this]; simp
      rw [hv]
      apply ih
      have h1 : 0 ≤ p % q := Int.emod_nonneg p hq0
      have h2 : p % q < |q| := Int.emod_lt_abs p hq0
      rw [Int.abs_eq_natAbs] at h2
      omega

theorem bez (x y : ℤ) : ∃ a b c d : ℤ, a * d - b * c = 1 ∧ c * x + d * y = 0 := by
  by_cases h : x = 0 ∧ y = 0
  · exact ⟨1, 0, 0, 1, by norm_num, by simp [h.1, h.2]⟩
  · have hg : 0 < Int.gcd x y := by
      apply Nat.pos_of_ne_zero
      intro h0
      exact h (Int.gcd_eq_zero_iff.1 h0)
    obtain ⟨x', y', hco, hx, hy⟩ := Int.exists_gcd_one hg
    obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.2 hco
    exact ⟨a, b, -y', x', by linear_combination hab,
      by linear_combination (-y') * hx + x' * hy⟩

theorem red_all (x0 x1 x2 x3 : ℤ) : Red ![x0, x1, x2, x3] := by
  obtain ⟨a, b, c, d, hdet, hc⟩ := bez x0 x2
  obtain ⟨a', b', c', d', hdet', hc'⟩ := bez x1 x3
  apply red_step (inH_gS a b c d hdet)
  rw [mulVec_gS, hc]
  apply red_step inH_gW
  rw [mulVec_gW]
  apply red_step (inH_gS a' b' c' d' hdet')
  rw [mulVec_gS, hc']
  exact red_euclid _ _ _ le_rfl

theorem isSp_of_inH {M : M4} (h : InH M) : IsSp M := by
  obtain ⟨h1, -⟩ := h
  exact (mem_iff M).1 h1

theorem isSp_mul {M N : M4} (hM : IsSp M) (hN : IsSp N) : IsSp (M * N) := by
  rw [← mem_iff] at *
  rw [toBlock_mul]
  exact mul_mem hM hN

theorem col_eq (h M : M4) (g : ℤ)
    (hg : h.mulVec ![M 0 0, M 1 0, M 2 0, M 3 0] = ![g, 0, 0, 0]) :
    (h * M) 0 0 = g ∧ (h * M) 1 0 = 0 ∧ (h * M) 2 0 = 0 ∧ (h * M) 3 0 = 0 := by
  have e0 := congrFun hg 0
  have e1 := congrFun hg 1
  have e2 := congrFun hg 2
  have e3 := congrFun hg 3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
  simp [Matrix.mul_apply, Fin.sum_univ_four]
  exact ⟨e0, e1, e2, e3⟩

theorem stab_inH (N : M4) (hN : IsSp N) (h00 : N 0 0 = 1) (h10 : N 1 0 = 0) (h20 : N 2 0 = 0)
    (h30 : N 3 0 = 0) : InH N := by
  have hc := (mem_iff' N).1 ((mem_iff N).2 hN)
  have e01 := congrFun (congrFun hc 0) 1
  have e02 := congrFun (congrFun hc 0) 2
  have e03 := congrFun (congrFun hc 0) 3
  have e13 := congrFun (congrFun hc 1) 3
  have e12 := congrFun (congrFun hc 1) 2
  have e32 := congrFun (congrFun hc 3) 2
  simp [Matrix.mul_apply, Fin.sum_univ_four, J4, h00, h10, h20, h30] at e01 e02 e03 e13 e12 e32
  rw [e01, e03] at e13
  rw [e01, e02] at e12
  rw [e03, e02] at e32
  have hdet : N 1 1 * N 3 3 - N 1 3 * N 3 1 = 1 := by linarith
  have hfact : N = gS 1 (N 0 2) 0 1 * gW * gH (-(N 3 2)) (N 1 2) *
      gS (N 1 1) (N 1 3) (N 3 1) (N 3 3) * gW := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, gS, gH, gW, h00, h10, h20, h30, e01, e02, e03] <;>
      linarith
  rw [hfact]
  exact inH_mul (inH_mul (inH_mul (inH_mul (inH_gS _ _ _ _ (by ring)) inH_gW) (inH_gH _ _))
    (inH_gS _ _ _ _ hdet)) inH_gW

theorem corner_unit (N : M4) (hN : IsSp N) (g : ℤ) (h00 : N 0 0 = g) (h10 : N 1 0 = 0)
    (h20 : N 2 0 = 0) (h30 : N 3 0 = 0) : g = 1 ∨ g = -1 := by
  have hc := (mem_iff' N).1 ((mem_iff N).2 hN)
  have e02 := congrFun (congrFun hc 0) 2
  simp [Matrix.mul_apply, Fin.sum_univ_four, J4, h00, h10, h20, h30] at e02
  exact Int.eq_one_or_neg_one_of_mul_eq_one e02

theorem neg_fix (N : M4) (h00 : N 0 0 = -1) (h10 : N 1 0 = 0) (h20 : N 2 0 = 0)
    (h30 : N 3 0 = 0) :
    (gS (-1) 0 0 (-1) * N) 0 0 = 1 ∧ (gS (-1) 0 0 (-1) * N) 1 0 = 0 ∧
      (gS (-1) 0 0 (-1) * N) 2 0 = 0 ∧ (gS (-1) 0 0 (-1) * N) 3 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, gS, h00, h10, h20, h30]

theorem reduce_col (M : M4) (hM : IsSp M) :
    ∃ h : M4, InH h ∧ (h * M) 0 0 = 1 ∧ (h * M) 1 0 = 0 ∧ (h * M) 2 0 = 0 ∧ (h * M) 3 0 = 0 := by
  obtain ⟨h, hh, g, hg⟩ := red_all (M 0 0) (M 1 0) (M 2 0) (M 3 0)
  obtain ⟨h00, h10, h20, h30⟩ := col_eq h M g hg
  have hN : IsSp (h * M) := isSp_mul (isSp_of_inH hh) hM
  rcases corner_unit (h * M) hN g h00 h10 h20 h30 with hg1 | hg1
  · rw [hg1] at h00
    exact ⟨h, hh, h00, h10, h20, h30⟩
  · rw [hg1] at h00
    refine ⟨gS (-1) 0 0 (-1) * h, inH_mul (inH_gS _ _ _ _ (by norm_num)) hh, ?_⟩
    rw [Matrix.mul_assoc]
    exact neg_fix (h * M) h00 h10 h20 h30

theorem key (g : G) : g ∈ H := by
  obtain ⟨M, hMg⟩ : ∃ M : M4, toBlock M = (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) := by
    refine ⟨(g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).submatrix
      (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm, ?_⟩
    ext i j
    simp [toBlock]
  have hmemM : toBlock M ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
    rw [hMg]; exact g.2
  have hM : IsSp M := (mem_iff M).1 hmemM
  obtain ⟨h, hh, h00, h10, h20, h30⟩ := reduce_col M hM
  have hN : IsSp (h * M) := isSp_mul (isSp_of_inH hh) hM
  obtain ⟨hNmem, hNH⟩ := stab_inH (h * M) hN h00 h10 h20 h30
  obtain ⟨hmem, hH⟩ := hh
  have hprod : (⟨toBlock (h * M), hNmem⟩ : G) = ⟨toBlock h, hmem⟩ * g := by
    apply Subtype.ext
    show toBlock (h * M) = toBlock h * (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
    rw [toBlock_mul, hMg]
  have hg : g = (⟨toBlock h, hmem⟩ : G)⁻¹ * ⟨toBlock (h * M), hNmem⟩ := by
    rw [hprod]; group
  rw [hg]
  exact H.mul_mem (H.inv_mem hH) hNH

end OMA.P_mo_248213

open OMA.S_mo_248213 OMA.P_mo_248213 in
theorem OMA.solution : type_of% @OMA.S_mo_248213.main := by
  rw [Subgroup.eq_top_iff']
  intro g
  exact key g
