import OMAStatements.S_mo_514613

/-!
# The prime-difference matrix on its two reversal subspaces

Credit: @Abomination81. The MathOverflow question and OEIS A228638 attribute the unsolved
nonsingularity conjecture to Zhi-Wei Sun. The previous desk investigators noted the reversal
symmetry. We use the classical centrosymmetric decomposition of A. Cantoni and P. Butler,
“Eigenvalues and eigenvectors of symmetric centrosymmetric matrices”, Linear Algebra and
its Applications 13 (1976), 275–288, doi:10.1016/0024-3795(76)90101-4.

The symmetric system has one row and one unknown per reversal orbit. The skew-symmetric
system has one row and one unknown per two-element orbit. In odd order the central coordinate
belongs only to the first system. Both systems are defined directly on the left-half indices.
-/

namespace OMA.R_mo_514613_R1

open OMA.S_mo_514613 Matrix

/-- The symmetric system uses one coordinate per reversal orbit, including any center. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ v : {i : Fin n // i ≤ i.rev} → ℚ,
  let full (j : Fin n) : ℚ := if h : j ≤ j.rev then v ⟨j,h⟩ else v ⟨j.rev, by simpa using (le_of_not_ge h)⟩
  (∀ i : {i : Fin n // i ≤ i.rev}, ∑ j : Fin n, A n i.val j * full j = 0) → v = 0

/-- The skew-symmetric system uses one coordinate per two-element reversal orbit. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ v : {i : Fin n // i < i.rev} → ℚ,
  let full (j : Fin n) : ℚ := if h : j < j.rev then v ⟨j,h⟩
    else if h' : j.rev < j then -v ⟨j.rev, by simpa using h'⟩ else 0
  (∀ i : {i : Fin n // i < i.rev}, ∑ j : Fin n, A n i.val j * full j = 0) → v = 0

private theorem reflection {n : ℕ} (i j : Fin n) : A n i j.rev = A n i.rev j := by
  have h : ((i.val : ℤ) - j.rev.val) = -((i.rev.val : ℤ) - j.val) := by
    change (i.val : ℤ) - ((n - (j.val + 1) : ℕ) : ℤ) = -(((n - (i.val + 1) : ℕ) : ℤ) - j.val)
    omega
  change (if (((i.val : ℤ) - j.rev.val).natAbs).Prime then (1 : ℚ) else 0) =
    (if (((i.rev.val : ℤ) - j.val).natAbs).Prime then 1 else 0)
  rw [h, Int.natAbs_neg]

private theorem reflect_kernel {n : ℕ} {x : Fin n → ℚ} (hx : A n *ᵥ x = 0) :
    A n *ᵥ (fun j => x j.rev) = 0 := by
  funext i
  change (∑ j : Fin n, A n i j * x j.rev) = 0
  calc
    _ = ∑ j : Fin n, A n i j.rev * x j := by
      simpa only [Fin.revPerm_apply, Fin.rev_rev] using
        (Equiv.sum_comp Fin.revPerm (fun j : Fin n => A n i j.rev * x j))
    _ = ∑ j : Fin n, A n i.rev j * x j := by simp_rw [reflection]
    _ = 0 := congrFun hx i.rev

theorem main : H1 → H2 → type_of% @OMA.S_mo_514613.main := by
  intro hs ha n hn hdet
  let SymIndex := {i : Fin n // i ≤ i.rev}
  let SkewIndex := {i : Fin n // i < i.rev}
  let symExtension (v : SymIndex → ℚ) (j : Fin n) : ℚ := if h : j ≤ j.rev then v ⟨j,h⟩ else v ⟨j.rev, by simpa using (le_of_not_ge h)⟩
  let skewExtension (v : SkewIndex → ℚ) (j : Fin n) : ℚ := if h : j < j.rev then v ⟨j,h⟩
    else if h' : j.rev < j then -v ⟨j.rev, by simpa using h'⟩ else 0
  have extend_sym (x : Fin n → ℚ) (h : ∀ i, x i.rev = x i) :
      symExtension (fun i : SymIndex => x i.val) = x := by
    funext j
    dsimp [symExtension]
    split <;> simp [h]

  have extend_skew (x : Fin n → ℚ) (h : ∀ i, x i.rev = -x i) :
      skewExtension (fun i : SkewIndex => x i.val) = x := by
    funext j
    dsimp [skewExtension]
    split
    · rfl
    · rename_i hle
      split
      · simp [h]
      · rename_i hge
        have eq : j.rev = j := le_antisymm (le_of_not_gt hle) (le_of_not_gt hge)
        have hh := h j
        rw [eq] at hh
        linarith

  obtain ⟨x, hx, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let y : Fin n → ℚ := fun i => x i.rev
  have hy : A n *ᵥ y = 0 := reflect_kernel hker
  let u : Fin n → ℚ := x + y
  let v : Fin n → ℚ := x - y
  have hus : symExtension (fun i : SymIndex => u i.val) = u :=
    extend_sym u (fun i => by simp [u, y, add_comm])
  have hva : skewExtension (fun i : SkewIndex => v i.val) = v :=
    extend_skew v (fun i => by simp [v, y, neg_sub])
  have hu : A n *ᵥ u = 0 := by simp [u, Matrix.mulVec_add, hker, hy]
  have hv : A n *ᵥ v = 0 := by simp [v, Matrix.mulVec_sub, hker, hy]
  have hsz := hs n hn (fun i : SymIndex => u i.val) (fun i => by
    change (∑ j : Fin n, A n i.val j * symExtension (fun t : SymIndex => u t.val) j) = 0
    rw [hus]
    exact congrFun hu i.val)
  have haz := ha n hn (fun i : SkewIndex => v i.val) (fun i => by
    change (∑ j : Fin n, A n i.val j * skewExtension (fun t : SkewIndex => v t.val) j) = 0
    rw [hva]
    exact congrFun hv i.val)
  have uz : u = 0 := by
    rw [← hus, hsz]; funext j; dsimp [symExtension]; split <;> rfl
  have vz : v = 0 := by
    rw [← hva, haz]; funext j; dsimp [skewExtension]; split <;> simp
  apply hx
  funext j
  have he : x j + x j.rev = 0 := congrFun uz j
  have ho : x j - x j.rev = 0 := congrFun vz j
  change x j = 0
  linarith

end OMA.R_mo_514613_R1
