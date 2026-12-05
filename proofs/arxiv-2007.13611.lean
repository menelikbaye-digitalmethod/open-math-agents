import OMAStatements.S_arxiv_2007_13611

/-! Counterexample from the bipartite base family of Heysse, Lorenzen and Reinhart (Defective
eigenvalues of the non-backtracking matrix, arXiv 2407.12106, Electron. J. Linear Algebra 2025):
`K_{4,4}` with one extra node joined to all eight nodes. It is connected with minimum degree `5`,
so its `1`-shell is empty, but its non-backtracking matrix `B` has a Jordan block for the
eigenvalue `-2`. With `w` equal to `-1` on arcs leaving the first side, `1` on arcs leaving the
second side and `0` on arcs leaving the apex, `(B + 2)^2 w = 0` while `(B + 2) w ≠ 0`. A
diagonalizable matrix has no such vector. -/

namespace OMA.P_arxiv_2007_13611

open OMA.S_arxiv_2007_13611 Matrix

/-- The relation of `K_{4,4}` plus an apex `8`; the sides are `{0,1,2,3}` and `{4,5,6,7}`. -/
def rel (u v : Fin 9) : Prop := u ≠ v ∧ (u = 8 ∨ v = 8 ∨ (u.val < 4 ↔ ¬ v.val < 4))

instance : DecidableRel rel := fun u v => by unfold rel; infer_instance

/-- `K_{4,4}` plus an apex. -/
def G9 : SimpleGraph (Fin 9) where
  Adj := rel
  symm := ⟨fun u v h => by unfold rel at *; omega⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance : DecidableRel G9.Adj := fun u v => inferInstanceAs (Decidable (rel u v))

lemma G9_connected : G9.Connected := by
  have h8 : ∀ u : Fin 9, G9.Reachable u 8 := by
    intro u
    by_cases hu : u = 8
    · subst hu; rfl
    · exact SimpleGraph.Adj.reachable (show rel u 8 from ⟨hu, Or.inr (Or.inl rfl)⟩)
  exact ⟨fun u v => (h8 u).trans (h8 v).symm⟩

lemma G9_shell : EmptyOneShell G9 := by
  intro v
  refine ⟨Finset.univ, Finset.mem_univ v, ?_⟩
  decide +kernel

/-- The non-backtracking matrix over `ℤ`. -/
def Bz : Matrix (Arc G9) (Arc G9) ℤ :=
  fun a b => if a.1.2 = b.1.1 ∧ b.1.2 ≠ a.1.1 then 1 else 0

/-- `B + 2` over `ℤ`. -/
def Nz : Matrix (Arc G9) (Arc G9) ℤ := Bz + diagonal (fun _ => 2)

/-- The generalized eigenvector. -/
def w : Arc G9 → ℤ := fun a => if a.1.1 = 8 then 0 else if a.1.1.val < 4 then -1 else 1

lemma Nz_sq : Nz *ᵥ (Nz *ᵥ w) = 0 := by
  funext a
  revert a
  decide +kernel

lemma Nz_ne : Nz *ᵥ w ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨((0 : Fin 9), (4 : Fin 9)), by decide⟩
  revert h0
  decide +kernel

lemma nb_eq : nbMatrix G9 + diagonal (fun _ => (2 : ℂ)) = Nz.map (Int.castRingHom ℂ) := by
  ext a b
  simp only [nbMatrix, Nz, Bz, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> norm_num

lemma key {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (c : ℂ)
    (hM : IsDiagonalizable M) (x : ι → ℂ)
    (h : (M + diagonal (fun _ => c)) *ᵥ ((M + diagonal (fun _ => c)) *ᵥ x) = 0) :
    (M + diagonal (fun _ => c)) *ᵥ x = 0 := by
  obtain ⟨P, d, hP, rfl⟩ := hM
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  set E : Matrix ι ι ℂ := diagonal (fun i => d i + c) with hE
  have hN : P * diagonal d * P⁻¹ + diagonal (fun _ => c) = P * E * P⁻¹ := by
    have hc : diagonal (fun _ : ι => c) = P * diagonal (fun _ => c) * P⁻¹ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, mul_one, h2]
    rw [hc, hE, ← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul]
  rw [hN] at h ⊢
  set z := P⁻¹ *ᵥ x with hz
  have h' : E *ᵥ (E *ᵥ z) = 0 := by
    have := congrArg (fun y => P⁻¹ *ᵥ y) h
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
    rw [hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    convert this using 2
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.mul_assoc E P⁻¹ P, h1, Matrix.mul_one]
  have hEz : E *ᵥ z = 0 := by
    funext i
    have hi := congrFun h' i
    simp only [hE, Matrix.mulVec_diagonal, Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with h0 | h0
    · rw [h0, zero_mul]
    · exact h0
  have : (P * E * P⁻¹) *ᵥ x = P *ᵥ (E *ᵥ z) := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [this, hEz, Matrix.mulVec_zero]

lemma castv (v : Arc G9 → ℤ) :
    (Nz.map (Int.castRingHom ℂ)) *ᵥ (fun a => ((v a : ℤ) : ℂ)) =
      fun a => (((Nz *ᵥ v) a : ℤ) : ℂ) := by
  funext b
  exact (RingHom.map_mulVec (Int.castRingHom ℂ) Nz v b).symm

lemma not_diag : ¬ IsDiagonalizable (nbMatrix G9) := by
  intro hD
  have hc := key (nbMatrix G9) 2 hD (fun a => ((w a : ℤ) : ℂ)) (by
    rw [nb_eq, castv, castv, Nz_sq]
    funext a
    simp)
  rw [nb_eq, castv] at hc
  apply Nz_ne
  funext a
  have := congrFun hc a
  simp only [Pi.zero_apply] at this ⊢
  exact_mod_cast this

end OMA.P_arxiv_2007_13611

open OMA.P_arxiv_2007_13611 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_13611.main) := by
  intro h
  exact not_diag ((h 9 G9 (by norm_num) G9_connected).mpr G9_shell)
