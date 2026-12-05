import OMAStatements.S_mo_445167

/-!
# Deciding independent lattice column selection
Credit: @lozeio
The vector obtained by adding a Smith basis preserves all common divisors of the
submodule's coordinates. Successive applications specialize the blocks of an integer
multilinear form without losing its content. This makes the gcd test both necessary
and sufficient, including in dimension zero and for empty generator lists.
-/

namespace LatticeTransversals

private theorem common_vector {ι : Type*} [Fintype ι] (N : Submodule ℤ (ι → ℤ)) :
    ∃ w : N, ∀ g : ℤ, (∀ i, g ∣ w.val i) ↔ (∀ y : N, ∀ i, g ∣ y.val i) := by
  classical
  obtain ⟨r, b⟩ := N.smithNormalForm (Pi.basisFun ℤ ι)
  let w : N := ∑ j, (1 : ℤ) • b.bN j
  have hw (j : Fin r) : b.bN.repr w j = 1 :=
    congrFun (b.bN.repr_sum_self (fun _ => (1 : ℤ))) j
  refine ⟨w, fun g => ⟨?_, fun h => h w⟩⟩
  intro h
  choose c hc using h
  have hscale : (w : ι → ℤ) = g • c := funext hc
  have hdiag (j : Fin r) : g ∣ b.a j := by
    have he := b.repr_apply_embedding_eq_repr_smul w (i := j)
    rw [hscale, map_smul, map_smul] at he
    exact ⟨(b.bM.repr c) (b.f j), by simpa [Finsupp.smul_apply, hw] using he.symm⟩
  intro y i
  have he := congrArg (fun z : N => (z : ι → ℤ) i) (b.bN.sum_repr y)
  rw [← he]
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.dvd_sum
  intro j _
  rw [b.snf j]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hdiag j) _) _

private theorem choose_row {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → κ → ℤ) :
    ∃ x : ι → ℤ, ∀ g : ℤ, (∀ k, g ∣ ∑ i, x i * a i k) ↔ (∀ i k, g ∣ a i k) := by
  classical
  let L := Fintype.linearCombination ℤ a
  obtain ⟨w, hw⟩ := common_vector (LinearMap.range L)
  obtain ⟨x, hx⟩ := w.property
  have hval (k) : w.val k = ∑ i, x i * a i k := by
    rw [← hx]
    simp [L, Fintype.linearCombination_apply, Finset.sum_apply]
  refine ⟨x, fun g => ⟨?_, ?_⟩⟩
  · intro h i k
    have hi : a i ∈ LinearMap.range L :=
      ⟨Pi.single i 1, by simp [L]⟩
    exact (hw g).mp (fun k => (hval k).symm ▸ h k) ⟨a i, hi⟩ k
  · intro h k
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i k) _

private def tensorEval {n m : ℕ} (a : (Fin n → Fin m) → ℤ)
    (x : Fin n → Fin m → ℤ) : ℤ :=
  ∑ s : Fin n → Fin m, (∏ i, x i (s i)) * a s

private theorem tensorEval_cons {n m : ℕ} (a : (Fin (n+1) → Fin m) → ℤ)
    (u : Fin m → ℤ) (v : Fin n → Fin m → ℤ) :
    tensorEval a (Fin.cons u v) =
      tensorEval (fun s => ∑ j, u j * a (Fin.cons j s)) v := by
  classical
  unfold tensorEval
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin m)).sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (∏ i, (Fin.cons u v : Fin (n+1) → Fin m → ℤ) i ((Fin.cons j s : Fin (n+1) → Fin m) i)) *
    a (Fin.cons j s) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private theorem tensor_attains {m : ℕ} (n : ℕ) (a : (Fin n → Fin m) → ℤ) :
    ∃ x, ∀ g : ℤ, g ∣ tensorEval a x ↔ ∀ s, g ∣ a s := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun g => ?_⟩
    simp [tensorEval, Unique.forall_iff]
  | succ n ih =>
    obtain ⟨u, hu⟩ := choose_row (fun j (s : Fin n → Fin m) => a (Fin.cons j s))
    obtain ⟨v, hv⟩ := ih (fun s => ∑ j, u j * a (Fin.cons j s))
    refine ⟨Fin.cons u v, fun g => ?_⟩
    rw [tensorEval_cons, hv, hu]
    exact ⟨fun h s => Fin.cons_self_tail s ▸ h (s 0) (Fin.tail s), fun h j s => h _⟩

open OMA.S_mo_445167

/-- Expand the determinant in the independently varying coefficient vector of each row. -/
private theorem det_expansion {d m : ℕ} (A : Generators d m) (x : Fin d → Fin m → ℤ) :
    Matrix.det (Matrix.of fun i => ∑ j, x i j • A i j) =
      tensorEval (fun s => Matrix.det (Matrix.of fun i => A i (s i))) x := by
  classical
  let F := (Matrix.detRowAlternating (n := Fin d) (R := ℤ)).toMultilinearMap
  change F (fun i => ∑ j, x i j • A i j) = _
  rw [F.map_sum]
  unfold tensorEval
  apply Finset.sum_congr rfl
  intro s _
  exact F.map_smul_univ (fun i => x i (s i)) (fun i => A i (s i))

theorem finite_test {d m : ℕ} (A : Generators d m) : basisTest A = true ↔ AdmitsBasis A := by
  classical
  let a (s : Fin d → Fin m) : ℤ := Matrix.det (Matrix.of fun i => A i (s i))
  let C := Finset.univ.gcd (fun s => (a s).natAbs)
  have divisors (g : ℕ) : g ∣ C ↔ ∀ s, (g : ℤ) ∣ a s := by
    simp [C, Finset.dvd_gcd_iff, Int.natCast_dvd]
  have bound (x : Fin d → Fin m → ℤ) : C ∣ (tensorEval a x).natAbs :=
    Int.natCast_dvd.mp (Finset.dvd_sum fun s _ =>
      dvd_mul_of_dvd_right ((divisors C).mp dvd_rfl s) _)
  obtain ⟨x, hx⟩ := tensor_attains d a
  have attained : (tensorEval a x).natAbs = C := by
    apply Nat.dvd_antisymm _ (bound x)
    apply (divisors _).mpr
    apply (hx _).mp
    exact Int.natCast_dvd.mpr dvd_rfl
  change (C == 1) = true ↔ _
  rw [beq_iff_eq]
  constructor
  · intro h
    exact ⟨x, by rw [det_expansion]; exact attained.trans h⟩
  · rintro ⟨y, hy⟩
    rw [det_expansion] at hy
    exact Nat.dvd_one.mp (hy ▸ bound y)

/-- The decision procedure in the original column membership formulation. -/
theorem columns_in_submodules {d m : ℕ} (A : Generators d m) :
    basisTest A = true ↔ ∃ M : Matrix (Fin d) (Fin d) ℤ,
      (∀ i, M.col i ∈ Submodule.span ℤ (Set.range (A i))) ∧ M.det.natAbs = 1 := by
  rw [finite_test]
  constructor
  · rintro ⟨x, hx⟩
    let B := Matrix.of fun i => ∑ j, x i j • A i j
    refine ⟨B.transpose, fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨x i, rfl⟩, ?_⟩
    simpa [B] using hx
  · rintro ⟨M, hM, hd⟩
    choose x hx using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hM i)
    refine ⟨x, ?_⟩
    have hmat : Matrix.of (fun i => ∑ j, x i j • A i j) = M.transpose := by
      ext i k
      exact congrFun (hx i) k
    rw [hmat, Matrix.det_transpose]
    exact hd

end LatticeTransversals

theorem OMA.solution : type_of% @OMA.S_mo_445167.main :=
  fun _ _ A => LatticeTransversals.finite_test A
