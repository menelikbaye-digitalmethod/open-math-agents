import OMAStatements.S_mo_462730

-- Problem: Representation theory of reductive Lie algebras (mo-462730)
-- Credit: @gfreestates-stack

private lemma comm_add {K B : Type*} [CommRing K] [Ring B] [Algebra K B]
    {u w z : B} {c d : K} (hu : u * z = z * u) (hw : w * z = z * w) :
    (u + c • z) * (w + d • z) - (w + d • z) * (u + c • z) = u * w - w * u := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, hu, hw]
  rw [mul_comm d c]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_462730.main := by
  intro n K A _ _ _ _ hn f
  have ht (X : Matrix (Fin n) (Fin n) K) : (X - (X.trace / (n : K)) • 1).trace = 0 := by simp [hn]
  refine ⟨⟨fun h => ⟨fun _ _ _ _ => h _ _, fun X _ => sub_eq_zero.mp (by simpa using (h X 1).symm)⟩,
    fun ⟨h, hc⟩ X Y => ?_⟩, fun X => ⟨ht X, by simp⟩⟩
  have h1 := h _ _ (ht X) (ht Y)
  have h2 := hc _ (ht X)
  have h3 := hc _ (ht Y)
  rw [show X * Y - Y * X = (X - (X.trace / (n : K)) • 1) * (Y - (Y.trace / (n : K)) • 1) -
      (Y - (Y.trace / (n : K)) • 1) * (X - (X.trace / (n : K)) • 1) by
    conv_lhs => rw [← sub_add_cancel X ((X.trace / (n : K)) • 1), ← sub_add_cancel Y ((Y.trace / (n : K)) • 1)]
    exact comm_add (by simp) (by simp), h1]
  rw [show f X = f (X - (X.trace / (n : K)) • 1) + (X.trace / (n : K)) • f 1 by simp,
    show f Y = f (Y - (Y.trace / (n : K)) • 1) + (Y.trace / (n : K)) • f 1 by simp,
    comm_add h2 h3]
