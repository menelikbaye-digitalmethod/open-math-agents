import OMAStatements.S_mo_25316

/-! Disproof: shift one injective sequence whose even terms lie bounded on a line and whose odd terms are unbounded; any square root sends evens to odds, contradicting weak continuity on the line. -/

open Function

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25316.main) := by
  intro h
  let H := lp (fun _ : ℕ => ℝ) 2
  let e (i : ℕ) : H := lp.single 2 i 1
  let φ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2
  have hφ i j : φ i (e j) = (Pi.single j 1 : ℕ → ℝ) i := by rfl
  let c (n : ℕ) := (n : ℝ)⁻¹ • e 0 + (n % 2 * n) • e 1
  have hc : Injective c := fun i j h => by simpa [c, hφ] using congrArg (φ 0) h
  obtain ⟨V, hV, hU⟩ := h H (fun _ => (default : HilbertBasis ℕ ℝ H).orthonormal.linearIndependent.finite.false) (extend c (c ∘ (· + 1)) id)
  have hT n : c (n + 2) = V (V (c n)) := by simpa [hc.extend_apply] using congrFun hU (c n)
  obtain ⟨k, hk⟩ : ∃ k, c k = V (c 0) := by
    by_contra hn
    simpa [extend_apply' _ _ _ hn, ← hT, hc.eq_iff] using congrArg V (congrFun hU (V (c 0)))
  have hi n : V (c (2 * n)) = c (k + 2 * n) := by
    induction' n with n ih
    · exact hk.symm
    rw [mul_add_one, hT, ih, ← hT, add_assoc]
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · have := hT 0
    rw [← hk, hi, hc.eq_iff] at this
    omega
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ((WeakBilin.eval_continuous _ (φ 1)).comp (hV 0 (e 0))).continuousOn (K := Set.Icc 0 1)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  simp [c] at hi
  have : φ 1 (V (0 + _ • e 0)) ≤ M := hM ⟨_, ⟨by positivity, Nat.cast_inv_le_one (2 * n)⟩, rfl⟩
  simp [hi, hφ] at this
  grind
