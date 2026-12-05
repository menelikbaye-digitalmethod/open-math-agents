import OMAStatements.S_mo_157669

open Complex HurwitzZeta Filter
open scoped Real Topology
open OMA.S_mo_157669

private theorem avoidIntegers (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, ∀ m : ℤ, s ≠ (m : ℂ) := by
  let B : Set ℤ := {m | (m : ℂ) ≠ z}
  have hc := Complex.isClosedEmbedding_intCast.isClosedMap B (isClosed_discrete _)
  have hz : z ∉ ((↑) : ℤ → ℂ) '' B := by
    rintro ⟨m, hm, rfl⟩
    exact hm rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hz),
    (self_mem_nhdsWithin : {z}ᶜ ∈ 𝓝[≠] z)] with s h hne
  intro m he
  apply h
  exact ⟨m, by simpa [B, ← he] using hne, he.symm⟩

private theorem series_formula {q : ℕ} [NeZero q] (c : ZMod q) (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (fun m : ℕ => ZMod.stdAddChar (c * (m : ZMod q))) s (D c s) := by
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  let Φ : ZMod q → ℂ := fun x => ZMod.stdAddChar (c*x)
  have hv : D c s = LSeries (fun m : ℕ => Φ m) s :=
    (ZMod.LFunction_stdAddChar_eq_expZeta c s (Or.inr h1)).symm.trans
      (ZMod.LFunction_eq_LSeries Φ hs)
  rw [hv]
  exact (ZMod.LSeriesSummable_of_one_lt_re Φ hs).hasSum

private theorem dual_formula {q : ℕ} [NeZero q] (c : ZMod q) (s : ℂ)
    (hn : ∀ n : ℕ, s ≠ -(n : ℂ)) (h1 : s ≠ 1) :
    D c (1-s) =
      (q : ℂ) ^ (s-1) * (2*π : ℂ) ^ (-s) * Gamma s *
        (exp (π*I*s/2) * dualSum c s + exp (-π*I*s/2) * dualSum (-c) s) := by
  have h0 : s ≠ 0 := by simpa using hn 0
  have h' : 1-s ≠ 1 := by intro h; apply h0; linear_combination -h
  let Φ : ZMod q → ℂ := fun x => ZMod.stdAddChar (c*x)
  calc
    D c (1-s) = ZMod.LFunction Φ (1-s) :=
      (ZMod.LFunction_stdAddChar_eq_expZeta c _ (Or.inr h')).symm
    _ = _ := by
      rw [ZMod.LFunction_one_sub Φ hn (Or.inr h1),
        ZMod.LFunction_dft Φ (Or.inr h1),
        ZMod.LFunction_dft (fun x => Φ (-x)) (Or.inr h1)]
      simp only [dualSum, D, Φ, mul_neg, neg_mul]

theorem OMA.solution : type_of% @OMA.S_mo_157669.main := by
  intro q _ a
  refine ⟨series_formula (a : ZMod q), ?_⟩
  intro z
  filter_upwards [avoidIntegers z] with s hs
  exact dual_formula _ s (fun n => by simpa using hs (-(n : ℤ))) (by simpa using hs 1)
