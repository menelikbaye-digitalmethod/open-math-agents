import OMAStatements.S_arxiv_2005_08617

open OMA.S_arxiv_2005_08617

private theorem vanishing_mul {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (p q : MvPolynomial (Fin n) K) (W : Submodule K (Fin n → K)) :
    (∀ x ∈ W, MvPolynomial.eval x (p * q) = 0) ↔
      (∀ x ∈ W, MvPolynomial.eval x p = 0) ∨ (∀ x ∈ W, MvPolynomial.eval x q = 0) := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨u, hu, hpu⟩ := hn.1
    obtain ⟨v, hv, hqv⟩ := hn.2
    let line (i : Fin n) : Polynomial K :=
      (1 - Polynomial.X) * Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)
    let evalLine := MvPolynomial.eval₂Hom Polynomial.C line
    have heval (f : MvPolynomial (Fin n) K) (t : K) :
        (evalLine f).eval t = MvPolynomial.eval ((1 - t) • u + t • v) f := by
      change (Polynomial.evalRingHom t) (MvPolynomial.eval₂Hom Polynomial.C line f) = _
      rw [MvPolynomial.map_eval₂Hom]
      congr 1
      ext a <;> simp [line]
      exact mul_comm _ _
    have hp0 : evalLine p ≠ 0 := by
      intro h0
      have he := heval p 0
      simp [h0] at he
      exact hpu he.symm
    have hq0 : evalLine q ≠ 0 := by
      intro h0
      have he := heval q 1
      simp [h0] at he
      exact hqv he.symm
    have hpq := mul_ne_zero hp0 hq0
    have hdeg : ((evalLine p * evalLine q).natDegree : Cardinal) < Cardinal.mk K :=
      Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K)
    obtain ⟨t, ht⟩ := (evalLine p * evalLine q).exists_eval_ne_zero_of_natDegree_lt_card hpq hdeg
    rw [← map_mul, heval] at ht
    exact ht (h _ (W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hv)))
  · rintro (hp | hq) x hx
    · rw [map_mul, hp x hx, zero_mul]
    · rw [map_mul, hq x hx, mul_zero]

private theorem has_least {K : Type*} [Field K] {n : ℕ} (p : MvPolynomial (Fin n) K)
    (hp : MvPolynomial.eval 0 p = 0) : ∃ r, IsLeast (vanishingCodimensions p) r := by
  classical
  have hex : ∃ r, r ∈ vanishingCodimensions p := by
    refine ⟨_, ⊥, ?_, rfl⟩
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    rwa [hx0]
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08617.main := by
  intro K _ _ n p q hp hq
  obtain ⟨r, hr⟩ := has_least p hp
  obtain ⟨s, hs⟩ := has_least q hq
  have hset : vanishingCodimensions (p * q) =
      vanishingCodimensions p ∪ vanishingCodimensions q := by
    ext k
    simp only [vanishingCodimensions, Set.mem_ofPred_eq, Set.mem_union, vanishing_mul, or_and_right,
      exists_or]
  refine ⟨r, s, hr, hs, ?_⟩
  rw [hset]
  exact hr.union hs
