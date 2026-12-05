import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R3
-- Credit: @Oceanswave

open EuclideanGeometry

private lemma eval_linePoly (F : MvPolynomial (Fin 2) ℝ) (p₀ v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) F).eval t =
    MvPolynomial.eval (fun i => p₀ i + t * v i) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, hp,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X]
    ring

private lemma natDegree_linePoly_le (F : MvPolynomial (Fin 2) ℝ) (p₀ v : ℝ²) :
    (MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) F).natDegree ≤
    F.totalDegree := by
  rw [MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le F.support _ fun s hs => ?_
  calc (Polynomial.C (MvPolynomial.coeff s F) *
        ∏ i : Fin 2, (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) ^ s i).natDegree
      ≤ (∏ i : Fin 2, (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) ^ s i).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ i : Fin 2,
          ((Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) ^ s i).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : Fin 2, s i * 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · simp
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (s i) h1)
    _ = s.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp
    _ ≤ F.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3.H2 := by
  classical
  intro d F hFd p₀ v t₀ ht₀ R
  set P : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) F
  have hPne : P ≠ 0 := by
    intro h0
    have hev := eval_linePoly F p₀ v t₀
    change P.eval t₀ = MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F at hev
    rw [h0, Polynomial.eval_zero] at hev
    exact ht₀ hev.symm
  have hsub : R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0) ⊆
      P.roots.toFinset := by
    intro t ht
    have h0 := (Finset.mem_filter.mp ht).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
    exact (eval_linePoly F p₀ v t).trans h0
  calc (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ F.totalDegree := natDegree_linePoly_le F p₀ v
    _ ≤ d := hFd
