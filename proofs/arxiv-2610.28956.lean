import OMAStatements.S_arxiv_2610_28956

namespace OMA.S_arxiv_2610_28956

open Finset

private theorem wedge_eq {n : ℕ} (y : Fin (n+1) → ℝ) (hinj : Function.Injective y)
    (i j : Fin (n+1)) (hij : i ≠ j) :
    wedgeTerm y i j = (y i-y j)^n / (rootDerivative y i * rootDerivative y j)
      * Real.log |y i-y j| := by
  classical
  let S : Finset (Fin (n+1)) := (univ.erase i).erase j
  let U := ∏ s ∈ S, (y i - y s)
  let V := ∏ s ∈ S, (y j - y s)
  have neq (a b : Fin (n+1)) (h : a ≠ b) : y a-y b ≠ 0 :=
    sub_ne_zero.mpr (hinj.ne h)
  have hs (s : Fin (n+1)) (h : s ∈ S) : s ≠ i ∧ s ≠ j := by
    simpa [S, and_comm] using h
  have hi : U ≠ 0 := prod_ne_zero_iff.mpr (fun s h => neq _ _ (hs s h).1.symm)
  have hj : V ≠ 0 := prod_ne_zero_iff.mpr (fun s h => neq _ _ (hs s h).2.symm)
  have rd_i : rootDerivative y i = (y i-y j)*U := by
    exact (mul_prod_erase (univ.erase i) (fun s => y i-y s) (by simp [hij.symm] : j ∈ univ.erase i)).symm
  have rd_j : rootDerivative y j = (y j-y i)*V := by
    dsimp [V,S]
    rw [show ((univ.erase i).erase j) = ((univ.erase j).erase i) by ext a; simp [and_comm]]
    exact (mul_prod_erase (univ.erase j) (fun s => y j-y s) (by simp [hij] : i ∈ univ.erase j)).symm
  have hcard : S.card+1 = n := by
    have h1 := card_erase_add_one (s := univ) (a := i) (mem_univ _)
    have h2 := card_erase_add_one (s := univ.erase i) (a := j) (by simp [hij.symm])
    simp only [card_univ, Fintype.card_fin] at h1
    change ((univ.erase i).erase j).card + 1 = n
    omega
  have hp : (∏ s ∈ S, ((y s-y i)⁻¹-(y s-y j)⁻¹)) =
      (y i-y j)^S.card/(U*V) := by
    calc
      _ = ∏ s ∈ S, ((y i-y j) / ((y i-y s)*(y j-y s))) := by
        apply prod_congr rfl
        intro s h
        have h1 := neq _ _ (hs s h).1
        have h2 := neq _ _ (hs s h).2
        have h3 := neq _ _ (hs s h).1.symm
        have h4 := neq _ _ (hs s h).2.symm
        field_simp <;> ring
      _ = _ := by simp [prod_div_distrib, prod_mul_distrib, U,V]
  change -(Real.log |y i-y j|/(y i-y j)) * (∏ s ∈ S, _) = _
  have hpow := congrArg (fun k : ℕ => (y i-y j)^k) hcard
  change (y i-y j)^(S.card+1) = (y i-y j)^n at hpow
  rw [pow_succ] at hpow
  rw [hp, rd_i, rd_j, ← hpow]
  have h1 := neq i j hij
  have h2 := neq j i hij.symm
  field_simp <;> ring

end OMA.S_arxiv_2610_28956

open OMA.S_arxiv_2610_28956 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_28956.main := by
  classical
  intro k y hinj _ _
  let n := 2*k+2
  let term (p : Pair (n+1)) := (y p.val.1-y p.val.2)^n /
    (rootDerivative y p.val.1*rootDerivative y p.val.2) * Real.log |y p.val.1-y p.val.2|
  have hsum (p : Pair (n+1)) :
      (∑ b : Bool, ∑ _σ : Equiv.Perm (Fin (n-1)),
        if b then wedgeTerm y p.val.2 p.val.1 else wedgeTerm y p.val.1 p.val.2)
      = (2 * ((n-1).factorial : ℝ)) * term p := by
    have hne := p.property.ne
    have he : Even n := ⟨k+1, by dsimp [n] <;> omega⟩
    have hr : wedgeTerm y p.val.2 p.val.1 = term p := by
      rw [wedge_eq y hinj _ _ hne.symm]
      dsimp [term]
      rw [show y p.val.2-y p.val.1 = -(y p.val.1-y p.val.2) by ring, he.neg_pow, abs_neg, mul_comm (rootDerivative y p.val.2)]
    have hf : wedgeTerm y p.val.1 p.val.2 = term p := wedge_eq y hinj _ _ hne
    simp [Fintype.sum_bool, hr, hf, Fintype.card_perm, Fintype.card_fin] <;> ring
  change (∑ p, term p) = -((n : ℝ)+1)*((n : ℝ)+2)/2 * euler n y
  unfold euler
  simp_rw [hsum]
  rw [← Finset.mul_sum]
  have hn : n-1+1=n := by dsimp [n] <;> omega
  have fact := Nat.factorial_succ (n-1)
  rw [hn] at fact
  have fac : (((n+2).factorial : ℕ) : ℝ) =
      ((n:ℝ)+2)*((n:ℝ)+1)*(n:ℝ)*((n-1).factorial : ℝ) := by
    rw [Nat.factorial_succ (n+1), Nat.factorial_succ n, fact]
    push_cast <;> ring
  have nn : (n : ℝ) ≠ 0 := by dsimp [n] <;> positivity
  have nf : (((n-1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [fac] <;> field_simp <;> ring
