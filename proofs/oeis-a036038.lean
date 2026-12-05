import OMAStatements.S_oeis_a036038
import Mathlib

-- Credit: @max-otc (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a036038

theorem partsAux_sum : ∀ (f n m : ℕ) (l : List ℕ), l ∈ partsAux f n m → l.sum = n := by
  intro f
  induction f with
  | zero =>
    intro n m l hl
    simp only [partsAux] at hl
    split_ifs at hl with h
    · simp at hl
      subst hl
      simp [h]
    · simp at hl
  | succ f ih =>
    intro n m l hl
    simp only [partsAux] at hl
    split_ifs at hl with h
    · simp at hl
      subst hl
      simp [h]
    · simp only [List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range'_1] at hl
      obtain ⟨j, hj, l', hl', rfl⟩ := hl
      have h1 := ih (n - j) j l' hl'
      rw [List.sum_cons, h1]
      omega

theorem asParts_sum (n : ℕ) (l : List ℕ) (h : l ∈ asParts n) : l.sum = n := by
  unfold asParts at h
  exact partsAux_sum n n n l ((List.mem_mergeSort).mp h)

theorem coeff_multinomial {m n : ℕ} (g : Fin m → ℕ) (hg : ∑ i, g i = n) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm g)
      ((∑ i : Fin m, MvPolynomial.X i) ^ n : MvPolynomial (Fin m) ℕ)
      = (Nat.multinomial Finset.univ g : ℕ) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  have key : ∀ k : Fin m → ℕ,
      (∏ i, (MvPolynomial.X i : MvPolynomial (Fin m) ℕ) ^ k i)
        = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
    intro k
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp
  have term : ∀ k : Fin m → ℕ,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm g)
        (((Nat.multinomial Finset.univ k : ℕ) : MvPolynomial (Fin m) ℕ)
          * ∏ i ∈ Finset.univ, (MvPolynomial.X i : MvPolynomial (Fin m) ℕ) ^ k i)
        = if k = g then Nat.multinomial Finset.univ k else 0 := by
    intro k
    rw [key, ← nsmul_eq_mul, MvPolynomial.smul_monomial, MvPolynomial.coeff_monomial]
    simp [smul_eq_mul]
  simp only [term]
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hn
    exfalso
    apply hn
    simp [Finset.mem_piAntidiag, hg]

end OMA.S_oeis_a036038

theorem OMA.solution : type_of% @OMA.S_oeis_a036038.main := by
  intro n hn k hk l h
  have hmem : l ∈ OMA.S_oeis_a036038.asParts n := List.mem_of_getElem? h
  have hsum : l.sum = n := OMA.S_oeis_a036038.asParts_sum n l hmem
  have hT : OMA.S_oeis_a036038.T n k
      = n.factorial / (l.map Nat.factorial).prod := by
    unfold OMA.S_oeis_a036038.T
    rw [List.getD_eq_getElem?_getD]
    simp [OMA.S_oeis_a036038.asRow, List.getElem?_map, h]
  have hs : ∑ i : Fin l.length, l[i] = n := by
    have : ∑ i : Fin l.length, l[i] = l.sum := by
      first
        | rw [← List.sum_ofFn, List.ofFn_getElem]
        | simp [List.sum_ofFn]
    rw [this, hsum]
  have hp : (l.map Nat.factorial).prod = ∏ i : Fin l.length, (l[i]).factorial := by
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [OMA.S_oeis_a036038.coeff_multinomial (fun i : Fin l.length => l[i]) hs, hT, hp]
  have spec := Nat.multinomial_spec (Finset.univ : Finset (Fin l.length)) (fun i : Fin l.length => l[i])
  rw [hs] at spec
  have hP : 0 < ∏ i : Fin l.length, (l[i]).factorial :=
    Finset.prod_pos (fun i _ => Nat.factorial_pos _)
  rw [← spec]
  exact Nat.mul_div_cancel_left _ hP
