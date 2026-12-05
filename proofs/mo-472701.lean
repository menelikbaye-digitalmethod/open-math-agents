import OMAStatements.S_mo_472701
import Mathlib

/-!
Proof of mo-472701. Expanding the product of sums, the coefficient of the margin monomial in
`∏ v, ∑ r, monomial (profile r) (weight v r)` is `∑ g ∈ tables, ∏ v, weight v (g v)`. With the
weight `1` this is the number of tables; with the weight `mark f` the product over vertices
regroups (by the fibres of `f`) into `∏ j, multiplicity (g (f j)) (f (j + 1))`.
Credit: @yhay81
-/

open OMA.S_mo_472701

private theorem coeff_eq {n d : ℕ} (e : ℕ) (stubs loops : Bool)
    (weight : Fin n → Row n d → ℕ) :
    coefficient e stubs loops weight =
      ∑ g ∈ tables n d e stubs loops, ∏ v, weight v (g v) := by
  classical
  unfold coefficient tables
  rw [Finset.prod_univ_sum]
  simp_rw [← MvPolynomial.monomial_sum_prod]
  rw [MvPolynomial.coeff_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  rw [MvPolynomial.coeff_monomial]

private theorem mark_prod {n d k : ℕ} [NeZero k] (f : Fin k ↪ Fin n) (g : Fin n → Row n d) :
    ∏ v, mark f v (g v) = ∏ j, multiplicity (g (f j)) (f (j + 1)) := by
  classical
  unfold mark
  rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin k)) (fun j => f j)
    (fun j => multiplicity (g (f j)) (f (j + 1)))]
  apply Finset.prod_congr rfl
  intro v _
  apply Finset.prod_congr
  · ext j; simp
  · intro j hj
    simp only [Finset.mem_filter] at hj
    rw [hj.2]

theorem OMA.solution : type_of% @OMA.S_mo_472701.main := by
  intro n d e k _ stubs loops G _
  have hnum : (∑ g ∈ G, ∑ f : Fin k ↪ Fin n, ∏ j, multiplicity (g (f j)) (f (j+1)) : ℕ) =
      ∑ f : Fin k ↪ Fin n, coefficient (d := d) e stubs loops (mark f) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [coeff_eq]
    apply Finset.sum_congr rfl
    intro g _
    rw [mark_prod]
  have hden : coefficient (n := n) (d := d) e stubs loops (fun _ _ => 1) = G.card := by
    rw [coeff_eq]
    simp [G]
  rw [hnum, hden]
