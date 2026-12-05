import OMAStatements.S_mo_92058
import Mathlib
open OMA.S_mo_92058 MvPolynomial
namespace OrbitProof
variable {n : ℕ} {ι : Type} (move : G n → ι → ι)
private theorem monprod {k : ℕ} (d : Fin k → (ι →₀ ℕ)) :
    (∏ j, (monomial (d j) 1 : MvPolynomial ι ℂ)) = monomial (∑ j, d j) 1 := by
  classical
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert b s hb ih => simp [hb, ih, monomial_mul]
private theorem wordCoeff {k : ℕ} (d : Fin k → (ι →₀ ℕ)) (e : ι →₀ ℕ) :
    coeff e (∏ j, gen move (d j)) = (ways move d e : ℂ) := by
  classical
  unfold gen ways
  rw [Fintype.prod_sum]
  simp_rw [monprod, coeff_sum, coeff_monomial]
  simp [Finset.sum_boole, eq_comm]
private theorem present (hm : ∀ g h x, move g (move h x) = move (g*h) x) : Presentation move := by
  classical
  constructor
  · intro p
    constructor
    · intro hp
      let A := Algebra.adjoin ℂ (Set.range (gen move))
      have hterm (d : ι →₀ ℕ) (a : ℂ) : (∑ g : G n, rename (move g) (monomial d a)) ∈ A := by
        have h : (∑ g : G n, rename (move g) (monomial d a)) = C a * gen move d := by
          simp [gen, Finset.mul_sum, rename_monomial, C_mul_monomial]
        rw [h]
        exact A.mul_mem (A.algebraMap_mem a) (Algebra.subset_adjoin ⟨d,rfl⟩)
      have hs : (∑ g : G n, rename (move g) p) ∈ A := by
        rw [p.as_sum]
        simp_rw [map_sum]
        rw [Finset.sum_comm]
        exact A.sum_mem (fun d _ => hterm d _)
      simp_rw [hp] at hs
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      rw [← map_natCast (algebraMap ℂ (MvPolynomial ι ℂ)) (Fintype.card (G n))] at hs
      have hh := A.mul_mem (A.algebraMap_mem ((Fintype.card (G n) : ℂ)⁻¹)) hs
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), map_one, one_mul] at hh
      exact hh
    · intro hp g
      induction hp using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨d,rfl⟩ := hx
        unfold gen
        rw [map_sum]
        simp_rw [rename_monomial, ← Finsupp.mapDomain_comp]
        have hc (h : G n) : move g ∘ move h = move (g*h) := funext (hm g h)
        simp_rw [hc]
        exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => (monomial (Finsupp.mapDomain (move h) d) 1 : MvPolynomial ι ℂ))
      | algebraMap a => simp
      | add x y hx hy ix iy => simp [ix,iy]
      | mul x y hx hy ix iy => simp [ix,iy]
  · intro r k d a
    constructor
    · intro h e
      have hh := congrArg (coeff e) h
      simpa [coeff_sum, coeff_C_mul, wordCoeff] using hh
    · intro h
      ext e
      simpa [coeff_sum, coeff_C_mul, wordCoeff] using h e
end OrbitProof
theorem OMA.solution : type_of% @OMA.S_mo_92058.main := by
  intro n m _ _
  exact ⟨OrbitProof.present _ (by intros; rfl), OrbitProof.present _ (by intros; apply Subtype.ext; simp [symMove, Multiset.map_map, Function.comp_def])⟩
