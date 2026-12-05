import OMAStatements.S_mo_181291
import Mathlib
open OMA.S_mo_181291
private def good (p : L) := ∀ i : ℤ, q ^ (-i).toNat ∣ p.coeff i
private theorem sg (j : ℤ) (a : R) (h : q ^ (-j).toNat ∣ a) : good (AddMonoidAlgebra.single j a) := by
 intro i
 rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
 split_ifs with e
 · subst i; exact h
 · exact dvd_zero _
private theorem mg (x y : L) (hx : good x) (hy : good y) : good (x*y) := by
 intro i
 rw [AddMonoidAlgebra.coeff_mul]
 apply Finset.dvd_sum
 intro j hj
 apply Finset.dvd_sum
 intro k hk
 dsimp only
 split_ifs with e
 · subst i
   refine dvd_trans (pow_dvd_pow q (show (-(j+k)).toNat ≤ (-j).toNat + (-k).toNat by omega)) ?_
   rw [pow_add]
   exact mul_dvd_mul (hx j) (hy k)
 · exact dvd_zero _
private theorem cg (x : L) (h : x ∈ cluster) : good x := by
 apply Algebra.adjoin_induction (p := fun x _ => good x) _ _ _ _ h
 · intro z hz
   rcases hz with e|e
   · subst z; apply sg; norm_num
     simp_all
   · change z = _ at e; subst z; apply sg; simp
 · intro r; apply sg; simp
 · intro x y _ _ hx hy i; exact dvd_add (hx i) (hy i)
 · intro x y _ _; exact mg x y
theorem OMA.solution : type_of% @OMA.S_mo_181291.main := by
 intro n a
 constructor
 · intro h
   simpa only [neg_neg, Int.toNat_natCast, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using cg _ h (-(n : ℤ))
 · rintro ⟨b,rfl⟩
   have H : AddMonoidAlgebra.single (-1 : ℤ) q ∈ cluster := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
   have E := cluster.mul_mem (cluster.pow_mem H n) (cluster.algebraMap_mem b)
   change AddMonoidAlgebra.single (-1 : ℤ) q ^ n * AddMonoidAlgebra.single 0 b ∈ cluster at E
   simpa only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, nsmul_eq_mul, mul_neg_one, add_zero] using E
