import OMAStatements.S_mo_136540
import Mathlib

-- Problem mo-136540: no polynomial identity of n x n matrices over F_p has a monomial of total degree
-- less than n with nonzero coefficient.
-- Upstream: statements/mo-136540.lean (declaration OMA.S_mo_136540.main)
--
-- Staircase argument, over any commutative ring R. Let w = x_1 ... x_m be a word with m < n and put
-- A_x = sum of the matrix units e_(k, k+1) over the positions k < m with x_(k+1) = x. For a word u,
-- the entry (i, j) of u(A) is 1 exactly when j = i + |u| and u is the subword of w starting at
-- position i, and 0 otherwise. So the entry (0, m) of f(A) is the coefficient of w in f, and an
-- identity f forces that coefficient to vanish.

namespace OMA.P_mo_136540
variable {R : Type} [CommRing R] {X : Type} {n : ℕ}

def stair [DecidableEq X] (w : List X) (x : X) : Matrix (Fin n) (Fin n) R :=
  fun i j => if j.val = i.val + 1 ∧ w[i.val]? = some x then 1 else 0

theorem prod_entry [DecidableEq X] (w : List X) : ∀ (u : List X) (i j : Fin n),
    (u.map (stair (R := R) w)).prod i j =
      if j.val = i.val + u.length ∧ ∀ k < u.length, w[i.val + k]? = u[k]? then 1 else 0 := by
  intro u
  induction u with
  | nil =>
    intro i j
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | cons x u ih =>
    intro i j
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    by_cases hi : i.val + 1 < n
    · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
      · rw [ih]
        by_cases hw : w[i.val]? = some x
        · simp only [stair, hw, and_true, if_true, one_mul]
          congr 1
          apply propext
          simp only [List.length_cons]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨by omega, ?_⟩
            intro k hk
            cases k with
            | zero => simpa using hw
            | succ k =>
              have := h2 k (by omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
          · rintro ⟨h1, h2⟩
            refine ⟨by omega, ?_⟩
            intro k hk
            have := h2 (k + 1) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
        · simp only [stair, hw, and_false, if_false, zero_mul]
          symm
          rw [if_neg]
          rintro ⟨_, h2⟩
          exact hw (by simpa using h2 0 (by simp))
      · intro b _ hb
        simp only [stair]
        rw [if_neg, zero_mul]
        rintro ⟨h1, _⟩
        exact hb (Fin.ext h1)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · symm
        rw [if_neg]
        rintro ⟨h1, _⟩
        have := j.isLt
        simp only [List.length_cons] at h1
        omega
      · intro b _
        simp only [stair]
        rw [if_neg, zero_mul]
        rintro ⟨h1, _⟩
        have := b.isLt
        omega

theorem lift_symm (A : X → Matrix (Fin n) (Fin n) R) (g : MonoidAlgebra R (FreeMonoid X)) :
    FreeAlgebra.lift R A (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm g) =
      MonoidAlgebra.lift R _ (FreeMonoid X) (FreeMonoid.lift A) g := by
  have : (FreeAlgebra.lift R A).comp
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm.toAlgHom =
      MonoidAlgebra.lift R _ (FreeMonoid X) (FreeMonoid.lift A) := by
    apply MonoidAlgebra.algHom_ext
    · intro m
      have e : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm.toAlgHom =
          MonoidAlgebra.lift R (FreeAlgebra R X) (FreeMonoid X) (FreeMonoid.lift (FreeAlgebra.ι R)) := rfl
      rw [AlgHom.comp_apply, e, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, one_smul, one_smul,
        FreeMonoid.lift_apply, FreeMonoid.lift_apply, map_list_prod, List.map_map]
      congr 2
      funext x
      simp
    · exact Subsingleton.elim _ _
  exact congrArg (fun φ => φ g) this

theorem cond_iff (w u : List X) :
    (w.length = 0 + u.length ∧ ∀ k < u.length, w[0 + k]? = u[k]?) ↔ u = w := by
  constructor
  · rintro ⟨h1, h2⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < u.length
    · simpa using (h2 i hi).symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rintro rfl
    simp

theorem key [DecidableEq X] (w : FreeMonoid X) (hw : w.toList.length < n) (f : FreeAlgebra R X)
    (hf : FreeAlgebra.lift R (stair (R := R) (n := n) w.toList) f = 0) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff w = 0 := by
  have h := congrFun (congrFun hf ⟨0, by omega⟩) ⟨w.toList.length, hw⟩
  rw [← (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm_apply_apply f,
    lift_symm, MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply] at h
  simp only [Matrix.smul_apply, FreeMonoid.lift_apply, prod_entry, smul_eq_mul,
    Matrix.zero_apply] at h
  simp only [cond_iff] at h
  simp only [mul_ite, mul_one, mul_zero] at h
  by_cases hw' : w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support
  · rw [Finset.sum_eq_single w] at h
    · simpa using h
    · intro b _ hb
      rw [if_neg]
      intro hb'
      exact hb (FreeMonoid.toList.injective hb')
    · intro hn; exact absurd hw' hn
  · simpa using hw'

end OMA.P_mo_136540

theorem OMA.solution : type_of% @OMA.S_mo_136540.main := by
  intro p _ n r ⟨f, hf, w, hw, hne⟩
  exact hne (OMA.P_mo_136540.key (R := ZMod p) w hw f (hf _))
