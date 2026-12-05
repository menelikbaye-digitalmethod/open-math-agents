import OMAStatements.S_mo_363696
import Mathlib

namespace OMA.P_mo_363696

open CategoryTheory CategoryTheory.Limits

/-- objects: the dimensions at least 2; morphisms: rational matrices -/
def C : Type := {n : ℕ // 2 ≤ n}

instance : Category.{0} C where
  Hom a b := Matrix (Fin a.1) (Fin b.1) ℚ
  id a := (1 : Matrix (Fin a.1) (Fin a.1) ℚ)
  comp := fun {a b c} (f : Matrix (Fin a.1) (Fin b.1) ℚ) (g : Matrix (Fin b.1) (Fin c.1) ℚ) =>
    (f * g : Matrix (Fin a.1) (Fin c.1) ℚ)
  id_comp := fun {a b} (f : Matrix (Fin a.1) (Fin b.1) ℚ) => Matrix.one_mul f
  comp_id := fun {a b} (f : Matrix (Fin a.1) (Fin b.1) ℚ) => Matrix.mul_one f
  assoc := fun {a b c d} (f : Matrix (Fin a.1) (Fin b.1) ℚ) (g : Matrix (Fin b.1) (Fin c.1) ℚ)
    (h : Matrix (Fin c.1) (Fin d.1) ℚ) => Matrix.mul_assoc f g h

instance : Preadditive C where
  homGroup a b := inferInstanceAs (AddCommGroup (Matrix (Fin a.1) (Fin b.1) ℚ))
  add_comp := fun a b c (f f' : Matrix (Fin a.1) (Fin b.1) ℚ) (g : Matrix (Fin b.1) (Fin c.1) ℚ) =>
    Matrix.add_mul f f' g
  comp_add := fun a b c (f : Matrix (Fin a.1) (Fin b.1) ℚ) (g g' : Matrix (Fin b.1) (Fin c.1) ℚ) =>
    Matrix.mul_add f g g'

/-- the trace of an endomorphism in C -/
def tr (a : C) : (a ⟶ a) →+ ℚ := Matrix.traceAddMonoidHom (Fin a.1) ℚ

lemma tr_comm {a b : C} (f : a ⟶ b) (g : b ⟶ a) : tr a (f ≫ g) = tr b (g ≫ f) :=
  Matrix.trace_mul_comm (show Matrix (Fin a.1) (Fin b.1) ℚ from f)
    (show Matrix (Fin b.1) (Fin a.1) ℚ from g)

lemma tr_id (a : C) : tr a (𝟙 a) = (a.1 : ℚ) := by
  change Matrix.trace (1 : Matrix (Fin a.1) (Fin a.1) ℚ) = _
  simp [Matrix.trace_one]

/-- the trace of an endomorphism in the matrix category over C -/
noncomputable def trM (K : Mat_ C) (f : K ⟶ K) : ℚ := ∑ i, tr (K.X i) (f i i)

lemma trM_comm {K X : Mat_ C} (s : K ⟶ X) (p : X ⟶ K) : trM K (s ≫ p) = trM X (p ≫ s) := by
  simp only [trM, Mat_.comp_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => tr_comm _ _

lemma trM_add {K : Mat_ C} (f g : K ⟶ K) : trM K (f + g) = trM K f + trM K g := by
  simp [trM, Finset.sum_add_distrib]

lemma trM_id (K : Mat_ C) : trM K (𝟙 K) = ((∑ i, (K.X i).1 : ℕ) : ℚ) := by
  simp [trM, tr_id]

/-- the object of dimension 3 -/
def c3 : C := ⟨3, by norm_num⟩
/-- the object of dimension 2 -/
def c2 : C := ⟨2, le_refl 2⟩

/-- projection of the 3-dimensional object to the 2-dimensional one -/
def r : c3 ⟶ c2 := (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℚ)
/-- inclusion of the 2-dimensional object -/
def i : c2 ⟶ c3 := (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℚ)

lemma i_r : i ≫ r = 𝟙 c2 := by
  change (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℚ) * (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℚ)
    = (1 : Matrix (Fin 2) (Fin 2) ℚ)
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

end OMA.P_mo_363696

open CategoryTheory CategoryTheory.Limits OMA.P_mo_363696 in
theorem OMA.solution : type_of% @OMA.S_mo_363696.main := by
  refine ⟨Mat_ C, inferInstance, inferInstance, inferInstance, (Mat_.embedding C).obj c3,
    (Mat_.embedding C).map (r ≫ i), ?_, ⟨(Mat_.embedding C).obj c2, (Mat_.embedding C).map r,
      (Mat_.embedding C).map i, ?_, ?_⟩, ?_⟩
  · rw [← Functor.map_comp]
    congr 1
    rw [Category.assoc, ← Category.assoc i r i, i_r, Category.id_comp]
  · rw [← Functor.map_comp, i_r, (Mat_.embedding C).map_id]
  · rw [← Functor.map_comp]
  · rintro ⟨K, s, p, h1, h2⟩
    have e1 : trM K (s ≫ p) = ((∑ j, (K.X j).1 : ℕ) : ℚ) := by rw [h1, trM_id]
    have e2 := congrArg (trM ((Mat_.embedding C).obj c3)) h2
    rw [trM_add, ← trM_comm, e1, trM_id] at e2
    have e3 : trM ((Mat_.embedding C).obj c3) ((Mat_.embedding C).map (r ≫ i)) = 2 := by
      have : trM ((Mat_.embedding C).obj c3) ((Mat_.embedding C).map (r ≫ i)) = tr c3 (r ≫ i) := by
        change ∑ _j : PUnit, tr c3 (r ≫ i) = _
        simp
      rw [this, tr_comm, i_r, tr_id]
      simp [c2]
    rw [e3] at e2
    have e4 : ((∑ j : ((Mat_.embedding C).obj c3).ι, (((Mat_.embedding C).obj c3).X j).1 : ℕ) : ℚ)
        = 3 := by
      change ((∑ _j : PUnit, 3 : ℕ) : ℚ) = 3
      simp
    rw [e4] at e2
    have e5 : ((∑ j, (K.X j).1 : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by push_cast at e2 ⊢; linarith
    have e6 : ∑ j, (K.X j).1 = 1 := by exact_mod_cast e5
    by_cases hne : Nonempty K.ι
    · obtain ⟨j0⟩ := hne
      have h3 : (K.X j0).1 ≤ ∑ j, (K.X j).1 :=
        Finset.single_le_sum (f := fun j => (K.X j).1) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ j0)
      have h4 := (K.X j0).2
      omega
    · rw [not_nonempty_iff] at hne
      rw [Finset.univ_eq_empty, Finset.sum_empty] at e6
      omega
