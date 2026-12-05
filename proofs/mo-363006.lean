-- Credit: @zhibuzhibu
import OMAStatements.S_mo_363006

namespace OMA.Work

theorem skew_matrix_one_zero (M : OMA.S_mo_363006.Mat 1)
    (hM : M.transpose = -M) : M = 0 := by
  ext i j
  have hij : j = i := Subsingleton.elim _ _
  subst j
  have hentry := congrFun (congrFun hM i) i
  change M i i = -M i i at hentry
  change M i i = (0 : ℝ)
  linarith

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363006.main) := by
  intro claim
  obtain ⟨H, fiber⟩ := claim 1 (by decide)
  have hmu : H.mu (fun _ => (1 : ℂ)) = 0 :=
    OMA.Work.skew_matrix_one_zero _ (H.skew _)
  have hconstant := (fiber (fun _ => (1 : ℂ))).mp hmu
  have impossible : (1 : ℂ) = 0 := congrFun hconstant 0
  exact one_ne_zero impossible
