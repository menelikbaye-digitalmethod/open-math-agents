import OMAStatements.S_mo_264136
import Mathlib
open OMA.S_mo_264136 Matrix Filter Topology
private theorem cg {n k} : Continuous (gram (n:=n) (k:=k)) := continuous_id.matrix_transpose.matrix_mul continuous_id
private theorem ci {n k} (x : Fin n → ℝ) : Continuous (fun A : Mat n k => imageVec A x) := by
  unfold imageVec
  exact ((continuous_id.matrix_mul cg.matrix_adjugate).matrix_mul continuous_id.matrix_transpose).matrix_mulVec continuous_const
private theorem cd {n k} (x y : Fin n → ℝ) : Continuous (fun A : Mat n k => dot (imageVec A x) (imageVec A y)) := by
  unfold dot
  exact continuous_finsetSum _ fun t _ => ((continuous_apply t).comp (ci x)).mul ((continuous_apply t).comp (ci y))
theorem OMA.solution : type_of% @OMA.S_mo_264136.main := by
  intro n k m v d enum he A ha ε hε
  have hv : IsOpen {B : Mat n k | valid v B} := by
    change IsOpen ({B : Mat n k | (gram B).det ≠ 0} ∩ {B | ∀ i, 0 < dot (imageVec B (v i)) (imageVec B (v i))})
    apply IsOpen.inter (isOpen_ne_fun cg.matrix_det continuous_const)
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (cd _ _)
  have hl : ContinuousAt (loss v d (k:=k)) A := by
    unfold loss ContinuousAt
    apply tendsto_finsetSum
    intro i hi
    apply tendsto_finsetSum
    intro j hj
    apply ContinuousAt.pow
    apply ContinuousAt.sub _ continuousAt_const
    apply ContinuousAt.div (cd _ _).continuousAt
    · exact ((cd _ _).sqrt.mul (cd _ _).sqrt).continuousAt
    · exact mul_ne_zero (Real.sqrt_pos.2 (ha.2 i)).ne' (Real.sqrt_pos.2 (ha.2 j)).ne'
  have hh : {B | valid v B} ∩ {B | loss v d B < loss v d A + ε} ∈ 𝓝 A :=
    Filter.inter_mem (hv.mem_nhds ha) (hl.eventually_lt (g := fun _ => loss v d A + ε) continuousAt_const (lt_add_of_pos_right _ hε))
  have hd : DenseRange (castMat (n:=n) (k:=k)) := DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨U,hUs,hUo,hAU⟩ := mem_nhds_iff.mp hh
  obtain ⟨Q,hQ⟩ := hd.exists_mem_open hUo ⟨A,hAU⟩
  obtain ⟨t,rfl⟩ := he Q
  exact ⟨t, fun b hb => ⟨t,hb,hUs hQ⟩⟩
