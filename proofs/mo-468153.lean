import OMAStatements.S_mo_468153
import Mathlib
open OMA.S_mo_468153
private abbrev M := Matrix (Fin 4) (Fin 4) ℚ
private def mats : Fin 3 → M := ![!![0,1,0,0;0,0,0,0;0,0,0,0;0,0,0,0], !![0,0,0,1;0,0,1,0;0,0,0,0;0,0,0,0], !![0,0,0,0;0,0,0,0;0,0,0,0;0,0,-1,0]]
private noncomputable def rep : A →ₐ[ℚ] M := RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ mats, by
 intro u v h
 cases h with
 | sq i => simp [x]; revert i; decide +kernel
 | pos => simp [x]; decide +kernel
 | neg => simp [x]; decide +kernel⟩
private lemma rg (i) : rep (g i) = mats i := by simp [rep,g,x]
private lemma four : ∀ i j k l : Fin 3, (mats i * mats j * mats k * mats l) 0 2 = 0 := by decide +kernel
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468153.main) := by
 intro h
 have rel {u v} (r : OMA.S_mo_468153.Rel u v) := RingQuot.mkAlgHom_rel ℚ r
 have sq (i) : g i * g i = 0 := by simpa [g] using rel (.sq i)
 have p : g 0 * g 1 + g 1 * g 2 + g 2 * g 0 = 0 := by simpa [g] using rel .pos
 have n : g 1 * g 0 + g 2 * g 1 + g 0 * g 2 = 0 := by simpa [g] using rel .neg
 let z := g 0 * g 1 + g 1 * g 0
 have cg (i) : z * g i = g i * z := by
  dsimp [z]; fin_cases i
  · linear_combination (norm := noncomm_ring <;> simp <;> abel) g 1 * sq 0 - sq 0 * g 1
  · linear_combination (norm := noncomm_ring <;> simp <;> abel) g 0 * sq 1 - sq 1 * g 0
  · linear_combination (norm := noncomm_ring <;> simp <;> abel) p * g 2 - g 2 * p + n * g 2 - g 2 * n - g 1 * sq 2 + sq 2 * g 0 - g 0 * sq 2 + sq 2 * g 1
 obtain ⟨q,hq⟩ := h z (by
  intro y
  obtain ⟨u,rfl⟩ := RingQuot.mkAlgHom_surjective ℚ OMA.S_mo_468153.Rel y
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.commutes]
  | grade1 i => exact cg i
  | add a b ha hb => simp [mul_add,add_mul,ha,hb]
  | mul a b ha hb => rw [map_mul]; exact Commute.mul_right ha hb)
 have van (t : A) (ht : t ∈ top) : rep t 0 2 = 0 := by
  induction ht using Submodule.span_induction with
  | mem u hu => obtain ⟨w,rfl⟩ := hu; simp only [map_mul,rg]; exact four _ _ _ _
  | zero => simp
  | add a b ha hb ia ib => simp [Matrix.add_apply,ia,ib]
  | smul r a ha ia => simp [ia]
 have hz := van _ hq
 simp [z,rg,Matrix.sub_apply,Algebra.algebraMap_eq_smul_one] at hz
 norm_num [mats,Matrix.mul_apply,Fin.sum_univ_succ] at hz
 exact (by decide +kernel : ¬ (![0,0,1,0] (2 : Fin 4) + ![0,0,0,0] (2 : Fin 4) = (0 : ℚ))) hz
