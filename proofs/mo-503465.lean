import OMAStatements.S_mo_503465

/- The Gaussian-integer counterexample and its certificate are from the existing proof. -/
namespace DihedralExample
open OMA.S_mo_503465 DihedralGroup
private abbrev D := DihedralGroup 4
private abbrev Z := GaussianInt
private abbrev idx := Fin 2
private abbrev pairIdx := idx × idx
private def J : Z := ⟨0,1⟩
private def phase (k : ZMod 4) : Z := (![1,J,-1,-J] : Fin 4 → Z) k
private def zr : D → Matrix idx idx Z
  | r k => !![phase k,0; 0,phase (-k)]
  | sr k => !![0,-J*phase (-k); J*phase k,0]

private def zh : D →* Matrix idx idx Z where
  toFun := zr
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private def H : Subgroup D where
  carrier := {g | g = 1 ∨ g = sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro a b (rfl|rfl) (rfl|rfl) <;> decide +kernel
  inv_mem' := by rintro a (rfl|rfl) <;> decide +kernel
private instance : DecidablePred (fun g => g ∈ H) :=
  fun g => inferInstanceAs (Decidable (g = 1 ∨ g = sr 0))
private def S := Finset.univ.filter fun g : D => g ∉ H

private abbrev F := GaussianInt.toComplex
private noncomputable def rep : D →* Matrix idx idx ℂ :=
  (F.mapMatrix (m := idx)).toMonoidHom.comp zh

private lemma rep_map (g : D) : rep g = F.mapMatrix (zr g) := rfl

private theorem unitary (g : D) (i j : idx) : rep g⁻¹ j i = star (rep g i j) := by
  have h : ∀ (g : D) (i j : idx), zr g⁻¹ j i = star (zr g i j) := by decide +kernel
  exact (congrArg F (h g i j)).trans (GaussianInt.toComplex_star _)

private theorem charNorm : characterNorm rep = (Fintype.card D : ℂ) := by
  have h : characterNorm zr = (Fintype.card D : Z) := by decide +kernel
  simpa only [characterNorm,rep_map,RingHom.mapMatrix_apply,map_sum,map_mul,AddMonoidHom.map_trace,map_natCast] using congrArg F h

private theorem nonscalar (z : ℂ) : (∑ g ∈ S, rep g) ≠ z • (1 : Matrix idx idx ℂ) := by
  intro h
  simp_rw [rep_map] at h
  rw [← map_sum] at h
  have e := congrArg (fun A : Matrix idx idx ℂ => A 0 1) h
  change F ((∑ g ∈ S, zr g) 0 1) = _ at e
  have hz : (∑ g ∈ S, zr g) 0 1 = J := by decide +kernel
  rw [hz] at e
  norm_num [J,GaussianInt.toComplex_def, Matrix.one_apply] at e

private theorem cubic : (total S rep * total S rep) * total S rep = 16 • total S rep := by
  have h : (total S zr * total S zr) * total S zr = 16 • total S zr := by decide +kernel
  have kr (A B : Matrix idx idx Z) :
      F.mapMatrix (Matrix.kronecker A B) = Matrix.kronecker (F.mapMatrix A) (F.mapMatrix B) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    exact F.map_mul _ _
  have tr (A : Matrix idx idx Z) : F.mapMatrix A.transpose = (F.mapMatrix A).transpose := rfl
  have lift : F.mapMatrix (total S zr) = total S rep := by
    simp only [total,map_add,map_sum,kr,map_one,tr]
    rfl
  simpa only [map_mul,map_nsmul,lift] using congrArg (F.mapMatrix (m := pairIdx)) h

end DihedralExample

open DihedralExample DihedralGroup OMA.S_mo_503465

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503465.main) := by
  intro law
  have nn : ¬ H.Normal := by
    intro h
    have e := h.conj_mem (sr 0) (by decide +kernel) (r 1)
    exact (by decide +kernel : (r 1 : D) * sr 0 * (r 1)⁻¹ ∉ H) e
  obtain ⟨z,v,hv,he,hq⟩ := law D H 2 rep ⟨r 1, sr 0, by decide +kernel⟩ nn (by decide) unitary charNorm nonscalar
  change (total S rep).mulVec v = z • v at he
  have hz := congrArg (fun A : Matrix pairIdx pairIdx ℂ => A.mulVec v) cubic
  simp only [← Matrix.mulVec_mulVec,Matrix.smul_mulVec,he,Matrix.mulVec_smul] at hz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have ee := congrFun hz i
  simp only [Pi.smul_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat] at ee
  have p : z * (z-4) * (z+4) * v i = 0 := by linear_combination ee
  rcases mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_right hi) with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hq 0 (by simpa using h)
    · exact hq 4 (by push_cast; linear_combination h)
  · exact hq (-4) (by push_cast; linear_combination h)

