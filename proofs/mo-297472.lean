import OMAStatements.S_mo_297472
import Mathlib
open scoped Padic
open Algebra
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_297472.main := by
  intro p hp E _ _ _ _ O _ _ _ _ _ b hb x n u h
  let q : ℤ_[p] := (p : ℤ_[p])^n
  let A := Algebra.adjoin ℤ_[p] ({(x : O)} : Set O)
  let I : Ideal ℤ_[p] := Ideal.span {q}
  let f := I.mkQ.comp (b.coord 1)
  have dec (z : O) : algebraMap ℤ_[p] O (b.repr z 0) + b.repr z 1 • b 1 = z := by
    simpa [Fin.sum_univ_two, hb, Algebra.smul_def] using b.sum_repr z
  have c0 : b.coord 1 (1 : O) = 0 := by rw [← hb]; simp [Module.Basis.coord_apply]
  have c1 : b.coord 1 (b 1) = 1 := by simp [Module.Basis.coord_apply]
  have ca (a : ℤ_[p]) : b.coord 1 (algebraMap ℤ_[p] O a) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, c0, smul_zero]
  have ck (z : O) : z ∈ f.ker ↔ q ∣ b.coord 1 z := by
    change Submodule.Quotient.mk (b.coord 1 z) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]; exact Ideal.mem_span_singleton
  let S : Subalgebra ℤ_[p] O := {
    carrier := {z | ∃ (a : ℤ_[p]) (w : O), z = algebraMap ℤ_[p] O a + q • w}
    algebraMap_mem' := fun a => ⟨a, 0, by simp⟩
    zero_mem' := ⟨0, 0, by simp⟩
    one_mem' := ⟨1, 0, by simp⟩
    add_mem' := by rintro _ _ ⟨a,w,rfl⟩ ⟨d,v,rfl⟩; exact ⟨a+d,w+v,by simp [smul_add]; ring⟩
    mul_mem' := by
      rintro _ _ ⟨a,w,rfl⟩ ⟨d,v,rfl⟩
      refine ⟨a*d, algebraMap ℤ_[p] O a * v + w * algebraMap ℤ_[p] O d + q • (w*v), ?_⟩
      simp [Algebra.smul_def]; ring }
  have leS : A ≤ S := by
    apply Algebra.adjoin_le
    rintro z (rfl : z = (x : O))
    refine ⟨b.repr (x : O) 0, (u : ℤ_[p]) • b 1, ?_⟩
    simpa [h, q, mul_smul] using (dec (x : O)).symm
  have hx : (x : O) ∈ A := Algebra.subset_adjoin (by simp)
  have hm : b.repr (x : O) 1 • b 1 ∈ A := by
    rw [eq_sub_of_add_eq' (dec (x : O))]; exact A.sub_mem hx (A.algebraMap_mem _)
  have he : A.toSubmodule = f.ker := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,w,hw⟩ := leS hz
      rw [ck, hw, map_add, ca, zero_add, map_smul]; exact dvd_mul_right _ _
    · intro hz
      obtain ⟨v,hv⟩ := (ck z).mp hz
      change b.repr z 1 = q * v at hv
      have hh := A.smul_mem hm (v * (↑u⁻¹ : ℤ_[p]))
      rw [smul_smul, h] at hh
      have eqc : v * (↑u⁻¹ : ℤ_[p]) * ((p : ℤ_[p])^n * ↑u) = q*v := by
        calc
          _ = q*v*((↑u⁻¹ : ℤ_[p]) * ↑u) := by dsimp [q]; ring
          _ = _ := by simp
      rw [eqc, ← hv] at hh
      rw [← dec z]; exact A.add_mem (A.algebraMap_mem _) hh
  have sur : Function.Surjective f := by
    intro t
    obtain ⟨a,rfl⟩ := I.mkQ_surjective t
    refine ⟨a • b 1, ?_⟩
    change I.mkQ (b.coord 1 (a • b 1)) = I.mkQ a
    rw [map_smul,c1,smul_eq_mul,mul_one]
  change Module.length ℤ_[p] (O ⧸ A.toSubmodule) = _
  rw [he, (f.quotKerEquivOfSurjective sur).length_eq]
  have hi : IsLocalRing.maximalIdeal ℤ_[p] ^ n = I := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
  rw [← hi]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal ℤ_[p] n
