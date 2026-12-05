import OMAStatements.S_mo_16477

open Bundle
open scoped Manifold Topology

theorem OMA.solution : type_of% @OMA.S_mo_16477.main := by
  intro E _ _ _ H _ I M _ _ _ _ _ cov compatible torsion ι e x smooth gram i j k
  let Γ := fun a b c : ι => inner ℝ (cov (fun y => e y b) x (e x a)) (e x c)
  let C := fun a b c : ι => inner ℝ
    (VectorField.mlieBracket I (fun y => e y a) (fun y => e y b) x) (e x c)
  have metric (a b c : ι) : Γ a b c + Γ a c b = 0 := by
    have h := compatible.mvfderiv_inner_eq (fun y => e y a) (smooth b) (smooth c)
    have hzero : mvfderiv I (fun y => inner ℝ (e y b) (e y c)) x = 0 := by
      unfold mvfderiv
      rw [(gram b c).mfderiv_eq (I := I) (I' := 𝓘(ℝ))]
      simp [mfderiv_const]
    rw [hzero, ContinuousLinearMap.zero_apply] at h
    change 0 = Γ a b c + inner ℝ (e x b) (cov (fun y => e y c) x (e x a)) at h
    rw [real_inner_comm _ (e x b)] at h
    exact h.symm
  have bracket (a b c : ι) : C a b c = Γ a b c - Γ b a c := by
    have t := (cov.torsion_eq_zero_iff.mp torsion) (smooth a) (smooth b)
    simpa [C, Γ, ← t, inner_sub_left]
  change Γ i j k = (C i j k - C i k j - C j k i) / 2
  rw [bracket, bracket, bracket]
  linarith [metric i j k, metric j i k, metric k i j]
