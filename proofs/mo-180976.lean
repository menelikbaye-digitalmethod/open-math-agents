import OMAStatements.S_mo_180976
import Mathlib
open OMA.S_mo_180976 BigOperators
private theorem affine {k N : ℕ} (G : SimpleGraph (V k)) [DecidableRel G.Adj] (v : Fin k) (w : Other G v → Fin N) (t : ℤ) : (minor G v w t).det = (minor G v w 0).det + t*((minor G v w 1).det-(minor G v w 0).det) := by
  let A := minor G v w 0
  let r : Fin k → ℤ := Pi.single v 1
  have eqM (s : ℤ) : minor G v w s = A.updateRow v (A v + s • r) := by
    ext i j
    by_cases hi : i = v
    · subst i
      by_cases hj : j = v
      · subst j; simp [A,r,Matrix.updateRow, Function.update,minor]
      · have hji : v ≠ j := Ne.symm hj
        simp [A,r,Matrix.updateRow, Function.update,minor, hj, hji]
    · simp [A,r,Matrix.updateRow, Function.update,minor, hi]
  have expand (s : ℤ) : (minor G v w s).det = A.det + s*(A.updateRow v r).det := by
    rw [eqM, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    simp
  rw [expand t, expand 1]
  dsimp [A]; ring
private theorem countHits (N : ℕ) (b a x : ℤ) : hits N b a x = (Finset.univ.filter fun u : Fin N => b + (u.val+1)*a = x).card := by
  by_cases ha : a = 0
  · subst a
    by_cases h : x = b
    · simp [hits, h]
    · simp [hits, h, Ne.symm h]
  by_cases h : a ∣ x-b ∧ 1 ≤ (x-b)/a ∧ (x-b)/a ≤ N
  · let u : Fin N := ⟨((x-b)/a-1).toNat, by omega⟩
    have hu : (u.val : ℤ)+1 = (x-b)/a := by dsimp [u]; omega
    have hh : (x-b)/a*a = x-b := Int.ediv_mul_cancel h.1
    have he : (Finset.univ.filter fun z : Fin N => b + (z.val+1)*a = x) = {u} := by
      ext z; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]; constructor
      · intro hz; have he : ((z.val : ℤ)+1)*a = (u.val+1)*a := by rw [hu,hh]; omega
        have hc := mul_right_cancel₀ ha he; apply Fin.ext; omega
      · rintro rfl; rw [hu,hh]; omega
    simp [hits,ha,h,he]
  · have he (u : Fin N) : ¬ b + ((u.val : ℤ)+1)*a = x := by
      intro e; apply h; have hh : x-b = ((u.val : ℤ)+1)*a := by omega
      rw [hh]; simp [ha]
    simp [hits,ha,h,he]
theorem OMA.solution : type_of% @OMA.S_mo_180976.main := by
  intro k N hk hN G inst hG hbi v hv
  let f := fun p : (Other G v → Fin N) × Fin N => (minor G v p.1 (p.2.val+1)).det
  have val (x : ℤ) : x ∈ values (N:=N) G v ↔ ∃ (w : Other G v → Fin N) (u : Fin N), (minor G v w (u.val+1)).det = x := by
    simp only [values, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, ← affine]
  have fr (x : ℤ) : freq (N:=N) G v x = (Finset.univ.filter fun p => f p = x).card := by
    simp only [freq, countHits, ← affine]
    have H := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ.filter fun p : (Other G v → Fin N) × Fin N => f p = x))
      (t := (Finset.univ : Finset (Other G v → Fin N))) Prod.fst
    simp only [Finset.mem_univ, Finset.filter_true] at H
    rw [← H]
    apply Finset.sum_congr rfl
    intro w hw
    apply Finset.card_bij (fun u _ => (w,u))
    · intro u hu; simpa [f] using hu
    · intro u hu u' hu' he; exact congrArg Prod.snd he
    · rintro ⟨w',u⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ,true_and] at h
      obtain ⟨he,rfl⟩ := h
      exact ⟨u,by simpa [f] using he,rfl⟩
  refine ⟨val,fr,?_⟩
  simp_rw [fr]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have allp (p) : f p ∈ values G v := (val _).2 ⟨p.1,p.2,rfl⟩
  simp [allp]
  have hc : Fintype.card (Other G v) + 1 = G.edgeFinset.card := by
    have hd : d v ∈ G.edgeFinset := by simpa [d] using hv
    have he : Fintype.card (Other G v) = (G.edgeFinset.erase (d v)).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp [and_comm]
    rw [he,Finset.card_erase_of_mem hd]; have := Finset.card_pos.mpr ⟨_,hd⟩; omega
  rw [← hc,pow_succ]
