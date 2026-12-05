import OMAStatements.S_mo_67078
import Mathlib
open OMA.S_mo_67078
private def lattice : AddSubgroup ℂ where
  carrier := {z | (∃ m : ℤ, z.re = m) ∧ ∃ n : ℤ, z.im = n}
  zero_mem' := by exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨⟨m,hm⟩,⟨n,hn⟩⟩ ⟨⟨j,hj⟩,⟨k,hk⟩⟩
    exact ⟨⟨m+j, by simp [hm,hj]⟩, ⟨n+k, by simp [hn,hk]⟩⟩
  neg_mem' := by
    rintro x ⟨⟨m,hm⟩,⟨n,hn⟩⟩
    exact ⟨⟨-m, by simp [hm]⟩, ⟨-n, by simp [hn]⟩⟩
private theorem closeInt (j m : ℤ) (h : -(1:ℝ) < (j:ℝ)-m ∧ (j:ℝ)-m < 1) : j=m := by
  have a : -1 < j-m := by exact_mod_cast h.1
  have b : j-m < 1 := by exact_mod_cast h.2
  omega
private theorem disc : DiscreteTopology lattice := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  rw [Metric.isOpen_iff]
  intro w hw
  change w = x at hw
  subst w
  refine ⟨1, zero_lt_one, ?_⟩
  intro y hy
  change dist (y:ℂ) (x:ℂ) < 1 at hy
  rw [dist_eq_norm] at hy
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := x.property
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := y.property
  have hr := lt_of_le_of_lt (Complex.abs_re_le_norm ((y:ℂ)-x)) hy
  have hi := lt_of_le_of_lt (Complex.abs_im_le_norm ((y:ℂ)-x)) hy
  simp only [Complex.sub_re, Complex.sub_im, hm, hn, hj, hk, abs_lt] at hr hi
  apply Subtype.ext
  exact Complex.ext (by rw [hj, hm, closeInt j m hr]) (by rw [hk, hn, closeInt k n hi])
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67078.main) := by
  intro h
  obtain ⟨p,hp,-⟩ := h lattice disc 1 (by
    rintro z ⟨k,rfl⟩
    exact ⟨⟨k,by simp⟩,⟨0,by simp⟩⟩) (by
    intro t ht
    obtain ⟨⟨k,hk⟩,-⟩ := ht
    refine ⟨k, ?_⟩
    simp at hk
    simp [hk])
  have hi : Complex.I ∈ lattice := ⟨⟨0,by simp⟩,⟨1,by simp⟩⟩
  have hz := hp Complex.I (by unfold OMA.S_mo_67078.translate; rw [one_mul, (QuotientAddGroup.eq_zero_iff _).2 hi, zero_add])
  obtain ⟨k,hk⟩ := hz
  simpa using congrArg Complex.im hk
