import OMAStatements.S_mo_456046
import Mathlib

open OMA.S_mo_456046

private theorem decomp {V : Type*} [AddCommGroup V] [Module ℂ V] {A : EndC V}
    (h : Split A) (x : V) : ∃ u ∈ A.eigenspace Complex.I, ∃ v ∈ A.eigenspace (-Complex.I), u + v = x := by
  apply Submodule.mem_sup.mp
  rw [h.sup_eq_top]
  trivial

private theorem calcIJ {V : Type*} [AddCommGroup V] [Module ℂ V] {I J : EndC V}
    {u v a b x : V} (hu : u ∈ J.eigenspace Complex.I) (hv : v ∈ J.eigenspace (-Complex.I))
    (hx : u + v = x) (ha : a ∈ I.eigenspace Complex.I) (hb : b ∈ I.eigenspace (-Complex.I))
    (hd : a + b = u - v) : I (J x) = b - a := by
  rw [Module.End.mem_eigenspace_iff] at hu hv ha hb
  have hj : J x = Complex.I • (u - v) := by rw [← hx, map_add, hu, hv, smul_sub, neg_smul, sub_eq_add_neg]
  rw [hj, map_smul, ← hd, map_add, ha, hb, smul_add, smul_smul, smul_smul]
  simp [Complex.I_mul_I, sub_eq_add_neg, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_456046.main := by
  intro V _ _ _ _ I J K hsq hI hJ hK
  have kk := hsq K (by simp)
  have test (x : V) (t : ℂ) : x ∈ Slice I J t ↔ I (J x) = t • x := by
    constructor
    · rintro ⟨u, hu, v, hv, hx, a, ha, b, hb, hd, ht⟩
      exact (calcIJ hu hv hx ha hb hd).trans ht
    · intro h
      obtain ⟨u, hu, v, hv, hx⟩ := decomp hJ x
      obtain ⟨a, ha, b, hb, hd⟩ := decomp hI (u-v)
      exact ⟨u, hu, v, hv, hx, a, ha, b, hb, hd, (calcIJ hu hv hx ha hb hd).symm.trans h⟩
  constructor
  · intro h t _
    ext x
    have he := h (K x)
    rw [kk, map_neg, map_neg, neg_inj] at he
    rw [test, he]
    exact Module.End.mem_eigenspace_iff
  · intro h x
    have he (t : ℂ) (ht : t ∈ ({Complex.I, -Complex.I} : Set ℂ)) (y : V) (hy : y ∈ K.eigenspace t) : I (J y) = K y := by
      have hz : y ∈ Slice I J t := (h t ht) ▸ hy
      exact ((test y t).mp hz).trans (Module.End.mem_eigenspace_iff.mp hy).symm
    obtain ⟨u, hu, v, hv, huv⟩ := decomp hK (K x)
    calc
      I (J (K x)) = I (J (u + v)) := by rw [huv]
      _ = K u + K v := by rw [map_add, map_add, he _ (by simp) u hu, he _ (by simp) v hv]
      _ = -x := by rw [← map_add, huv, kk]
