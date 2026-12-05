import OMAStatements.S_arxiv_1906_06657

open scoped BigOperators

namespace OMA.S_arxiv_1906_06657

private theorem weighted_update {k : ℕ} {R : Type*} [CommRing R]
    (a x : Fin k → R) (i : Fin k) (y : R) :
    (∑ j, a j * Function.update x i y j) =
      (∑ j, a j * x j) + a i * (y - x i) := by
  classical
  have h :
      (∑ j ∈ Finset.univ.erase i, a j * Function.update x i y j) =
        ∑ j ∈ Finset.univ.erase i, a j * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have h₁ := Finset.sum_erase_add (s := Finset.univ) (fun j => a j * Function.update x i y j)
    (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add (s := Finset.univ) (fun j => a j * x j)
    (Finset.mem_univ i)
  rw [h, Function.update_self] at h₁
  rw [← h₁, ← h₂]
  ring

end OMA.S_arxiv_1906_06657

open OMA.S_arxiv_1906_06657 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1906_06657.main := by
  intro k p _ hkp hp w S hS α β hcopy
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨x, slot, y, hdiff, he⟩ := hcopy
  let weight (i : Fin k) : ℕ := (w i).val + 1
  let m (j : Fin 3) : ℤ := weight (slot j)
  let u : ZMod p := α - ∑ i, x i
  let v : ZMod p := (∑ i, (weight i : ZMod p) * x i) - β
  have hu (j : Fin 3) : y j - x (slot j) = u := by
    have h := weighted_update (fun _ => (1 : ZMod p)) x (slot j) (y j)
    simp only [one_mul] at h
    rw [(he j).1] at h
    dsimp [u]
    linear_combination -h
  have hy (j : Fin 3) : ∃ s ∈ S, v + (m j : ZMod p) * u = s := by
    obtain ⟨s, hs, hsum⟩ := (he j).2
    have h := weighted_update (fun i => (weight i : ZMod p)) x (slot j) (y j)
    change (∑ i, (weight i : ZMod p) * Function.update x (slot j) (y j) i) = s + β at hsum
    rw [hu j, hsum] at h
    refine ⟨s, hs, ?_⟩
    dsimp [v, m]
    push_cast
    linear_combination -h
  have wlo (i : Fin k) : 1 ≤ weight i := by dsimp [weight]; omega
  have whi (i : Fin k) : weight i ≤ k := by
    have := (w i).isLt
    dsimp [weight]
    omega
  have winj : Function.Injective weight := by
    intro i j h
    apply w.injective
    apply Fin.ext
    exact Nat.add_right_cancel h
  have coef {i j : Fin 3} (hij : i ≠ j) :
      -(k : ℤ) ≤ m i - m j ∧ m i - m j ≤ k ∧ m i - m j ≠ 0 := by
    have hne : weight (slot i) ≠ weight (slot j) :=
      fun h => hij (slot.injective (winj h))
    have := wlo (slot i)
    have := wlo (slot j)
    have := whi (slot i)
    have := whi (slot j)
    dsimp [m]
    omega
  obtain ⟨s, hs, h₀⟩ := hy 0
  obtain ⟨t, ht, h₁⟩ := hy 1
  obtain ⟨r, hr, h₂⟩ := hy 2
  obtain ⟨hst, _⟩ := hS (m 2 - m 1) (m 0 - m 2) (m 1 - m 0)
    (coef (by decide)) (coef (by decide)) (coef (by decide)) s t r hs ht hr
    (by push_cast; ring)
    (by rw [← h₀, ← h₁, ← h₂]; push_cast; ring)
  have hne : (m 0 : ZMod p) ≠ (m 1 : ZMod p) := by
    intro h
    change ((weight (slot 0) : ℤ) : ZMod p) = ((weight (slot 1) : ℤ) : ZMod p) at h
    push_cast at h
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [Nat.mod_eq_of_lt ((whi _).trans_lt hkp), Nat.mod_eq_of_lt ((whi _).trans_lt hkp)] at hm
    exact (by decide : (0 : Fin 3) ≠ 1) (slot.injective (winj hm))
  have hprod : ((m 0 : ZMod p) - (m 1 : ZMod p)) * u = 0 := by
    linear_combination h₀ - h₁ + hst
  have hz := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  exact hdiff 0 (sub_eq_zero.mp ((hu 0).trans hz))
