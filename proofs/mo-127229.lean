import OMAStatements.S_mo_127229
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_127229.main := by
  intro V _ G k c hk _ _ hadj S hS
  by_contra hcon
  push_neg at hcon
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp hcon
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd
  have cyc : ∀ i j : Fin k, i ≠ j → c i ∈ S → c j ∈ S → OMA.S_mo_127229.CycAdj k i j := by
    intro i j hij hi hj
    by_contra hn
    exact hS _ hi _ hj ((hadj i j hij).mpr hn)
  have h1 := cyc a b hab ha hb
  have h2 := cyc a d had ha hd
  have h3 := cyc b d hbd hb hd
  unfold OMA.S_mo_127229.CycAdj at h1 h2 h3
  have va := a.isLt; have vb := b.isLt; have vd := d.isLt
  have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  have had' : (a : ℕ) ≠ d := fun h => had (Fin.ext h)
  have hbd' : (b : ℕ) ≠ d := fun h => hbd (Fin.ext h)
  omega
