import OMAStatements.S_mo_301400
import Mathlib

namespace OMA.P301400

open SimpleGraph

theorem c5_facts : (∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1)) ∧
    (∀ i : Fin 5, ¬ (cycleGraph 5).Adj i (i + 1 + 1)) ∧ (∀ i : Fin 5, i ≠ i + 1 + 1) := by
  decide

theorem c5_dist (i : Fin 5) : (cycleGraph 5).dist i (i + 1 + 1) = 2 := by
  obtain ⟨ha, hna, hne⟩ := c5_facts
  have w : (cycleGraph 5).Walk i (i + 1 + 1) := Walk.cons (ha i) (Walk.cons (ha (i + 1)) Walk.nil)
  have hle : (cycleGraph 5).dist i (i + 1 + 1) ≤ 2 := by
    have := dist_le (Walk.cons (ha i) (Walk.cons (ha (i + 1)) Walk.nil))
    simpa using this
  have h0 : (cycleGraph 5).dist i (i + 1 + 1) ≠ 0 := by
    intro h
    rw [dist_eq_zero_iff_eq_or_not_reachable] at h
    rcases h with h | h
    · exact hne i h
    · exact h ⟨w⟩
  have h1 : (cycleGraph 5).dist i (i + 1 + 1) ≠ 1 := by
    rw [Ne, dist_eq_one_iff_adj]
    exact hna i
  omega

theorem key5 : ∀ b : Fin 5 → Bool, ∃ i : Fin 5, b i = b (i + 1) := by
  decide

theorem part1 : OMA.S_mo_301400.ArrowsI3 (cycleGraph 5) := by
  classical
  intro O hO
  obtain ⟨hOadj, hOiff⟩ := hO
  obtain ⟨ha, -, -⟩ := c5_facts
  obtain ⟨i, hi⟩ := key5 (fun j => decide (O j (j + 1)))
  by_cases h : O i (i + 1)
  · have h' : O (i + 1) (i + 1 + 1) := by
      rw [decide_eq_true h] at hi
      exact of_decide_eq_true hi.symm
    exact ⟨i, i + 1, i + 1 + 1, h, h', c5_dist i⟩
  · have hf : decide (O (i + 1) (i + 1 + 1)) = false := by
      rw [← hi]
      exact decide_eq_false h
    have h' : ¬ O (i + 1) (i + 1 + 1) := of_decide_eq_false hf
    have e1 : O (i + 1) i := by
      have := (hOiff i (i + 1) (ha i)).not.mp h
      exact not_not.mp this
    have e2 : O (i + 1 + 1) (i + 1) := by
      have := (hOiff (i + 1) (i + 1 + 1) (ha (i + 1))).not.mp h'
      exact not_not.mp this
    refine ⟨i + 1 + 1, i + 1, i, e2, e1, ?_⟩
    rw [dist_comm]
    exact c5_dist i

def mat6 (x0 x1 x2 x3 x4 x5 : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false, x0, x1, x2], ![x0, false, x3, x4], ![x1, x3, false, x5], ![x2, x4, x5, false]]

def perms : List (Fin 4 → Fin 4) := [
  ![0, 1, 2, 3],
  ![0, 1, 3, 2],
  ![0, 2, 1, 3],
  ![0, 2, 3, 1],
  ![0, 3, 1, 2],
  ![0, 3, 2, 1],
  ![1, 0, 2, 3],
  ![1, 0, 3, 2],
  ![1, 2, 0, 3],
  ![1, 2, 3, 0],
  ![1, 3, 0, 2],
  ![1, 3, 2, 0],
  ![2, 0, 1, 3],
  ![2, 0, 3, 1],
  ![2, 1, 0, 3],
  ![2, 1, 3, 0],
  ![2, 3, 0, 1],
  ![2, 3, 1, 0],
  ![3, 0, 1, 2],
  ![3, 0, 2, 1],
  ![3, 1, 0, 2],
  ![3, 1, 2, 0],
  ![3, 2, 0, 1],
  ![3, 2, 1, 0]]

theorem comb : ∀ x0 x1 x2 x3 x4 x5 : Bool, ∃ σ ∈ perms, (∀ i j : Fin 4, σ i = σ j → i = j) ∧
    ∀ a b c : Fin 4, mat6 x0 x1 x2 x3 x4 x5 a b = true → σ a < σ b →
      mat6 x0 x1 x2 x3 x4 x5 b c = true → σ b < σ c → mat6 x0 x1 x2 x3 x4 x5 a c = true := by
  decide +kernel

theorem part2 (k : ℕ) (hk : k < 5) (G : SimpleGraph (Fin k)) : ¬ OMA.S_mo_301400.ArrowsI3 G := by
  classical
  intro hG
  let f : Fin k → Fin 4 := Fin.castLE (by omega)
  have hf : Function.Injective f := Fin.castLE_injective _
  let A : Fin 4 → Fin 4 → Bool := fun i j => decide (∃ u v, f u = i ∧ f v = j ∧ G.Adj u v)
  have hsymm : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨u, v, hu, hv, h⟩
      exact ⟨v, u, hv, hu, h.symm⟩
    · rintro ⟨u, v, hu, hv, h⟩
      exact ⟨v, u, hv, hu, h.symm⟩
  have hirr : ∀ i, A i i = false := by
    intro i
    simp only [A, decide_eq_false_iff_not]
    rintro ⟨u, v, hu, hv, h⟩
    have : u = v := hf (hu.trans hv.symm)
    subst this
    exact absurd h G.irrefl
  have hmat : ∀ i j, A i j = mat6 (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3) (A 2 3) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hirr _ | exact hsymm _ _
  obtain ⟨σ, -, hσinj, hσ⟩ := comb (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3) (A 2 3)
  let O : Fin k → Fin k → Prop := fun u v => G.Adj u v ∧ σ (f u) < σ (f v)
  have hO : OMA.S_mo_301400.IsOrientation G O := by
    refine ⟨fun u v h => h.1, fun u v huv => ?_⟩
    have hne : σ (f u) ≠ σ (f v) := fun h => G.ne_of_adj huv (hf (hσinj _ _ h))
    constructor
    · rintro ⟨_, h⟩ ⟨_, h'⟩
      exact absurd (h.trans h') (lt_irrefl _)
    · intro h
      refine ⟨huv, ?_⟩
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact h1
      · exact absurd ⟨huv.symm, h1⟩ h
  obtain ⟨a, b, c, ⟨hab, hab'⟩, ⟨hbc, hbc'⟩, hd⟩ := hG O hO
  have h1 : A (f a) (f b) = true := decide_eq_true ⟨a, b, rfl, rfl, hab⟩
  have h2 : A (f b) (f c) = true := decide_eq_true ⟨b, c, rfl, rfl, hbc⟩
  rw [hmat] at h1
  rw [hmat] at h2
  have h3 := hσ _ _ _ h1 hab' h2 hbc'
  rw [← hmat] at h3
  obtain ⟨u, v, hu, hv, huv⟩ := of_decide_eq_true h3
  have e1 : u = a := hf hu
  have e2 : v = c := hf hv
  rw [e1, e2] at huv
  rw [dist_eq_one_iff_adj.mpr huv] at hd
  exact absurd hd (by norm_num)

end OMA.P301400

theorem OMA.solution : type_of% @OMA.S_mo_301400.main :=
  ⟨OMA.P301400.part1, fun k hk G => OMA.P301400.part2 k hk G⟩
