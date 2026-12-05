import OMAStatements.S_mo_369168
import Mathlib

namespace OMA.P369168

open OMA.S_mo_369168

/-- Reachability in at most `k` steps, as a Boolean computation. -/
def reach (E : Finset (Fin 6 × Fin 6)) : ℕ → Fin 6 → Fin 6 → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v => decide (u = v) || decide (∃ w : Fin 6, (u, w) ∈ E ∧ reach E k w v = true)

theorem reach_sound (E : Finset (Fin 6 × Fin 6)) :
    ∀ (k : ℕ) (u v : Fin 6), reach E k u v = true →
      Relation.ReflTransGen (fun a b => (a, b) ∈ E) u v := by
  intro k
  induction k with
  | zero =>
    intro u v h
    simp only [reach, decide_eq_true_eq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro u v h
    simp only [reach, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨w, hw, hr⟩
    · subst h
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hw (ih w v hr)

theorem sc_of (E : Finset (Fin 6 × Fin 6)) (h : ∀ u v : Fin 6, reach E 5 u v = true) :
    StronglyConnected E := fun u v => reach_sound E 5 u v (h u v)

/-- No closed walk of length 6 with pairwise different vertices. -/
def NoCyc (E : Finset (Fin 6 × Fin 6)) : Prop :=
  ∀ a : Fin 6, ∀ b : Fin 6, (a, b) ∈ E → ∀ c : Fin 6, (b, c) ∈ E → ∀ d : Fin 6, (c, d) ∈ E →
    ∀ e : Fin 6, (d, e) ∈ E → ∀ g : Fin 6, (e, g) ∈ E → (g, a) ∈ E →
      a = c ∨ a = d ∨ a = e ∨ b = d ∨ b = e ∨ b = g ∨ c = e ∨ c = g ∨ d = g

/-- The same check as a Boolean computation. -/
def noCycB (E : Finset (Fin 6 × Fin 6)) : Bool :=
  (List.finRange 6).all fun a => (List.finRange 6).all fun b => !decide ((a, b) ∈ E) ||
    (List.finRange 6).all fun c => !decide ((b, c) ∈ E) ||
    (List.finRange 6).all fun d => !decide ((c, d) ∈ E) ||
    (List.finRange 6).all fun e => !decide ((d, e) ∈ E) ||
    (List.finRange 6).all fun g => !decide ((e, g) ∈ E) || !decide ((g, a) ∈ E) ||
      decide (a = c ∨ a = d ∨ a = e ∨ b = d ∨ b = e ∨ b = g ∨ c = e ∨ c = g ∨ d = g)

theorem noCyc_of (E : Finset (Fin 6 × Fin 6)) (h : noCycB E = true) : NoCyc E := by
  intro a b hab c hbc d hcd e hde g heg hga
  unfold noCycB at h
  rw [List.all_eq_true] at h
  have h := h a (List.mem_finRange a)
  rw [List.all_eq_true] at h
  have h := h b (List.mem_finRange b)
  simp only [hab, decide_true, Bool.not_true, Bool.false_or] at h
  rw [List.all_eq_true] at h
  have h := h c (List.mem_finRange c)
  simp only [hbc, decide_true, Bool.not_true, Bool.false_or] at h
  rw [List.all_eq_true] at h
  have h := h d (List.mem_finRange d)
  simp only [hcd, decide_true, Bool.not_true, Bool.false_or] at h
  rw [List.all_eq_true] at h
  have h := h e (List.mem_finRange e)
  simp only [hde, decide_true, Bool.not_true, Bool.false_or] at h
  rw [List.all_eq_true] at h
  have h := h g (List.mem_finRange g)
  simp only [heg, hga, decide_true, Bool.not_true, Bool.false_or] at h
  exact of_decide_eq_true h

theorem noham_of (E : Finset (Fin 6 × Fin 6)) (h : NoCyc E) : ¬ HasHamiltonCycle E := by
  rintro ⟨f, hf, hE⟩
  have r0 : finRotate 6 (0 : Fin 6) = 1 := by decide
  have r1 : finRotate 6 (1 : Fin 6) = 2 := by decide
  have r2 : finRotate 6 (2 : Fin 6) = 3 := by decide
  have r3 : finRotate 6 (3 : Fin 6) = 4 := by decide
  have r4 : finRotate 6 (4 : Fin 6) = 5 := by decide
  have r5 : finRotate 6 (5 : Fin 6) = 0 := by decide
  have e0 := hE 0
  have e1 := hE 1
  have e2 := hE 2
  have e3 := hE 3
  have e4 := hE 4
  have e5 := hE 5
  rw [r0] at e0
  rw [r1] at e1
  rw [r2] at e2
  rw [r3] at e3
  rw [r4] at e4
  rw [r5] at e5
  have key := h (f 0) (f 1) e0 (f 2) e1 (f 3) e2 (f 4) e3 (f 5) e4 e5
  have inj := hf.1
  have ne : ∀ i j : Fin 6, i ≠ j → f i ≠ f j := fun i j hij hfe => hij (inj hfe)
  rcases key with k | k | k | k | k | k | k | k | k
  · exact ne 0 2 (by decide) k
  · exact ne 0 3 (by decide) k
  · exact ne 0 4 (by decide) k
  · exact ne 1 3 (by decide) k
  · exact ne 1 4 (by decide) k
  · exact ne 1 5 (by decide) k
  · exact ne 2 4 (by decide) k
  · exact ne 2 5 (by decide) k
  · exact ne 3 5 (by decide) k

theorem nw_of (E : Finset (Fin 6 × Fin 6)) (a b c d : ℕ)
    (ho : outSeq E = [2, 2, 2, 4, a, b]) (hi : inSeq E = [2, 2, 2, 4, c, d]) :
    NashWilliamsCondition E := by
  intro i h1 h2
  have h3 : i = 1 ∨ i = 2 := by omega
  rcases h3 with rfl | rfl
  · constructor <;> left <;> simp [dPlus, dMinus, ho, hi]
  · constructor <;> right <;> simp [dPlus, dMinus, ho, hi]

theorem cex_of (E : Finset (Fin 6 × Fin 6)) (a b c d : ℕ)
    (hs : ∀ u v : Fin 6, reach E 5 u v = true)
    (ho : outSeq E = [2, 2, 2, 4, a, b]) (hi : inSeq E = [2, 2, 2, 4, c, d])
    (hn : NoCyc E) : IsCounterexample E :=
  ⟨by norm_num, sc_of E hs, nw_of E a b c d ho hi, noham_of E hn⟩

theorem c1 : IsCounterexample g1 :=
  cex_of g1 4 4 4 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (noCyc_of _ (by decide +kernel))

theorem c2 : IsCounterexample g2 :=
  cex_of g2 4 5 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (noCyc_of _ (by decide +kernel))

theorem c3 : IsCounterexample g3 :=
  cex_of g3 4 4 4 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (noCyc_of _ (by decide +kernel))

end OMA.P369168

theorem OMA.solution : type_of% @OMA.S_mo_369168.main :=
  ⟨OMA.P369168.c1, OMA.P369168.c2, OMA.P369168.c3⟩
