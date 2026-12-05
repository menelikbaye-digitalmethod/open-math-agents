import OMAStatements.S_mo_504646

/-!
RESEARCH ATTEMPT (local)
Remove the adjacencies incident with the first or last occurrence of a symbol.
Each of these two sets is separately two-colorable; only central switches between
crossing occurrence spans remain.
-/

namespace OMA.R_mo_504646_R1

open OMA.S_mo_504646

private theorem firstColor (m n : ℕ) (w : Fin m → Fin n) :
    ∃ c : Fin n → Bool, ∀ i j : Fin m, i.val + 1 = j.val →
      w i ≠ w j → (∀ k : Fin m, k < j → w k ≠ w j) → c (w i) ≠ c (w j) := by
  classical
  induction m with
  | zero =>
    exact ⟨fun _ => false, fun i => i.elim0⟩
  | succ m ih =>
    let pre : Fin m → Fin n := fun k => w k.castSucc
    let x : Fin n := w (Fin.last m)
    obtain ⟨c,hc⟩ := ih pre
    by_cases seen : ∃ k : Fin m, pre k = x
    · refine ⟨c, ?_⟩
      intro i j hij hne hj
      by_cases hlt : j.val < m
      · have hil : i.val < m := by omega
        let i' : Fin m := ⟨i.val,hil⟩
        let j' : Fin m := ⟨j.val,hlt⟩
        have hi' : i'.castSucc = i := by apply Fin.ext; rfl
        have hj' : j'.castSucc = j := by apply Fin.ext; rfl
        have hf := hc i' j' hij
        simp only [pre, hi', hj'] at hf
        apply hf hne
        intro k hk
        apply hj
        rw [← hj']
        exact hk
      · have hlast : j = Fin.last m := by apply Fin.ext; simp; omega
        obtain ⟨k,hk⟩ := seen
        exact False.elim (hj k.castSucc (by rw [hlast]; exact Fin.castSucc_lt_last k)
          (by simpa only [pre,x,hlast] using hk))
    · let d : Bool := if hm : 0 < m then !(c (pre ⟨m-1,by omega⟩)) else false
      let c' : Fin n → Bool := fun y => if y = x then d else c y
      have hagree (k : Fin m) : c' (pre k) = c (pre k) := by
        have hn : pre k ≠ x := fun h => seen ⟨k,h⟩
        simp [c',hn]
      refine ⟨c', ?_⟩
      intro i j hij hne hj
      by_cases hlt : j.val < m
      · have hil : i.val < m := by omega
        let i' : Fin m := ⟨i.val,hil⟩
        let j' : Fin m := ⟨j.val,hlt⟩
        have hi' : i'.castSucc = i := by apply Fin.ext; rfl
        have hj' : j'.castSucc = j := by apply Fin.ext; rfl
        have hf := hc i' j' hij
        simp only [pre, hi', hj'] at hf
        have hci := hagree i'
        have hcj := hagree j'
        simp only [pre, hi', hj'] at hci hcj
        rw [hci,hcj]
        apply hf hne
        intro k hk
        apply hj
        rw [← hj']
        exact hk
      · have hlast : j = Fin.last m := by apply Fin.ext; simp; omega
        have hm : 0 < m := by have h := j.isLt; omega
        let p : Fin m := ⟨m-1,by omega⟩
        have hp : p.castSucc = i := by apply Fin.ext; simp [p]; omega
        have hci := hagree p
        simp only [pre,hp] at hci
        have hx : w j = x := by simp only [x,hlast]
        rw [hci,hx]
        simp only [c', if_pos rfl]
        have hd : d = !(c (w i)) := by
          simp only [d,dif_pos hm]
          exact congrArg (fun k => !(c (w k))) hp
        rw [hd]
        cases c (w i) <;> decide

private theorem lastColor (m n : ℕ) (w : Fin m → Fin n) :
    ∃ c : Fin n → Bool, ∀ i j : Fin m, i.val + 1 = j.val →
      w i ≠ w j → (∀ k : Fin m, i < k → w k ≠ w i) → c (w i) ≠ c (w j) := by
  obtain ⟨c,hc⟩ := firstColor m n (fun k => w k.rev)
  refine ⟨c, ?_⟩
  intro i j hij hne hi
  have hrev : j.rev.val + 1 = i.rev.val := by
    simp only [Fin.val_rev]
    have h := j.isLt
    omega
  have hfirst : ∀ k : Fin m, k < i.rev → w k.rev ≠ w i := by
    intro k hk
    apply hi
    simp only [Fin.lt_def, Fin.val_rev] at hk ⊢
    have h := k.isLt
    have h' := i.isLt
    omega
  apply Ne.symm
  have hh := hc j.rev i.rev hrev
  simp only [Fin.rev_rev] at hh
  exact hh hne.symm hfirst

/-- First-predecessor and last-successor edges are always four-colorable,
even without the forbidden-alternation hypothesis. -/
def H1 : Prop :=
    ∀ (m n : ℕ) (word : Fin m → Fin n),
      ∃ color : Fin n → Fin 4, ∀ i j : Fin m,
        i.val + 1 = j.val → word i ≠ word j →
        ((∀ k : Fin m, k < j → word k ≠ word j) ∨
          (∀ k : Fin m, i < k → word k ≠ word i)) →
        color (word i) ≠ color (word j)

theorem boundary_color : H1 := by
  classical
  intro m n w
  obtain ⟨cf,hcf⟩ := firstColor m n w
  obtain ⟨cl,hcl⟩ := lastColor m n w
  let e := Fintype.equivFin (Bool × Bool)
  have he : Fintype.card (Bool × Bool) = 4 := by simp
  refine ⟨fun v => Fin.cast he (e (cf v, cl v)), ?_⟩
  intro i j hij hne hboundary hEq
  have hp : (cf (w i), cl (w i)) = (cf (w j), cl (w j)) :=
    e.injective ((Fin.cast_injective he) hEq)
  rcases hboundary with hf | hl
  · exact hcf i j hij hne hf (congrArg Prod.fst hp)
  · exact hcl i j hij hne hl (congrArg Prod.snd hp)

/-- The sole open condition concerns central switches: the right symbol
already occurred earlier, and the left symbol will occur again later.
In a word avoiding the forbidden five-letter alternation, these are exactly
the backwards adjacencies in a pair whose occurrence spans cross. -/
def H2 : Prop :=
    ∃ C : ℕ, 0 < C ∧ ∀ (m n : ℕ) (word : Fin m → Fin n), ¬ HasAlternation word →
      ∃ color : Fin n → Fin C, ∀ i j : Fin m,
        i.val + 1 = j.val → word i ≠ word j →
        (∃ k : Fin m, k < j ∧ word k = word j) →
        (∃ k : Fin m, i < k ∧ word k = word i) →
        color (word i) ≠ color (word j)

theorem main : H1 → H2 → type_of% @OMA.S_mo_504646.main := by
  classical
  intro hboundary h
  obtain ⟨C,hC,hcol⟩ := h
  let e := Fintype.equivFin (Fin C × Fin 4)
  have he : Fintype.card (Fin C × Fin 4) = C * 4 := by simp
  refine ⟨C*4,by omega, ?_⟩
  intro m n w halt
  obtain ⟨c,hc⟩ := hcol m n w halt
  obtain ⟨cb,hcb⟩ := hboundary m n w
  refine ⟨fun v => Fin.cast he (e (c v, cb v)), ?_⟩
  intro i j hij hne hEq
  have hp : (c (w i), cb (w i)) = (c (w j), cb (w j)) :=
    e.injective ((Fin.cast_injective he) hEq)
  by_cases hf : ∃ k : Fin m, k < j ∧ w k = w j
  · by_cases hl : ∃ k : Fin m, i < k ∧ w k = w i
    · exact hc i j hij hne hf hl (congrArg Prod.fst hp)
    · exact hcb i j hij hne (Or.inr (fun k hk h => hl ⟨k,hk,h⟩)) (congrArg Prod.snd hp)
  · exact hcb i j hij hne (Or.inl (fun k hk h => hf ⟨k,hk,h⟩)) (congrArg Prod.snd hp)

end OMA.R_mo_504646_R1
