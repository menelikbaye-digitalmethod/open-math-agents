import OMAReductions.R_oeis_a122537_R1

-- Credit: @manolosake

open OMA.S_oeis_a122537

private def admissible (n : ℕ) (l : List ℕ) (m : ℕ) : Prop :=
  l.headD 0 < m ∧ n ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y

private instance (n : ℕ) (l : List ℕ) (m : ℕ) : Decidable (admissible n l m) := by
  unfold admissible
  infer_instance

private theorem terms_step {k v : ℕ} {l : List ℕ}
    (hl : terms k = l) (hv : admissible (k + 2) l v)
    (hmin : ∀ i : Fin v, ¬ admissible (k + 2) l i) :
    terms (k + 1) = v :: l := by
  rw [terms, hl]
  congr 1
  change sInf {m | admissible (k + 2) l m} = v
  apply le_antisymm (Nat.sInf_le hv)
  by_contra! h
  have hm : sInf {m | admissible (k + 2) l m} ∈ {m | admissible (k + 2) l m} :=
    Nat.sInf_mem ⟨v, hv⟩
  exact hmin ⟨_, h⟩ hm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a122537_R1.H1 := by
  have terms0 : terms 0 = [1] := rfl
  have terms1 : terms 1 = [4, 1] := terms_step terms0 (by decide) (by decide)
  have terms2 : terms 2 = [6, 4, 1] := terms_step terms1 (by decide) (by decide)
  have terms3 : terms 3 = [16, 6, 4, 1] := terms_step terms2 (by decide) (by decide)
  have terms4 : terms 4 = [25, 16, 6, 4, 1] := terms_step terms3 (by decide) (by decide)
  have terms5 : terms 5 = [30, 25, 16, 6, 4, 1] := terms_step terms4 (by decide) (by decide)
  have terms6 : terms 6 = [35, 30, 25, 16, 6, 4, 1] := terms_step terms5 (by decide) (by decide)
  have terms7 : terms 7 = [40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms6 (by decide) (by decide)
  have terms8 : terms 8 = [45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms7 (by decide) (by decide)
  have terms9 : terms 9 = [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms8 (by decide) (by decide)
  have terms10 : terms 10 = [110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms9 (by decide) (by decide)
  have terms11 : terms 11 = [120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms10 (by decide) (by decide)
  have terms12 : terms 12 = [143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms11 (by decide) (by decide)
  have terms13 : terms 13 = [154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms12 (by decide) (by decide)
  have terms14 : terms 14 = [180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms13 (by decide) (by decide)
  have terms15 : terms 15 = [192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms14 (by decide) (by decide)
  have terms16 : terms 16 = [204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms15 (by decide) (by decide)
  have terms17 : terms 17 = [216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms16 (by decide) (by decide)
  have terms18 : terms 18 = [228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms17 (by decide) (by decide)
  have terms19 : terms 19 = [260, 228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := terms_step terms18 (by decide) (by decide)
  intro n hn h20
  interval_cases n <;> simp only [a, Nat.reduceSub, terms0, terms1, terms2, terms3, terms4, terms5, terms6, terms7, terms8, terms9, terms10, terms11, terms12, terms13, terms14, terms15, terms16, terms17, terms18, terms19, List.headD_cons] <;> decide
