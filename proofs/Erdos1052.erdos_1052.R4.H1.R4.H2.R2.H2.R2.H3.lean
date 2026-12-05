import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2.R2
-- Credit: @josusanmartin
-- Cutting a chain at its marked elements leaves unmarked runs that are chains of length at most A, at most one more run than marks.

lemma oma_run_le (r : ℕ → ℕ → Prop) (mark : ℕ → Bool) (S : Finset ℕ) (A : ℕ)
    (hA : ∀ t : List ℕ, (∀ p ∈ t, p ∈ S) → t.IsChain r → (∀ p ∈ t, mark p = false) → t.length ≤ A)
    (l : List ℕ) (hS : ∀ p ∈ l, p ∈ S) (hc : l.IsChain r) :
    (l.takeWhile (fun p => !mark p)).length ≤ A := by
  have he : l.takeWhile (fun p => !mark p) ++ l.dropWhile (fun p => !mark p) = l :=
    List.takeWhile_append_dropWhile
  apply hA
  · intro p hp
    exact hS p (he ▸ List.mem_append_left _ hp)
  · have hc2 : (l.takeWhile (fun p => !mark p) ++ l.dropWhile (fun p => !mark p)).IsChain r := by
      rw [he]
      exact hc
    exact hc2.left_of_append
  · intro p hp
    have h := List.mem_takeWhile_imp hp
    simpa using h

lemma oma_chain_aux (r : ℕ → ℕ → Prop) (mark : ℕ → Bool) (S : Finset ℕ) (A : ℕ)
    (hA : ∀ t : List ℕ, (∀ p ∈ t, p ∈ S) → t.IsChain r → (∀ p ∈ t, mark p = false) → t.length ≤ A) :
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) → l.IsChain r →
    l.length ≤ (l.filter mark).length * (A + 1) + (l.takeWhile (fun p => !mark p)).length := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
    intro hS hc
    have hS' : ∀ p ∈ l, p ∈ S := fun p hp => hS p (List.mem_cons_of_mem a hp)
    have hc' : l.IsChain r := hc.tail
    have h1 := ih hS' hc'
    have h2 := oma_run_le r mark S A hA l hS' hc'
    cases hm : mark a with
    | true =>
      simp only [List.filter_cons, hm, List.takeWhile_cons, List.length_cons, if_true]
      simp
      nlinarith
    | false =>
      simp only [List.filter_cons, hm, List.takeWhile_cons, List.length_cons]
      simp
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2.H3 := by
  intro r mark S A hA l hS hc
  have h1 := oma_chain_aux r mark S A hA l hS hc
  have h2 := oma_run_le r mark S A hA l hS hc
  nlinarith
