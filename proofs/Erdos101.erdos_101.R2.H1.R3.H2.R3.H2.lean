import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R3.H2.R3.H2`

First-coordinate fiber cap and Cauchy–Schwarz cubic cherry energy on `T₀`.
-/

open scoped BigOperators Classical

private lemma cauchy_schwarz_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  by_cases hs : s.card = 0
  · have hmt : s = ∅ := Finset.card_eq_zero.mp hs
    subst hmt
    simp
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    let avg : ℝ := (∑ x ∈ s, f x) / (s.card : ℝ)
    have hvar : 0 ≤ ∑ x ∈ s, (f x - avg) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hexp : ∑ x ∈ s, (f x - avg) ^ 2 =
        (∑ x ∈ s, f x ^ 2) - 2 * avg * (∑ x ∈ s, f x) + (s.card : ℝ) * avg ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      ring
    have havg : (s.card : ℝ) * avg = ∑ x ∈ s, f x := by
      dsimp [avg]
      field_simp [hpos.ne']
    have hmul_var : 0 ≤ (s.card : ℝ) * ((∑ x ∈ s, f x ^ 2) -
        2 * avg * (∑ x ∈ s, f x) + (s.card : ℝ) * avg ^ 2) :=
      mul_nonneg hpos.le (by linarith)
    have hid : (s.card : ℝ) * ((∑ x ∈ s, f x ^ 2) - 2 * avg * (∑ x ∈ s, f x) + (s.card : ℝ) * avg ^ 2) =
        (s.card : ℝ) * (∑ x ∈ s, f x ^ 2) - (∑ x ∈ s, f x) ^ 2 := by
      calc (s.card : ℝ) * ((∑ x ∈ s, f x ^ 2) - 2 * avg * (∑ x ∈ s, f x) + (s.card : ℝ) * avg ^ 2)
          = (s.card : ℝ) * (∑ x ∈ s, f x ^ 2) - 2 * ((s.card : ℝ) * avg) * (∑ x ∈ s, f x) +
              ((s.card : ℝ) * avg) ^ 2 := by ring
        _ = (s.card : ℝ) * (∑ x ∈ s, f x ^ 2) - (∑ x ∈ s, f x) ^ 2 := by rw [havg]; ring
    linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H2 := by
  intro η₀ hη₀ S T₀ hED hT₀
  have hcap : ∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card := by
    intro x
    have hinj : ∀ e₁ ∈ T₀.filter (fun e => e.1 = x), ∀ e₂ ∈ T₀.filter (fun e => e.1 = x),
        e₁.2.1 = e₂.2.1 → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hy
      rw [Finset.mem_filter] at he₁ he₂
      rcases e₁ with ⟨a₁, b₁, c₁⟩
      rcases e₂ with ⟨a₂, b₂, c₂⟩
      dsimp only at he₁ he₂ hy
      have ha : a₁ = a₂ := he₁.2.trans he₂.2.symm
      subst ha hy
      have hc : c₁ = c₂ := hED.3 he₁.1 he₂.1
      subst hc
      rfl
    have hle : (T₀.filter (fun e => e.1 = x)).card ≤ (Finset.univ : Finset S).card :=
      Finset.card_le_card_of_injOn (fun e => e.2.1) (fun _ _ => Finset.mem_univ _) hinj
    simpa using hle
  refine ⟨hcap, ?_⟩
  have hsum : ∑ x : S, (T₀.filter (fun e => e.1 = x)).card = T₀.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨_, he, _⟩; exact he
      · intro he; exact ⟨e.1, he, rfl⟩
    · intro x _ y _ hxy
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rw [Finset.mem_filter] at he₁ he₂
      exact hxy (he₁.2.symm.trans he₂.2)
  have hsum_real : η₀ * (S.card : ℝ) ^ 2 ≤
      ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) := by
    have hcast : (∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ)) = (T₀.card : ℝ) := by
      exact_mod_cast hsum
    linarith
  by_cases hS0 : S.card = 0
  · have hzero : η₀ ^ 2 * (S.card : ℝ) ^ 3 = 0 := by
      rw [hS0]
      norm_num
    have hnonneg : (0 : ℝ) ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hcs := cauchy_schwarz_finset (Finset.univ : Finset S)
      (fun x => ((T₀.filter (fun e => e.1 = x)).card : ℝ))
    have huniv : ((Finset.univ : Finset S).card : ℝ) = (S.card : ℝ) := by simp
    rw [huniv] at hcs
    have hsq_le : (η₀ * (S.card : ℝ) ^ 2) ^ 2 ≤
        (∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_real 2
    have hmul : (η₀ ^ 2 * (S.card : ℝ) ^ 3) * (S.card : ℝ) ≤
        (∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2) * (S.card : ℝ) := by
      calc (η₀ ^ 2 * (S.card : ℝ) ^ 3) * (S.card : ℝ)
          = (η₀ * (S.card : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ)) ^ 2 := hsq_le
        _ ≤ (S.card : ℝ) * ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := hcs
        _ = (∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2) * (S.card : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hSpos
