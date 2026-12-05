import OMAStatements.S_mo_121754
import Mathlib

-- Credit: @ivillar

universe u

private lemma ex_perm (n s : ℕ) (X : Fin n → Fin n → ℕ) (hr : ∀ i, ∑ j, X i j = s + 1)
    (hc : ∀ j, ∑ i, X i j = s + 1) : ∃ τ : Equiv.Perm (Fin n), ∀ i, 1 ≤ X i (τ i) := by
  have hs : ((s : ℚ) + 1) ≠ 0 := by positivity
  have hm : (Matrix.of fun i j => (X i j : ℚ) / (s + 1)) ∈ doublyStochastic ℚ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ => by simp; positivity, fun i => ?_, fun j => ?_⟩
    · simp only [Matrix.of_apply]; rw [← Finset.sum_div, ← Nat.cast_sum, hr i]; push_cast; exact div_self hs
    · simp only [Matrix.of_apply]; rw [← Finset.sum_div, ← Nat.cast_sum, hc j]; push_cast; exact div_self hs
  obtain ⟨w, hw0, hw1, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  obtain ⟨τ, -, hτ⟩ := (Finset.sum_pos_iff_of_nonneg fun σ _ => hw0 σ).mp (by rw [hw1]; norm_num)
  refine ⟨τ, fun i => ?_⟩
  by_contra hlt
  have he := congrFun (congrFun hw i) (τ i)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, smul_eq_mul, Matrix.of_apply,
    show X i (τ i) = 0 by omega, Nat.cast_zero, zero_div] at he
  have hge := Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin n) => w σ * if σ i = τ i then (1 : ℚ) else 0)
    (fun σ _ => mul_nonneg (hw0 σ) (by split_ifs <;> norm_num)) (Finset.mem_univ τ)
  simp only [↓reduceIte, mul_one] at hge
  linarith

private lemma dec (n : ℕ) : ∀ (s : ℕ) (X : Fin n → Fin n → ℕ) (M : Type u) [Fintype M],
    Fintype.card M = s → (∀ i, ∑ j, X i j = s) → (∀ j, ∑ i, X i j = s) →
    ∃ σ : M → Equiv.Perm (Fin n),
      ∀ i j, (Finset.univ.filter fun m => σ m i = j).card = X i j := by
  intro s; induction s with
  | zero =>
    intro X M _ hM hr _
    have := Fintype.card_eq_zero_iff.mp hM
    exact ⟨fun _ => 1, fun i j => by rw [(Finset.sum_eq_zero_iff.mp (hr i)) j (Finset.mem_univ _)]; simp⟩
  | succ s ih =>
    classical
    intro X M _ hM hr hc
    obtain ⟨τ, hτ⟩ := ex_perm n s X hr hc
    obtain ⟨m0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card M)
    have hM' : Fintype.card {m : M // m ≠ m0} = s := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hM]; omega
    let X' (i j : Fin n) := X i j - if τ i = j then 1 else 0
    have hX' (i j : Fin n) : X' i j + (if τ i = j then 1 else 0) = X i j := by
      dsimp [X']; split_ifs with h <;> [have := h ▸ hτ i; skip] <;> omega
    have hr' (i : Fin n) : ∑ j, X' i j = s := by
      have h1 : ∑ j, (X' i j + if τ i = j then 1 else 0) = s + 1 := by
        rw [← hr i]; exact Finset.sum_congr rfl fun j _ => hX' i j
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at h1; simp at h1; exact h1
    have hc' (j : Fin n) : ∑ i, X' i j = s := by
      have h1 : ∑ i, (X' i j + if τ i = j then 1 else 0) = s + 1 := by
        rw [← hc j]; exact Finset.sum_congr rfl fun i _ => hX' i j
      have h2 : (∑ i, if τ i = j then 1 else 0) = 1 := by
        simpa using Equiv.sum_comp τ fun i => if i = j then (1 : ℕ) else 0
      rw [Finset.sum_add_distrib, h2] at h1; omega
    obtain ⟨σ', hσ'⟩ := ih X' {m : M // m ≠ m0} hM' hr' hc'
    let σ (m : M) : Equiv.Perm (Fin n) := if h : m = m0 then τ else σ' ⟨m, h⟩
    have h0 : σ m0 = τ := dif_pos rfl
    have hn (m : {m : M // m ≠ m0}) : σ m = σ' m := dif_neg m.2
    refine ⟨σ, fun i j => ?_⟩
    rw [Finset.card_filter, Fintype.sum_eq_add_sum_subtype_ne _ m0]
    have h1 : (∑ m : {m : M // m ≠ m0}, if σ m i = j then 1 else 0) = X' i j := by
      rw [← hσ' i j, Finset.card_filter]
      exact Finset.sum_congr rfl fun m _ => by rw [hn m]
    rw [h0, h1]; have := hX' i j; omega

theorem OMA.solution : type_of% @OMA.S_mo_121754.main := by
  classical
  intro n s X M _ hM hr hc
  obtain ⟨σ, hσ⟩ := dec n s X M hM hr hc
  exact ⟨fun i j => Finset.univ.filter fun m => σ m i = j, hσ,
    fun i m => ⟨σ m i, by simp, fun j hj => by simpa using Eq.symm (by simpa using hj)⟩,
    fun j m => ⟨(σ m).symm j, by simp, fun i hi => by
      have h : σ m i = j := by simpa using hi
      simp [← h]⟩⟩
