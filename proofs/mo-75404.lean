import OMAStatements.S_mo_75404
import Mathlib

/-!
# mo-75404: permutation matrices supported on a regular 0,1,2 matrix

AI-assisted (Claude). Credit @timlantin.

Sketch. A supported permutation with a entries equal to 1 contributes 2^(n-a) to the
permanent, and the chord bound n*2^(n-a) + (2^n-1)*a ≤ n*2^n holds for 0 ≤ a ≤ n.
By Birkhoff's theorem (Mathlib: exists_eq_sum_perm_of_mem_doublyStochastic) every positive
entry of a matrix with constant row and column sums lies on a supported permutation, so
the number of ones is at most the sum of a over supported permutations. Summing the chord
bound over supported permutations gives the claim.
-/

namespace OMA.P75404

open Finset

lemma chord (a b : ℕ) :
    (a + b) * 2 ^ b + (2 ^ (a + b) - 1) * a ≤ (a + b) * 2 ^ (a + b) := by
  have hX : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have hY : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [pow_add, Nat.sub_mul, one_mul]
  have key : (a + b) * 2 ^ b + 2 ^ a * 2 ^ b * a ≤ (a + b) * (2 ^ a * 2 ^ b) + a := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      simp
      nlinarith
    · have h1 : 0 ≤ ((b : ℤ) * 2 ^ b) * (2 ^ a - (a + 1)) := by
        apply mul_nonneg (by positivity)
        have : ((a : ℤ) + 1) ≤ 2 ^ a := by exact_mod_cast hX
        linarith
      have h2 : (a : ℤ) * 2 ^ b ≤ a * b * 2 ^ b := by
        have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
        have : (0 : ℤ) ≤ a * 2 ^ b := by positivity
        nlinarith
      zify
      nlinarith
  have hq : a ≤ 2 ^ a * 2 ^ b * a := Nat.le_mul_of_pos_left _ (by positivity)
  generalize (a + b) * 2 ^ b = p at *
  generalize 2 ^ a * 2 ^ b * a = q at *
  generalize (a + b) * (2 ^ a * 2 ^ b) = r at *
  omega

lemma cover {n c : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (hr : ∀ i, ∑ j, M i j = c) (hc : ∀ j, ∑ i, M i j = c) (i j : Fin n) (hij : 0 < M i j) :
    ∃ σ : Equiv.Perm (Fin n), (∀ k, 0 < M k (σ k)) ∧ σ i = j := by
  have hcpos : 0 < c := by
    have : M i j ≤ ∑ j', M i j' :=
      Finset.single_le_sum (f := fun j' => M i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hr i] at this
    omega
  have hcR : (0 : ℝ) < c := by exact_mod_cast hcpos
  let A : Matrix (Fin n) (Fin n) ℝ := fun a b => (M a b : ℝ) / c
  have hA : A ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun a b => div_nonneg (Nat.cast_nonneg _) hcR.le, fun a => ?_, fun b => ?_⟩
    · show ∑ b, (M a b : ℝ) / c = 1
      rw [← Finset.sum_div, ← Nat.cast_sum, hr a]
      exact div_self hcR.ne'
    · show ∑ a, (M a b : ℝ) / c = 1
      rw [← Finset.sum_div, ← Nat.cast_sum, hc b]
      exact div_self hcR.ne'
  obtain ⟨w, hw0, -, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  have hent : ∀ a b, (M a b : ℝ) / c =
      ∑ τ : Equiv.Perm (Fin n), if τ a = b then w τ else 0 := by
    intro a b
    have h := congrFun (congrFun hw a) b
    show A a b = _
    rw [← h]
    simp [Matrix.sum_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hpos : 0 < ∑ τ : Equiv.Perm (Fin n), if τ i = j then w τ else 0 := by
    rw [← hent]
    exact div_pos (by exact_mod_cast hij) hcR
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), 0 < (if σ i = j then w σ else 0) := by
    by_contra h
    push Not at h
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos fun τ _ => h τ))
  have hσij : σ i = j := by
    by_contra h
    simp [h] at hσ
  have hwσ : 0 < w σ := by simpa [hσij] using hσ
  refine ⟨σ, fun k => ?_, hσij⟩
  have h1 : w σ ≤ ∑ τ : Equiv.Perm (Fin n), if τ k = σ k then w τ else 0 := by
    have h := Finset.single_le_sum
      (f := fun τ : Equiv.Perm (Fin n) => if τ k = σ k then w τ else 0)
      (fun τ _ => by
        show 0 ≤ (if τ k = σ k then w τ else 0)
        split_ifs
        · exact hw0 τ
        · exact le_rfl) (Finset.mem_univ σ)
    simpa using h
  rw [← hent] at h1
  have h3 : (0 : ℝ) < M k (σ k) := by
    by_contra h0
    have h4 : (M k (σ k) : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    rw [h4] at h1
    simp at h1
    linarith
  exact_mod_cast h3

lemma term {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (h2 : ∀ i j, M i j ≤ 2)
    (σ : Equiv.Perm (Fin n)) :
    n * ∏ i, M i (σ i) + (2 ^ n - 1) *
        (if ∀ i, 0 < M i (σ i) then (univ.filter fun i => M i (σ i) = 1).card else 0)
      ≤ n * 2 ^ n * (if ∀ i, 0 < M i (σ i) then 1 else 0) := by
  split_ifs with h
  · have hp : ∏ i, M i (σ i) = 2 ^ (univ.filter fun i => ¬ M i (σ i) = 1).card := by
      rw [← Finset.prod_const, Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := h i
      have := h2 i (σ i)
      split_ifs <;> omega
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => M i (σ i) = 1)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have key := chord (univ.filter fun i => M i (σ i) = 1).card
      (univ.filter fun i => ¬ M i (σ i) = 1).card
    rw [hcard] at key
    rw [hp, mul_one]
    exact key
  · have hz : ∏ i, M i (σ i) = 0 := by
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by omega)
    simp [hz]

lemma ones_le {n c : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (hr : ∀ i, ∑ j, M i j = c) (hc : ∀ j, ∑ i, M i j = c) :
    OMA.S_mo_75404.ones M ≤ ∑ σ : Equiv.Perm (Fin n),
      (if ∀ i, 0 < M i (σ i) then (univ.filter fun i => M i (σ i) = 1).card else 0) := by
  unfold OMA.S_mo_75404.ones
  have hrew : ∀ σ : Equiv.Perm (Fin n),
      (if ∀ i, 0 < M i (σ i) then (univ.filter fun i => M i (σ i) = 1).card else 0)
        = ∑ i, if ((∀ k, 0 < M k (σ k)) ∧ M i (σ i) = 1) then 1 else 0 := by
    intro σ
    split_ifs with h
    · rw [Finset.card_filter]
      simp [h]
    · simp [h]
  simp_rw [hrew]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.card_filter, ← Finset.card_filter]
  refine Finset.card_le_card_of_surjOn (fun σ : Equiv.Perm (Fin n) => σ i) ?_
  intro j hj
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj
  obtain ⟨σ, hσ, rfl⟩ := cover M hr hc i j (by omega)
  refine ⟨σ, ?_, rfl⟩
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  exact ⟨hσ, hj⟩

end OMA.P75404

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_75404.main := by
  intro n c M h2 hr hc
  have hperm : M.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i, M i (σ i) := by
    rw [← Matrix.permanent_transpose]
    rfl
  have hcard : (OMA.S_mo_75404.supported M).card =
      ∑ σ : Equiv.Perm (Fin n), if ∀ i, 0 < M i (σ i) then 1 else 0 := by
    unfold OMA.S_mo_75404.supported
    rw [Finset.card_filter]
  rw [hperm, hcard]
  calc n * ∑ σ : Equiv.Perm (Fin n), ∏ i, M i (σ i) + (2 ^ n - 1) * OMA.S_mo_75404.ones M
      ≤ n * ∑ σ : Equiv.Perm (Fin n), ∏ i, M i (σ i) + (2 ^ n - 1) *
          ∑ σ : Equiv.Perm (Fin n), (if ∀ i, 0 < M i (σ i) then
            (univ.filter fun i => M i (σ i) = 1).card else 0) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (OMA.P75404.ones_le M hr hc)) _
    _ = ∑ σ : Equiv.Perm (Fin n), (n * ∏ i, M i (σ i) + (2 ^ n - 1) *
          (if ∀ i, 0 < M i (σ i) then (univ.filter fun i => M i (σ i) = 1).card else 0)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), n * 2 ^ n * (if ∀ i, 0 < M i (σ i) then 1 else 0) :=
        Finset.sum_le_sum fun σ _ => OMA.P75404.term M h2 σ
    _ = n * 2 ^ n * ∑ σ : Equiv.Perm (Fin n), if ∀ i, 0 < M i (σ i) then 1 else 0 := by
        rw [Finset.mul_sum]
