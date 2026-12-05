import OMAStatements.S_arxiv_2111_02974
import Mathlib

/-!
Proof of Theorem 1.1 of arXiv:2111.02974 (Kunisky): `K(2^k) ≥ 2^(-k/2) + ∑_{a=1}^{k} 2^(-a/2)`,
hence `K ≥ 1 + √2`.

The matrices are the normalized Haar matrices `Â_{T_k}` of the paper, built recursively: rows
`ι × Bool`, columns `κ ⊕ ι`, with `A'((s, b), inl c) = A(s, c)/√2` and
`A'((s, b), inr s') = ±1/√2` if `s = s'` (sign `-` for `b = true`) and `0` otherwise. Every
column keeps ℓ² norm at most 1. Instead of the unsatisfiability argument we prove the bound by
induction: given a sign vector, the row `s` that works for the old columns has row sum `v` with
`|v| ≥ δ k`; one of the two rows `(s, b)` adds `±1/√2` with the sign of `v`, giving
`|·| = (|v| + 1)/√2 ≥ (δ k + 1)/√2 = δ (k + 1)`. The closed form
`δ k = 1 + √2 - √2 · 2^(-k/2)` gives the limit `1 + √2`.
-/

namespace OMA.P_arxiv_2111_02974

open Matrix Finset Classical

/-- The bound `2^(-k/2) + ∑_{a=1}^{k} 2^(-a/2)` of Theorem 1.1. -/
noncomputable def δ (k : ℕ) : ℝ := (1 / √2) ^ k + ∑ a ∈ Finset.Icc 1 k, (1 / √2) ^ a

lemma sqrt2_mul : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma δ_closed (k : ℕ) : δ k = 1 + √2 - √2 * (1 / √2) ^ k := by
  have h0 : (0 : ℝ) < √2 := by positivity
  have hr : √2 * (1 / √2) = 1 := by field_simp
  have h2r : 2 * (1 / √2) = √2 := by
    have := sqrt2_mul
    field_simp
    nlinarith [this]
  simp only [δ]
  generalize 1 / √2 = r at hr h2r ⊢
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    linear_combination ih + r ^ k * h2r + r ^ k * hr

lemma δ_succ (k : ℕ) : δ (k + 1) = (δ k + 1) / √2 := by
  have h0 : (0 : ℝ) < √2 := by positivity
  have hr : √2 * (1 / √2) = 1 := by field_simp
  rw [δ_closed, δ_closed, pow_succ, eq_div_iff h0.ne']
  have h2 := sqrt2_mul
  generalize 1 / √2 = r at hr ⊢
  linear_combination h2 - r ^ k * √2 * hr

lemma step (v t d : ℝ) (hd : d ≤ |v|) (ht : 0 ≤ v * t) (ht1 : |t| = 1) :
    (d + 1) / √2 ≤ |v / √2 + t / √2| := by
  have h0 : (0 : ℝ) < √2 := by positivity
  rw [← add_div, abs_div, abs_of_pos h0]
  apply div_le_div_of_nonneg_right _ h0.le
  rcases abs_cases v with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases (v + t) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases (abs_eq (by norm_num)).1 ht1 with rfl | rfl <;> linarith

/-- The recursive Haar construction: normalized `2^k × 2^k` matrices with discrepancy at least
`δ k`, on general index types. -/
theorem haar (k : ℕ) : ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ),
    Fintype.card ι = 2 ^ k ∧ Fintype.card κ = 2 ^ k ∧ ∃ A : ι → κ → ℝ,
      (∀ j, ∑ i, A i j ^ 2 ≤ 1) ∧
      ∀ x : κ → ℝ, (∀ j, x j = 1 ∨ x j = -1) → ∃ i, δ k ≤ |∑ j, A i j * x j| := by
  induction k with
  | zero =>
    refine ⟨Unit, Unit, inferInstance, inferInstance, rfl, rfl, fun _ _ => 1, ?_, ?_⟩
    · intro j; simp
    · intro x hx
      refine ⟨(), ?_⟩
      rcases hx () with h | h <;> simp [δ, h]
  | succ k ih =>
    obtain ⟨ι, κ, hι, hκ, hcι, hcκ, A, hcol, hdisc⟩ := ih
    have h0 : (0 : ℝ) < √2 := by positivity
    have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let A' : ι × Bool → κ ⊕ ι → ℝ := fun p => Sum.elim (fun c => A p.1 c / √2)
      (fun s => if p.1 = s then (if p.2 then -1 else 1) / √2 else 0)
    refine ⟨ι × Bool, κ ⊕ ι, inferInstance, inferInstance, ?_, ?_, A', ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_bool, hcι, pow_succ]
    · rw [Fintype.card_sum, hcι, hcκ, pow_succ]; ring
    · intro j
      cases j with
      | inl c =>
        simpa only [A', Sum.elim_inl, Fintype.sum_prod_type, Fintype.sum_bool, div_pow, hs2,
          add_halves] using hcol c
      | inr s =>
        simp only [A', Sum.elim_inr, Fintype.sum_prod_type, Fintype.sum_bool, ite_pow,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        norm_num [div_pow, hs2]
    · intro x hx
      obtain ⟨s, hs⟩ := hdisc (fun c => x (Sum.inl c)) (fun c => hx _)
      set v := ∑ j, A s j * x (Sum.inl j)
      have hrow : ∀ b : Bool, ∑ j, A' (s, b) j * x j
          = v / √2 + (if b then -1 else 1) * x (Sum.inr s) / √2 := by
        intro b
        rw [Fintype.sum_sum_type]
        have h1 : ∑ c, A' (s, b) (Sum.inl c) * x (Sum.inl c) = v / √2 := by
          simp only [A', Sum.elim_inl, v, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ s', A' (s, b) (Sum.inr s') * x (Sum.inr s')
            = (if b then -1 else 1) * x (Sum.inr s) / √2 := by
          simp only [A', Sum.elim_inr, ite_mul, zero_mul]
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, if_true]
          cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;> ring
        rw [h1, h2]
      rw [δ_succ]
      rcases hx (Sum.inr s) with hu | hu <;> rcases le_total 0 v with hv | hv
      · refine ⟨(s, false), ?_⟩
        rw [hrow]
        simpa [hu] using step v 1 (δ k) hs (by simpa using hv) (by simp)
      · refine ⟨(s, true), ?_⟩
        rw [hrow]
        simpa [hu] using step v (-1) (δ k) hs (by nlinarith) (by simp)
      · refine ⟨(s, true), ?_⟩
        rw [hrow]
        simpa [hu] using step v 1 (δ k) hs (by simpa using hv) (by simp)
      · refine ⟨(s, false), ?_⟩
        rw [hrow]
        simpa [hu] using step v (-1) (δ k) hs (by nlinarith) (by simp)

theorem part1 (k : ℕ) : ∃ A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ, (∀ j, ∑ i, A i j ^ 2 ≤ 1) ∧
    ∀ x : Fin (2 ^ k) → ℝ, (∀ j, x j = 1 ∨ x j = -1) → ∃ i, δ k ≤ |(A *ᵥ x) i| := by
  obtain ⟨ι, κ, hι, hκ, hcι, hcκ, A, hcol, hdisc⟩ := haar k
  let e1 : ι ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq hcι
  let e2 : κ ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq hcκ
  refine ⟨fun i j => A (e1.symm i) (e2.symm j), ?_, ?_⟩
  · intro j
    have := hcol (e2.symm j)
    rwa [← Equiv.sum_comp e1.symm] at this
  · intro x hx
    obtain ⟨i, hi⟩ := hdisc (fun c => x (e2 c)) (fun c => hx _)
    refine ⟨e1 i, ?_⟩
    have : ((fun i j => A (e1.symm i) (e2.symm j)) *ᵥ x) (e1 i) = ∑ j, A i j * x (e2 j) := by
      simp only [mulVec, dotProduct, Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp e2]
      simp only [Equiv.symm_apply_apply]
    rw [this]
    exact hi

theorem main_proof : type_of% @OMA.S_arxiv_2111_02974.main := by
  refine ⟨fun k => part1 k, ?_⟩
  intro c hc
  have h0 : (0 : ℝ) < √2 := by positivity
  have hr1 : 1 / √2 < 1 := (div_lt_one h0).2 ((Real.lt_sqrt (by norm_num)).2 (by norm_num))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (1 + √2 - c) / √2 by
    apply div_pos _ h0; linarith) hr1
  obtain ⟨A, hA, hd⟩ := part1 k
  refine ⟨2 ^ k, A, hA, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hd x hx
  refine ⟨i, le_trans ?_ hi⟩
  rw [δ_closed]
  rw [lt_div_iff₀ h0] at hk
  linarith

end OMA.P_arxiv_2111_02974

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_02974.main :=
  OMA.P_arxiv_2111_02974.main_proof

