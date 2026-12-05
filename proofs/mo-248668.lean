import OMAStatements.S_mo_248668
import Mathlib

open OMA.S_mo_248668
open scoped MatrixOrder

theorem sq_expand {V : Type} [Fintype V] (a b c : V → ℝ) (α β : ℝ) :
    0 ≤ ∑ k, c k ^ 2 - 2 * α * ∑ k, a k * c k - 2 * β * ∑ k, b k * c k
      + α ^ 2 * ∑ k, a k ^ 2 + β ^ 2 * ∑ k, b k ^ 2 + 2 * α * β * ∑ k, a k * b k := by
  have h : ∑ k, c k ^ 2 - 2 * α * ∑ k, a k * c k - 2 * β * ∑ k, b k * c k
      + α ^ 2 * ∑ k, a k ^ 2 + β ^ 2 * ∑ k, b k ^ 2 + 2 * α * β * ∑ k, a k * b k
      = ∑ k, (c k - α * a k - β * b k) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

theorem bessel1 (s p A : ℝ) (h : ∀ α : ℝ, 0 ≤ s - 2 * α * p + α ^ 2 * A) :
    p ^ 2 / A ≤ s ∧ (A = 0 → p = 0) := by
  constructor
  · rcases eq_or_ne A 0 with hA | hA
    · have := h 0
      rw [hA, div_zero]
      linarith
    · have := h (p / A)
      have e : (p / A) ^ 2 * A = p ^ 2 / A := by field_simp
      have e1 : 2 * (p / A) * p = 2 * (p ^ 2 / A) := by ring
      linarith
  · intro hA
    by_contra hp
    have := h ((s + 1) / (2 * p))
    rw [hA] at this
    have e : 2 * ((s + 1) / (2 * p)) * p = s + 1 := by field_simp
    linarith

theorem bessel2 (s p q A B : ℝ)
    (h : ∀ α β : ℝ, 0 ≤ s - 2 * α * p - 2 * β * q + α ^ 2 * A + β ^ 2 * B) :
    p ^ 2 / A + q ^ 2 / B ≤ s := by
  have h1 := h (p / A) (q / B)
  have eA : (p / A) ^ 2 * A = p ^ 2 / A := by
    rcases eq_or_ne A 0 with hA | hA
    · simp [hA]
    · field_simp
  have eB : (q / B) ^ 2 * B = q ^ 2 / B := by
    rcases eq_or_ne B 0 with hB | hB
    · simp [hB]
    · field_simp
  have e1 : 2 * (p / A) * p = 2 * (p ^ 2 / A) := by ring
  have e2 : 2 * (q / B) * q = 2 * (q ^ 2 / B) := by ring
  linarith

theorem sdp_le_lp {V : Type} [Fintype V] (G : SimpleGraph V) (X : Matrix V V ℝ)
    (hX : SDPFeasible G X) :
    ∃ x : V → ℝ, LPFeasible G x ∧ ∑ i, ∑ j, X i j ≤ ∑ i, x i := by
  classical
  obtain ⟨htr, hE, hpsd⟩ := hX
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
  have hXij : ∀ i j, X i j = ∑ k, B k i * B k j := by
    intro i j
    rw [hB]
    simp [Matrix.mul_apply, Matrix.star_apply]
  have hsum : ∑ i, ∑ j, X i j = ∑ k, (∑ j, B k j) ^ 2 := by
    simp only [hXij]
    calc ∑ i, ∑ j, ∑ k, B k i * B k j = ∑ i, ∑ k, ∑ j, B k i * B k j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, B k i * B k j := Finset.sum_comm
      _ = ∑ k, (∑ j, B k j) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul_sum]
  have hpsum : ∑ i, ∑ k, B k i * (∑ j, B k j) = ∑ k, (∑ j, B k j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, sq]
  have hAsum : ∑ i, ∑ k, B k i ^ 2 = 1 := by
    rw [← htr, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, hXij]
    exact Finset.sum_congr rfl fun k _ => sq _
  obtain ⟨c, hc'⟩ : ∃ c : V → ℝ, ∀ k, ∑ j, B k j = c k := ⟨_, fun _ => rfl⟩
  simp only [hc'] at hsum hpsum
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∑ k, c k ^ 2 = s := ⟨_, rfl⟩
  obtain ⟨p, hp'⟩ : ∃ p : V → ℝ, ∀ i, ∑ k, B k i * c k = p i := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA'⟩ : ∃ A : V → ℝ, ∀ i, ∑ k, B k i ^ 2 = A i := ⟨_, fun _ => rfl⟩
  simp only [hp', hs] at hpsum
  simp only [hA'] at hAsum
  rw [hs] at hsum
  have hA0 : ∀ i, 0 ≤ A i := fun i => by
    rw [← hA']; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hs0 : 0 ≤ s := by rw [← hs]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hq : ∀ i j (α β : ℝ), 0 ≤ s - 2 * α * p i - 2 * β * p j + α ^ 2 * A i + β ^ 2 * A j
      + 2 * α * β * X i j := by
    intro i j α β
    rw [hXij, ← hs, ← hp', ← hp', ← hA', ← hA']
    exact sq_expand (fun k => B k i) (fun k => B k j) c α β
  have h1 : ∀ i, p i ^ 2 / A i ≤ s ∧ (A i = 0 → p i = 0) := by
    intro i
    apply bessel1
    intro α
    have := hq i i α 0
    linarith
  rcases hs0.eq_or_lt with hs' | hs'
  · refine ⟨fun _ => 0, ⟨fun i => ⟨le_rfl, zero_le_one⟩, fun i j _ => by norm_num⟩, ?_⟩
    rw [hsum, ← hs']
    simp
  · refine ⟨fun i => p i ^ 2 / A i / s, ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩, ?_⟩
    · exact div_nonneg (div_nonneg (sq_nonneg _) (hA0 i)) hs'.le
    · rw [div_le_one hs']
      exact (h1 i).1
    · rw [← add_div, div_le_one hs']
      apply bessel2
      intro α β
      have := hq i j α β
      rw [hE i j hij] at this
      linarith
    · rw [hsum, ← Finset.sum_div, le_div_iff₀ hs']
      have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := p) (f := A)
        (g := fun i => p i ^ 2 / A i) (fun i _ => hA0 i)
        (fun i _ => div_nonneg (sq_nonneg _) (hA0 i)) (fun i _ => by
          rcases eq_or_ne (A i) 0 with h0 | h0
          · rw [(h1 i).2 h0, h0]; simp
          · rw [mul_div_cancel₀ _ h0])
      rw [hpsum, hAsum, one_mul] at cs
      nlinarith

theorem indep_le_sdp {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hS : G.IsIndepSet S) (hne : S.Nonempty) :
    ∃ X : Matrix V V ℝ, SDPFeasible G X ∧ ∑ i, ∑ j, X i j = S.card := by
  classical
  have hk0 : (0 : ℝ) < S.card := Nat.cast_pos.2 hne.card_pos
  have hv : ∑ i : V, (if i ∈ S then (1 : ℝ) else 0) = S.card := by simp
  refine ⟨(1 / (S.card : ℝ)) • Matrix.vecMulVec (fun i => if i ∈ S then (1 : ℝ) else 0)
      (star fun i => if i ∈ S then (1 : ℝ) else 0), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [Matrix.trace, Matrix.vecMulVec_apply]
    field_simp
  · intro i j hij
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · exact (hS hi hj hij.ne hij).elim
      · simp [Matrix.vecMulVec_apply, hj]
    · simp [Matrix.vecMulVec_apply, hi]
  · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity)
  · simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, star_trivial, smul_eq_mul]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hv]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_248668.main := by
  intro V _ _ G
  have hLPb : BddAbove {z : ℝ | ∃ x : V → ℝ, LPFeasible G x ∧ z = ∑ i, x i} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    calc ∑ i, x i ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hx.1 i).2
      _ = Fintype.card V := by simp
  have key : ∀ z ∈ {z : ℝ | ∃ X : Matrix V V ℝ, SDPFeasible G X ∧ z = ∑ i, ∑ j, X i j},
      z ≤ zLP G := by
    rintro z ⟨X, hX, rfl⟩
    obtain ⟨x, hx, hle⟩ := sdp_le_lp G X hX
    exact hle.trans (le_csSup hLPb ⟨x, hx, rfl⟩)
  obtain ⟨v⟩ := ‹Nonempty V›
  have hsing : G.IsIndepSet (({v} : Finset V) : Set V) := by simp [SimpleGraph.IsIndepSet]
  constructor
  · obtain ⟨S, hS, hne, hcard⟩ : ∃ S : Finset V, G.IsIndepSet S ∧ S.Nonempty ∧
        G.indepNum ≤ S.card := by
      obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
      rcases S.eq_empty_or_nonempty with h0 | h0
      · refine ⟨{v}, hsing, by simp, ?_⟩
        rw [← hS.card_eq, h0]; simp
      · exact ⟨S, hS.isIndepSet, h0, hS.card_eq.ge⟩
    obtain ⟨X, hX, hval⟩ := indep_le_sdp G S hS hne
    calc (G.indepNum : ℝ) ≤ S.card := by exact_mod_cast hcard
      _ ≤ zSDP G := le_csSup ⟨zLP G, key⟩ ⟨X, hX, hval.symm⟩
  · apply csSup_le
    · obtain ⟨X, hX, hval⟩ := indep_le_sdp G {v} hsing (by simp)
      exact ⟨_, X, hX, rfl⟩
    · exact key
