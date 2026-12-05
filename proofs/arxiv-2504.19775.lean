import OMAStatements.S_arxiv_2504_19775
import Mathlib

-- Section 3.3 of arXiv:2504.19775. Homogenise: boundary lattice points of the k-th dilate of the unit
-- d-simplex correspond to tuples of d + 1 naturals with sum k having a zero entry. All tuples number
-- C(d + k, k); those without a zero entry number C(k - 1, d) (subtract one from every entry).

namespace OMA.Proof_arxiv_2504_19775

open Finset

/-- Tuples of `d + 1` naturals with sum `n`. -/
noncomputable def P (d n : ℕ) : Finset (Fin (d + 1) → ℕ) := piAntidiag univ n

lemma mem_P {d n : ℕ} {y : Fin (d + 1) → ℕ} : y ∈ P d n ↔ ∑ i, y i = n := by
  simp [P]

lemma card_P (d n : ℕ) : (P d n).card = (d + n).choose n := by
  have h := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin (d + 1)))) n
  simp only [card_univ, Fintype.card_fin] at h
  rw [show d + n = d + 1 + n - 1 by omega, ← h]
  symm
  refine Finset.card_nbij' (fun f => (f : Fin (d + 1) → ℕ)) (fun y => Finsupp.equivFunOnFinite.symm y)
    ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_coe, mem_finsuppAntidiag] at hf
    simp only [mem_coe, mem_P]
    exact hf.1
  · intro y hy
    simp only [mem_coe, mem_P] at hy
    simp only [mem_coe, mem_finsuppAntidiag]
    exact ⟨by simpa using hy, by simp⟩
  · intro f _
    ext i
    simp
  · intro y _
    ext i
    simp

lemma card_pos (d k : ℕ) (hk : 1 ≤ k) :
    ((P d k).filter (fun y => ¬ ∃ i, y i = 0)).card = (k - 1).choose d := by
  by_cases hdk : d + 1 ≤ k
  · have : (k - 1).choose d = (P d (k - (d + 1))).card := by
      rw [card_P, show d + (k - (d + 1)) = k - 1 by omega,
        ← Nat.choose_symm (show d ≤ k - 1 by omega), show k - 1 - d = k - (d + 1) by omega]
    rw [this]
    refine Finset.card_nbij' (fun y i => y i - 1) (fun z i => z i + 1) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_coe, mem_filter, mem_P, not_exists] at hy
      simp only [mem_coe, mem_P]
      have h1 : ∑ i, y i = ∑ i, ((y i - 1) + 1) :=
        Finset.sum_congr rfl (fun i _ => by have := hy.2 i; omega)
      rw [Finset.sum_add_distrib] at h1
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
      omega
    · intro z hz
      simp only [mem_coe, mem_P] at hz
      simp only [mem_coe, mem_filter, mem_P, not_exists]
      refine ⟨?_, fun i => by omega⟩
      rw [Finset.sum_add_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    · intro y hy
      simp only [mem_coe, mem_filter, mem_P, not_exists] at hy
      ext i
      have := hy.2 i
      simp only
      omega
    · intro z _
      ext i
      simp
  · rw [Nat.choose_eq_zero_of_lt (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hpos
    simp only [not_exists] at hpos
    rw [mem_P] at hy
    have h1 : ∑ _i : Fin (d + 1), 1 ≤ ∑ i, y i :=
      Finset.sum_le_sum (fun i _ => by have := hpos i; omega)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega

lemma count_eq (d k : ℕ) :
    OMA.S_arxiv_2504_19775.boundaryCount d k =
      ((P d k).filter (fun y => ∃ i, y i = 0)).card := by
  unfold OMA.S_arxiv_2504_19775.boundaryCount
  rw [← Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun (y : Fin (d + 1) → ℕ) (i : Fin d) => (y i.succ : ℤ))
      (((P d k).filter (fun y => ∃ i, y i = 0) : Finset (Fin (d + 1) → ℕ)) : Set _) := by
    intro y hy z hz hyz
    simp only [mem_coe, mem_filter, mem_P] at hy hz
    have hs : ∀ i : Fin d, y i.succ = z i.succ := fun i => by
      have := congrFun hyz i
      simpa using this
    have hy1 := hy.1
    have hz1 := hz.1
    rw [Fin.sum_univ_succ] at hy1 hz1
    have : ∑ i : Fin d, y i.succ = ∑ i : Fin d, z i.succ :=
      Finset.sum_congr rfl (fun i _ => hs i)
    funext i
    refine Fin.cases ?_ (fun j => hs j) i
    omega
  rw [← Set.InjOn.ncard_image hinj]
  congr 1
  ext x
  simp only [Set.mem_image, mem_coe, mem_filter, mem_P]
  constructor
  · rintro ⟨hx0, hxk, hx⟩
    have hcast : ∀ i, ((x i).toNat : ℤ) = x i := fun i => Int.toNat_of_nonneg (hx0 i)
    have hsum : ((∑ i, (x i).toNat : ℕ) : ℤ) = ∑ i, x i := by
      push_cast
      exact Finset.sum_congr rfl (fun i _ => hcast i)
    refine ⟨Fin.cons (k - ∑ i, (x i).toNat) (fun i => (x i).toNat), ⟨?_, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · rcases hx with ⟨i, hi⟩ | hx
      · exact ⟨i.succ, by simp [hi]⟩
      · exact ⟨0, by simp only [Fin.cons_zero]; omega⟩
    · funext i
      simp only [Fin.cons_succ]
      exact hcast i
  · rintro ⟨y, ⟨hy, i, hi⟩, rfl⟩
    rw [Fin.sum_univ_succ] at hy
    have hsum : (∑ j : Fin d, (y j.succ : ℤ)) = ((∑ j : Fin d, y j.succ : ℕ) : ℤ) := by
      push_cast
      rfl
    refine ⟨fun j => by positivity, ?_, ?_⟩
    · rw [hsum]
      omega
    · rw [hsum]
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro h0
        right
        omega
      · intro hj
        left
        exact ⟨j, by simp [hj]⟩

lemma key (d k : ℕ) (hk : 1 ≤ k) :
    OMA.S_arxiv_2504_19775.boundaryCount d k + (k - 1).choose d = (d + k).choose d := by
  rw [count_eq, ← card_pos d k hk, Finset.card_filter_add_card_filter_not, card_P,
    ← Nat.choose_symm_add]

lemma c2 (n : ℕ) : (2 * (n.choose 2 : ℤ)) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    linarith

lemma c3 (n : ℕ) : (6 * (n.choose 3 : ℤ)) = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ']
    push_cast
    linear_combination 3 * c2 n + ih

lemma c4 (n : ℕ) : (24 * (n.choose 4 : ℤ)) = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ']
    push_cast
    linear_combination 4 * c3 n + ih

end OMA.Proof_arxiv_2504_19775

open OMA.Proof_arxiv_2504_19775 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19775.main := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h2 := key 2 (m + 1) hk
  have h3 := key 3 (m + 1) hk
  have h4 := key 4 (m + 1) hk
  simp only [Nat.add_sub_cancel] at h2 h3 h4
  have e2 := c2 m
  have e2' := c2 (2 + (m + 1))
  have e3 := c3 m
  have e3' := c3 (3 + (m + 1))
  have e4 := c4 m
  have e4' := c4 (4 + (m + 1))
  zify at h2 h3 h4 ⊢
  push_cast at e2' e3' e4'
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
