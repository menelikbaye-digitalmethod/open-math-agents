import OMAStatements.S_mo_156128
import Mathlib

open OMA.S_mo_156128

theorem OMA.m156128_cnt_succ (n x : ℕ) :
    cnt n (x + 1) = cnt n x + (if Nat.Coprime (x + 1) n then 1 else 0) := by
  unfold cnt
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ x + 1), Finset.filter_insert]
  have hx : x + 1 ∉ (Finset.Icc 1 x).filter (fun t => Nat.Coprime t n) := by
    simp
  split_ifs with h
  · rw [Finset.card_insert_eq_ite, if_neg hx]
  · simp

def OMA.m156128_run (n φ : ℕ) : ℕ → ℕ × ℤ
  | 0 => (0, 0)
  | x + 1 =>
    match OMA.m156128_run n φ x with
    | (c, m) => (c + (if Nat.Coprime (x + 1) n then 1 else 0),
        max m ((n : ℤ) * ((c + (if Nat.Coprime (x + 1) n then 1 else 0) : ℕ) : ℤ) -
          ((x + 1 : ℕ) : ℤ) * (φ : ℤ)))

theorem OMA.m156128_spec (n : ℕ) : ∀ x : ℕ,
    (OMA.m156128_run n (Nat.totient n) x).1 = cnt n x ∧
    ∀ y ∈ Finset.Icc 1 x, dev n y ≤ (OMA.m156128_run n (Nat.totient n) x).2 := by
  intro x
  induction x with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro y hy
    simp at hy
  | succ x ih =>
    obtain ⟨h1, h2⟩ := ih
    rcases hr : OMA.m156128_run n (Nat.totient n) x with ⟨c, m⟩
    rw [hr] at h1 h2
    simp only at h1 h2
    have hrun : OMA.m156128_run n (Nat.totient n) (x + 1) =
        (c + (if Nat.Coprime (x + 1) n then 1 else 0),
          max m ((n : ℤ) * ((c + (if Nat.Coprime (x + 1) n then 1 else 0) : ℕ) : ℤ) -
            ((x + 1 : ℕ) : ℤ) * (Nat.totient n : ℤ))) := by
      rw [OMA.m156128_run, hr]
    rw [hrun]
    have hc : c + (if Nat.Coprime (x + 1) n then 1 else 0) = cnt n (x + 1) := by
      rw [OMA.m156128_cnt_succ, h1]
    refine ⟨hc, ?_⟩
    intro y hy
    rw [Finset.mem_Icc] at hy
    rcases (show y ≤ x ∨ y = x + 1 by omega) with hyx | hyx
    · exact le_trans (h2 y (Finset.mem_Icc.mpr ⟨hy.1, hyx⟩)) (le_max_left _ _)
    · subst hyx
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      unfold dev
      rw [hc]

theorem OMA.m156128_bound (n N : ℕ) (N' : ℤ)
    (h : (OMA.m156128_run n (Nat.totient n) N).2 = N') :
    ∀ y ∈ Finset.Icc 1 N, dev n y ≤ N' := by
  intro y hy
  rw [← h]
  exact (OMA.m156128_spec n N).2 y hy

set_option maxRecDepth 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_156128.main := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by decide +kernel, by decide +kernel⟩,
      OMA.m156128_bound _ _ _ (by decide +kernel)⟩
  · exact ⟨⟨1, by decide +kernel, by decide +kernel⟩,
      OMA.m156128_bound _ _ _ (by decide +kernel)⟩
  · exact ⟨⟨19, by decide +kernel, by decide +kernel⟩,
      OMA.m156128_bound _ _ _ (by decide +kernel)⟩
  · exact ⟨⟨199, by decide +kernel, by decide +kernel⟩,
      OMA.m156128_bound _ _ _ (by decide +kernel)⟩
  · exact ⟨⟨113, by decide +kernel, by decide +kernel⟩,
      OMA.m156128_bound _ _ _ (by decide +kernel)⟩
