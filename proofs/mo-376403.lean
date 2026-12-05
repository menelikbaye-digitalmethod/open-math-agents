import OMAStatements.S_mo_376403

/-!
A countable limit ordinal `α` has an enumeration `e : ℕ → α`; the running maxima
`a n = max (e 0) … (e n)` form a weakly increasing sequence below `α` that is cofinal in `α`.
For `β < α` let `N` be the least index with `β ≤ a N`, and put `f β = 0` if `N = 0` and
`f β = a (N - 1)` otherwise. By minimality `f β < β` for `β > 0`; `f` is weakly increasing because
`N` is; and `f (a k + 1) ≥ a k`, so the image is cofinal.
-/

namespace MO376403

open Ordinal Cardinal

theorem exists_seq (α : Ordinal.{0}) (hα : Order.IsSuccLimit α) (hc : α.card ≤ ℵ₀) :
    ∃ a : ℕ → Ordinal.{0}, Monotone a ∧ (∀ n, a n < α) ∧ ∀ δ < α, ∃ n, δ ≤ a n := by
  have hpos : (0 : Ordinal.{0}) < α := pos_iff_ne_zero.mpr hα.ne_bot
  have hcount : (Set.Iio α).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact hc
  obtain ⟨e, he⟩ := hcount.exists_eq_range ⟨0, hpos⟩
  have hlt : ∀ n, e n < α := by
    intro n
    have h : e n ∈ Set.Iio α := by
      rw [he]
      exact Set.mem_range_self n
    exact h
  refine ⟨fun n => (Finset.range (n + 1)).sup e, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  · intro n
    exact (Finset.sup_lt_iff (by simpa using hpos)).mpr fun k _ => hlt k
  · intro δ hδ
    have h : δ ∈ Set.range e := by
      rw [← he]
      exact hδ
    obtain ⟨k, rfl⟩ := h
    exact ⟨k, Finset.le_sup (f := e) (Finset.self_mem_range_succ k)⟩

open Classical in
/-- The regressive function attached to a sequence. -/
noncomputable def fn (a : ℕ → Ordinal.{0}) (β : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ n, β ≤ a n then (if Nat.find h = 0 then 0 else a (Nat.find h - 1)) else 0

open Classical in
theorem fn_eq (a : ℕ → Ordinal.{0}) (β : Ordinal.{0}) (h : ∃ n, β ≤ a n) :
    fn a β = if Nat.find h = 0 then 0 else a (Nat.find h - 1) := by
  unfold fn
  rw [dif_pos h]

end MO376403

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_376403.main := by
  intro α hα hc
  obtain ⟨a, hmono, hlt, hcof⟩ := MO376403.exists_seq α hα hc
  have hpos : (0 : Ordinal.{0}) < α := pos_iff_ne_zero.mpr hα.ne_bot
  refine ⟨MO376403.fn a, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    rw [MO376403.fn_eq a β (hcof β hβ)]
    split_ifs
    · exact hpos
    · exact hlt _
  · intro β hβ0 hβ
    rw [MO376403.fn_eq a β (hcof β hβ)]
    split_ifs with h0
    · exact hβ0
    · exact not_le.mp (Nat.find_min (hcof β hβ) (by omega))
  · intro β γ hβγ hγ
    have hβ : β < α := lt_of_le_of_lt hβγ hγ
    have hle : Nat.find (hcof β hβ) ≤ Nat.find (hcof γ hγ) :=
      Nat.find_min' (hcof β hβ) (le_trans hβγ (Nat.find_spec (hcof γ hγ)))
    rw [MO376403.fn_eq a β (hcof β hβ), MO376403.fn_eq a γ (hcof γ hγ)]
    split_ifs with h1 h2 h2
    · exact le_refl _
    · exact zero_le
    · omega
    · exact hmono (Nat.sub_le_sub_right hle 1)
  · intro δ hδ
    obtain ⟨k, hk⟩ := hcof δ hδ
    have hs : Order.succ (a k) < α := hα.succ_lt (hlt k)
    refine ⟨Order.succ (a k), hs, ?_⟩
    have hspec := Nat.find_spec (hcof _ hs)
    have hkN : k < Nat.find (hcof _ hs) := by
      by_contra hcon
      have h1 : a (Nat.find (hcof _ hs)) ≤ a k := hmono (not_lt.mp hcon)
      exact absurd (lt_of_lt_of_le (Order.lt_succ (a k)) (le_trans hspec h1)) (lt_irrefl _)
    rw [MO376403.fn_eq a _ (hcof _ hs), if_neg (by omega)]
    exact le_trans hk (hmono (by omega))
