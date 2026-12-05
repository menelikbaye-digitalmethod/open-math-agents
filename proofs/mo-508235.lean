import OMAStatements.S_mo_508235
import Mathlib

open OMA.S_mo_508235

theorem OMA.solution : type_of% @OMA.S_mo_508235.main := by
  have P2 : ∀ f h : ℤ ≃ ℤ, (∀ m k : ℤ, k ≠ m → r f m k = r h m k) → f = h := by
    intro f h H
    have hs : f.symm = h.symm := by
      ext k
      have := H (k + 1) k (by omega)
      unfold r at this
      omega
    exact Equiv.symm_bijective.injective hs
  refine ⟨?_, P2, ?_, ?_⟩
  · intro f m k hkm
    have hne : f.symm m ≠ f.symm k := fun h => hkm (f.symm.injective h).symm
    refine ⟨?_, ?_, ?_⟩
    · have hS : agrees f (g m k) (r f m k) = {m, f.symm m - r f m k} := by
        ext x
        simp only [agrees, g, r, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        by_cases hx : x = m
        · subst hx
          simp only [if_true, true_or, iff_true]
          rw [show x + (f.symm k - x) = f.symm k by ring]; simp
        · rw [if_neg hx]
          simp only [hx, false_or]
          constructor
          · intro h1
            have := congrArg f.symm h1
            simp at this
            omega
          · intro h1
            rw [h1, show f.symm m - (f.symm k - m) + (f.symm k - m) = f.symm m by ring]
            simp
      unfold c
      rw [hS, Set.ncard_pair]
      unfold r
      omega
    · intro n hn
      have hsub : agrees f (g m k) n ⊆ {f.symm m - n} := by
        intro x hx
        simp only [agrees, g, Set.mem_ofPred_eq] at hx
        simp only [Set.mem_singleton_iff]
        by_cases hxm : x = m
        · rw [if_pos hxm] at hx
          have := congrArg f.symm hx
          simp at this
          exact absurd (by unfold r; omega) hn
        · rw [if_neg hxm] at hx
          have := congrArg f.symm hx
          simp at this
          omega
      unfold c
      calc (agrees f (g m k) n).ncard ≤ ({f.symm m - n} : Set ℤ).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _
    · unfold r
      constructor
      · intro h
        have : f.symm k = m := by omega
        rw [← this]; simp
      · intro h
        rw [h]; simp
  · refine ⟨fun n => Denumerable.ofNat (ℤ × ℤ) n, fun p _ => ⟨Encodable.encode p, Denumerable.ofNat_encode p⟩, ?_⟩
    intro f h H
    apply P2
    intro m k hkm
    have := H (Encodable.encode (m, k))
    simp only [Denumerable.ofNat_encode] at this
    exact this hkm
  · intro f
    refine ⟨0, ?_⟩
    have : agrees f f 0 = Set.univ := by
      ext x; simp [agrees]
    rw [this]
    exact Set.infinite_univ
