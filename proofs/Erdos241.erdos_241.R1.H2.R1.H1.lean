import OMAReductions.R_Erdos241_erdos_241_R1_H2_R1
import Mathlib

-- Step Erdos241.erdos_241.R1.H2.R1.H1: hypothesis H1 of reduction Erdos241.erdos_241.R1.H2.R1
-- Credit: @ehsanmok

open Finset

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R1_H2_R1.H1 := by
  classical
  intro A L d hA hB
  set k := A.card with hk
  have hcard : Fintype.card (Sym A 3) = (k + 2).choose 3 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_coe, ← hk]; rfl
  let f : Sym A 3 → ℕ := fun s => ((s : Multiset A).map Subtype.val).sum
  have hinj : Function.Injective f := by
    intro s t hst
    have h := hB ((s : Multiset A).map Subtype.val) ((t : Multiset A).map Subtype.val)
      (by simp) (by simp)
      (by intro x hx; obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx; exact y.2)
      (by intro x hx; obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx; exact y.2) hst
    exact Sym.coe_injective (Multiset.map_injective Subtype.val_injective h)
  have hmaps : ∀ s, f s ∈ Icc (3 * L) (3 * L + 3 * d) := by
    intro s
    have hm : ∀ x ∈ (s : Multiset A).map Subtype.val, L ≤ x ∧ x ≤ L + d := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
      exact Finset.mem_Icc.mp (hA y.2)
    have hc : ((s : Multiset A).map Subtype.val).card = 3 := by simp
    have h1 := Multiset.card_nsmul_le_sum (s := (s : Multiset A).map Subtype.val) (a := L) (fun x hx => (hm x hx).1)
    have h2 := Multiset.sum_le_card_nsmul _ (L + d) (fun x hx => (hm x hx).2)
    rw [hc, smul_eq_mul] at h1 h2
    rw [Finset.mem_Icc]
    constructor <;> simp only [f] <;> omega
  have hle : (k + 2).choose 3 ≤ 3 * d + 1 := by
    rw [← hcard]
    have := Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset (Sym A 3)))
      (t := Icc (3 * L) (3 * L + 3 * d)) (fun s _ => hmaps s) (fun a _ b _ h => hinj h)
    simp only [Finset.card_univ, Nat.card_Icc] at this
    omega
  have hch : 6 * (k + 2).choose 3 = (k + 2) * (k + 1) * k := by
    have := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 3
    simp [Nat.descFactorial_succ, Nat.factorial] at this
    nlinarith [this]
  have : k ^ 3 ≤ (k + 2) * (k + 1) * k := by
    have h1 : k ≤ k + 1 := by omega
    have h2 : k ≤ k + 2 := by omega
    calc k ^ 3 = k * k * k := by ring
      _ ≤ (k + 2) * (k + 1) * k := by gcongr
  omega
