import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1
import Mathlib

/-! Lift a cyclic four-progression-free set, without loss of cardinality, to a
five-progression-free set in the full integer interval. Thomas Fredrickson with Codex. -/
open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1.H2 := by
  classical
  intro q _ E free
  let S := E.image (fun z : ZMod q => z.val+1)
  have hinj : Function.Injective (fun z : ZMod q => z.val+1) := by
    intro x y h
    exact ZMod.val_injective _ (Nat.succ.inj h)
  have card : S.card = E.card := Finset.card_image_of_injective _ hinj
  have sub : S ⊆ Finset.Icc 1 q := by
    intro n hn
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,z.val_lt⟩
  have mem {n : ℕ} (hn : n ∈ S) : (n:ZMod q)-1 ∈ E := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
    simpa using hz
  rw [← card]
  apply card_le_r sub
  apply (apFree_iff (by decide : 1<5)).mpr
  rintro ⟨a,d,hd,h⟩
  have a0 := (Finset.mem_Icc.mp (sub (h 0 (by decide)))).1
  have a1 := (Finset.mem_Icc.mp (sub (h 1 (by decide)))).2
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at a0 a1
  have hlt : d<q := by omega
  have hd' : (d:ZMod q) ≠ 0 := by
    intro he
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at hh
    omega
  refine free ⟨(a:ZMod q)-1,(d:ZMod q),hd',fun i hi => ?_⟩
  have hv := mem (h i (by omega))
  push_cast at hv
  convert hv using 1 <;> ring
