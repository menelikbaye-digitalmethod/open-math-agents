import OMAStatements.S_mo_470905
import Mathlib
open OMA.S_mo_470905
 theorem OMA.solution : type_of% @OMA.S_mo_470905.main := by
  intro r s hs
  constructor
  · apply AddSubgroup.disjoint_def.mpr
    intro x hp hm
    change s x = x at hp
    change s x = -x at hm
    rw [hp] at hm
    funext i
    have h := congrFun hm i
    change x i = -(x i) at h
    change x i = 0
    omega
  let H := plus s ⊔ minus s
  have hd (x : L r) : x+x ∈ H := by
    have hp : x+s x ∈ plus s := by change s (x+s x) = x+s x; rw [map_add, hs, add_comm]
    have hm : x-s x ∈ minus s := by change s (x-s x) = -(x-s x); rw [map_sub, hs]; abel
    have h := AddSubgroup.add_mem_sup hp hm
    convert h using 1 <;> abel
  let f : (Fin r → Fin 2) → L r ⧸ H := fun a => QuotientAddGroup.mk (fun i => ((a i).val : ℤ) : L r)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H q
    let a : Fin r → Fin 2 := fun i => ⟨((x i)%2).toNat, by omega⟩
    refine ⟨a, ?_⟩
    apply QuotientAddGroup.eq.mpr
    have h := hd (fun i => (x i)/2)
    convert h using 1
    ext i
    change -(((x i % 2).toNat : ℕ) : ℤ) + x i = x i / 2 + x i / 2
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ x i % 2)]
    omega
  letI := Finite.of_surjective f hf
  constructor
  · exact Nat.pos_of_ne_zero H.index_ne_zero_of_finite
  · change Nat.card (L r ⧸ H) ≤ _
    simpa [Nat.card_pi] using Nat.card_le_card_of_surjective f hf
