import OMAStatements.S_oeis_a132415
import Mathlib

open OMA.S_oeis_a132415

def toPart (n : ℕ) (S : Finset ℕ) (h0 : 0 ∉ S) (hs : ∑ k ∈ S, k ^ 2 = n) : Nat.Partition n where
  parts := S.val.map (· ^ 2)
  parts_pos := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hi
    have : k ≠ 0 := fun h => h0 (h ▸ hk)
    positivity
  parts_sum := by rw [← hs]; rfl

theorem sq_inj : Function.Injective (fun k : ℕ => k ^ 2) :=
  fun a b h => Nat.pow_left_injective (by norm_num) h

theorem key (n : ℕ) : ways n = A033461 n := by
  unfold ways A033461
  refine Finset.card_bij (fun S hS => toPart n S (Finset.mem_filter.mp hS).2.1
    (Finset.mem_filter.mp hS).2.2) ?_ ?_ ?_
  · intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact Multiset.Nodup.map sq_inj S.nodup
    · intro i hi
      obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hi
      exact ⟨k, by ring⟩
  · intro S hS S' hS' h
    have := congrArg Nat.Partition.parts h
    simp only [toPart] at this
    exact Finset.val_inj.mp (Multiset.map_injective sq_inj this)
  · intro p hp
    obtain ⟨-, hnd, hsq⟩ := Finset.mem_filter.mp hp
    have hsq' : ∀ i ∈ p.parts, Nat.sqrt i ^ 2 = i := by
      intro i hi
      obtain ⟨r, rfl⟩ := hsq i hi
      rw [Nat.sqrt_eq, sq]
    have hnd2 : (p.parts.map Nat.sqrt).Nodup := by
      refine Multiset.Nodup.map_on (fun x hx y hy hxy => ?_) hnd
      rw [← hsq' x hx, ← hsq' y hy, hxy]
    let S : Finset ℕ := ⟨p.parts.map Nat.sqrt, hnd2⟩
    have hmap : S.val.map (· ^ 2) = p.parts := by
      show (p.parts.map Nat.sqrt).map (· ^ 2) = p.parts
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id p.parts]
      exact Multiset.map_congr rfl fun i hi => hsq' i hi
    have h0 : 0 ∉ S := by
      intro h
      obtain ⟨i, hi, hi0⟩ := Multiset.mem_map.mp h
      have := hsq' i hi
      rw [hi0] at this
      have := p.parts_pos hi
      omega
    have hs : ∑ k ∈ S, k ^ 2 = n := by
      show (S.val.map (· ^ 2)).sum = n
      rw [hmap, p.parts_sum]
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, h0, hs⟩, ?_⟩
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hk
      have hle : i ≤ n := by
        rw [← p.parts_sum]
        exact Multiset.le_sum_of_mem hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hle))
    · exact Nat.Partition.ext hmap

theorem OMA.solution : type_of% @OMA.S_oeis_a132415.main := by
  intro k hk
  unfold a primeIndex
  have hpred : (fun n => 0 < n ∧ (ways n).Prime) = (fun n => (A033461 n).Prime) := by
    funext n
    apply propext
    rw [← key]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, h⟩
      subst h0
      revert h
      decide
  rw [hpred]
