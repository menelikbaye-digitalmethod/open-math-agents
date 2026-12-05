import OMAReductions.R_Erdos876_erdos_876_parts_i_R1
import Mathlib

/-!
Take A = range a. A strictly increasing a is the increasing enumeration of its range, so
gap A (m + 1) = a (m + 1) - a m < m + 1 for m ≥ N; a subset sum of smaller elements of A equal
to a k is a sum of a over a subset of range k, which the hypothesis excludes.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos876_erdos_876_parts_i_R1.H1 := by
  rintro ⟨a, N, ha0, ha, hfree, hgap⟩
  have hinfA : (Set.range a).Infinite := Set.infinite_range_of_injective ha.injective
  have hnth : Nat.nth (· ∈ Set.range a) = a := by
    have hr : Set.range (Nat.nth (· ∈ Set.range a)) = Set.range a :=
      Nat.range_nth_of_infinite hinfA
    exact ((Nat.nth_strictMono hinfA).range_inj ha).mp hr
  refine ⟨Set.range a, hinfA, ?_, ?_⟩
  · rintro x ⟨k, rfl⟩
    refine ⟨lt_of_lt_of_le ha0 (ha.monotone (Nat.zero_le k)), ?_⟩
    rintro ⟨B, hB, hsum⟩
    apply hfree k ((Finset.range k).filter (fun j => a j ∈ B)) (Finset.filter_subset _ _)
    have himg : ((Finset.range k).filter (fun j => a j ∈ B)).image a = B := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨j, ⟨-, hj⟩, rfl⟩
        exact hj
      · intro hy
        obtain ⟨⟨j, rfl⟩, hlt⟩ := hB hy
        exact ⟨j, ⟨ha.lt_iff_lt.mp hlt, hy⟩, rfl⟩
    have hs : ∑ i ∈ B, i = ∑ j ∈ (Finset.range k).filter (fun j => a j ∈ B), a j := by
      conv_lhs => rw [← himg]
      exact Finset.sum_image (fun i _ j _ hij => ha.injective hij)
    rw [hsum, hs]
  · filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := hgap m (by omega)
    show Nat.nth (· ∈ Set.range a) (m + 1) - Nat.nth (· ∈ Set.range a) (m + 1 - 1) < m + 1
    rw [hnth, Nat.add_sub_cancel]
    omega
