import OMAStatements.S_mo_224787
import Mathlib

-- Problem mo-224787: if n >= 2 sets of size at most m pairwise intersect, then some element c lies in at
-- least (n - 1 + m) / m of them: n - 1 + m <= m * #{i : c in f i}.
-- Upstream: statements/mo-224787.lean (declaration OMA.S_mo_224787.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. Let s = f 0, k = |s| (k >= 1 since s meets f 1), and deg c = #{i : c in f i}. Double counting:
-- sum over c in s of deg c = sum over i of |s ∩ f i| >= k + (n - 1), because every other set meets s. So some
-- c in s has k * deg c >= n - 1 + k. As k <= m and deg c >= 1, m * deg c >= (n - 1 + k) + (m - k) = n - 1 + m.

theorem OMA.solution : type_of% @OMA.S_mo_224787.main := by
  intro n m f hn hm hint
  have hi0 : 0 < n := by omega
  have hi1 : 1 < n := by omega
  have h01 : (⟨0, hi0⟩ : Fin n) ≠ ⟨1, hi1⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hsne : (f ⟨0, hi0⟩).Nonempty := (hint _ _ h01).mono Finset.inter_subset_left
  have hk1 : 1 ≤ (f ⟨0, hi0⟩).card := Finset.card_pos.mpr hsne
  have hdc : ∑ c ∈ f ⟨0, hi0⟩, (Finset.univ.filter (fun i : Fin n => c ∈ f i)).card =
      ∑ i : Fin n, (f ⟨0, hi0⟩ ∩ f i).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  have hterm : ∀ i : Fin n, 1 + (if i = ⟨0, hi0⟩ then (f ⟨0, hi0⟩).card - 1 else 0) ≤
      (f ⟨0, hi0⟩ ∩ f i).card := by
    intro i
    by_cases hi : i = ⟨0, hi0⟩
    · rw [if_pos hi, hi, Finset.inter_self]
      omega
    · rw [if_neg hi]
      exact Finset.card_pos.mpr (hint _ _ (Ne.symm hi))
  have hlow : n - 1 + (f ⟨0, hi0⟩).card ≤ ∑ i : Fin n, (f ⟨0, hi0⟩ ∩ f i).card := by
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterm i)
    simp [Finset.sum_add_distrib] at h1
    omega
  have hex : ∃ c ∈ f ⟨0, hi0⟩, n - 1 + (f ⟨0, hi0⟩).card ≤
      (f ⟨0, hi0⟩).card * (Finset.univ.filter (fun i : Fin n => c ∈ f i)).card := by
    by_contra hcon
    push_neg at hcon
    have hlt := Finset.sum_lt_sum_of_nonempty hsne hcon
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hdc] at hlt
    have h2 := Nat.lt_of_mul_lt_mul_left hlt
    omega
  obtain ⟨c, hc, hck⟩ := hex
  refine ⟨c, ?_⟩
  have hk : (f ⟨0, hi0⟩).card ≤ m := hm _
  have hdeg : 1 ≤ (Finset.univ.filter (fun i : Fin n => c ∈ f i)).card :=
    Finset.card_pos.mpr ⟨⟨0, hi0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have h3 : (m - (f ⟨0, hi0⟩).card) * 1 ≤
      (m - (f ⟨0, hi0⟩).card) * (Finset.univ.filter (fun i : Fin n => c ∈ f i)).card :=
    Nat.mul_le_mul_left _ hdeg
  have hsplit : m * (Finset.univ.filter (fun i : Fin n => c ∈ f i)).card =
      (f ⟨0, hi0⟩).card * (Finset.univ.filter (fun i : Fin n => c ∈ f i)).card +
        (m - (f ⟨0, hi0⟩).card) * (Finset.univ.filter (fun i : Fin n => c ∈ f i)).card := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hk]
  omega
