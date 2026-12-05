import OMAReductions.R_oeis_a000041_R1

/-!
# Overlap using partition weights compatible with a finite starting interval
Each seed weight shares a factor with M. A later coprime weight is automatically
compatible with the whole seed. In the tail, primitivity is tested only against
weights above the starting threshold that pass the same compatibility test.
-/
namespace OMA.R_oeis_a000041_R1_H2_R3
open Finset

/-- Subset sums translated by any integer from zero through W. -/
private def reachable (T : ℕ → Prop) (W t : ℕ) : Prop :=
  ∃ b ≤ W, ∃ s : Finset ℕ, (∀ v ∈ s, T v) ∧ b + ∑ v ∈ s, v = t

/-- Exact finite criterion, also valid for an empty tail or zero seed width. -/
private theorem covered_iff_mass (T : ℕ → Prop) [DecidablePred T] (W N : ℕ) :
    (∀ t ≤ N, reachable T W t) ↔
    ∀ t ≤ N, t ≤ W + ∑ v ∈ (range (t+1)).filter T, v := by
  constructor
  · intro h t ht
    obtain ⟨b, hb, s, hs, he⟩ := h t ht
    have sub : s ⊆ (range (t+1)).filter T := by
      intro v hv
      have small := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hv
      change v ≤ ∑ z ∈ s, z at small
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hs v hv⟩
    have hm := sum_le_sum_of_subset_of_nonneg (f := id) sub (fun _ _ _ => Nat.zero_le _)
    change ∑ v ∈ s, v ≤ ∑ v ∈ (range (t+1)).filter T, v at hm
    omega
  · intro enough
    have cover (k : ℕ) (hk : k ≤ N+1) : ∀ t, t ≤ W + ∑ v ∈ (range k).filter T, v →
        ∃ b ≤ W, ∃ s ⊆ (range k).filter T, b + ∑ v ∈ s, v = t := by
      induction k with
      | zero =>
        intro t ht
        exact ⟨t, by simpa using ht, ∅, empty_subset _, by simp⟩
      | succ k ih =>
        intro t ht
        have prev := ih (by omega : k ≤ N+1)
        rw [range_add_one, filter_insert] at ht ⊢
        split_ifs at ht ⊢ with hT
        · have fresh : k ∉ (range k).filter T := fun h =>
            (Nat.lt_irrefl _) (mem_range.mp (mem_filter.mp h).1)
          rw [sum_insert fresh] at ht
          by_cases small : t ≤ W + ∑ v ∈ (range k).filter T, v
          · obtain ⟨b, hb, s, hs, he⟩ := prev t small
            exact ⟨b, hb, s, hs.trans (subset_insert _ _), he⟩
          · have fit : k ≤ W + (∑ v ∈ (range k).filter T, v) + 1 := by
              cases k with
              | zero => omega
              | succ j => have := enough j (by omega); omega
            obtain ⟨b, hb, s, hs, he⟩ := prev (t-k) (by omega)
            refine ⟨b, hb, insert k s, insert_subset_insert _ hs, ?_⟩
            rw [sum_insert (fun h => fresh (hs h))]
            omega
        · exact prev t ht
    intro t ht
    obtain ⟨b, hb, s, hs, he⟩ := cover (t+1) (by omega) t (enough t ht)
    exact ⟨b, hb, s, fun v hv => (mem_filter.mp (hs hv)).2, he⟩


def H1 : Prop :=
  ∀ n : ℕ, 602542 ≤ n → n ≤ 602542 + 2*2^128 →
    ∃ s : Finset ℕ, (∀ v ∈ s, v < 2^128 ∧
      (∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧ 1 < Nat.gcd v 4296227845) ∧
      (∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬u ∣ v) ∧ ∑ v ∈ s,v = n

def H2 : Prop :=
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  let allowed := fun v : ℕ => 2^128 ≤ v ∧ weight v ∧
    ∀ u, weight u → u < 2^128 → 1 < Nat.gcd u 4296227845 → ¬ u ∣ v
  ∀ t : ℕ, ∃ s : Finset ℕ, (∀ v ∈ s, v ≤ t ∧ allowed v ∧
      ∀ u, allowed u → u < v → ¬u ∣ v) ∧ t ≤ 2*2^128 + ∑ v ∈ s,v

theorem main : H1 → H2 → OMA.R_oeis_a000041_R1.H2 := by
  classical
  intro start supply n hn
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  let allowed := fun v : ℕ => 2^128 ≤ v ∧ weight v ∧
    ∀ u, weight u → u < 2^128 → 1 < Nat.gcd u 4296227845 → ¬u ∣ v
  let minimal := fun v : ℕ => allowed v ∧ ∀ u, allowed u → u < v → ¬u ∣ v
  have enough (t : ℕ) : t ≤ 2*2^128 + ∑ v ∈ (range (t+1)).filter minimal, v := by
    obtain ⟨s,mem,cap⟩ := supply t
    have sub : s ⊆ (range (t+1)).filter minimal := by
      intro v hv
      exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem v hv).1; omega), (mem v hv).2⟩
    exact cap.trans (Nat.add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (f := id) sub (fun _ _ _ => Nat.zero_le _)) _)
  obtain ⟨b,hb,s,hs,he⟩ := ((covered_iff_mass minimal (2*2^128) (n-602542)).2
    (fun t _ => enough t)) (n-602542) le_rfl
  obtain ⟨core,hc,hanti,hsum⟩ := start (b+602542) (by omega) (by omega)
  have sep (u) (hu : u ∈ core) (v) (hv : v ∈ s) : u < v :=
    lt_of_lt_of_le (hc u hu).1 (hs v hv).1.1
  have dis : Disjoint core s := disjoint_left.mpr fun u hu hv => (lt_irrefl u) (sep u hu u hv)
  have hw (v) (hv : v ∈ core ∪ s) : weight v := by
    rcases mem_union.mp hv with h | h
    · exact (hc v h).2.1
    · exact (hs v h).1.2.1
  have pos (v) (hv : weight v) : 0 < v := by obtain ⟨k,_,rfl⟩ := hv; omega
  have ha (u) (hu : u ∈ core ∪ s) (v) (hv : v ∈ core ∪ s) (hne : u ≠ v) : ¬u ∣ v := by
    by_cases lt : u < v
    · rcases mem_union.mp hv with c | t
      · rcases mem_union.mp hu with l | r
        · exact hanti u l v c hne
        · exact False.elim ((Nat.lt_asymm lt) (sep v c u r))
      · rcases mem_union.mp hu with l | r
        · exact (hs v t).1.2.2 u (hc u l).2.1 (hc u l).1 (hc u l).2.2
        · exact (hs v t).2 u (hs u r).1 lt
    · exact fun d => hne (le_antisymm (Nat.le_of_dvd (pos v (hw v hv)) d) (by omega))
  let e := (core ∪ s).equivFin.symm
  refine ⟨(core ∪ s).card, fun i => (e i).val, fun i => hw _ (e i).property, ?_, ?_⟩
  · intro i j hij
    exact ha _ (e i).property _ (e j).property (fun h => hij (e.injective (Subtype.ext h)))
  · calc
      ∑ i, (e i).val = ∑ j : ↥(core ∪ s), j.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ v ∈ core ∪ s, v := Finset.sum_coe_sort _ id
      _ = n := by rw [sum_union dis, hsum]; omega

end OMA.R_oeis_a000041_R1_H2_R3
