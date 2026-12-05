import OMAStatements.S_mo_479630
import Mathlib

open OMA.S_mo_479630

universe u v

private theorem gen {I : Type u} {D : Type v} [PartialOrder I] [CompleteLattice D] (a : I → D) :
    Monotone a ↔ a ≤ box a := by
  constructor
  · intro ha i
    exact le_iInf fun j => ha j.2.le
  · intro h i j hij
    rcases hij.lt_or_eq with hlt | heq
    · exact (h i).trans (iInf_le (fun k : {k : I // i < k} => a k.1) ⟨j, hlt⟩)
    · rw [heq]

private theorem nat_shift {D : Type v} [CompleteLattice D] (a : ℕ → D) (ha : Monotone a) :
    box a = fun n => a (n + 1) := by
  funext n
  apply le_antisymm
  · exact iInf_le (fun k : {k : ℕ // n < k} => a k.1) ⟨n + 1, Nat.lt_succ_self n⟩
  · exact le_iInf fun j => ha (Nat.succ_le_of_lt j.2)

private theorem nogo : ¬ ∃ f : WithTop ℕ → WithTop ℕ,
    ∀ a : WithTop ℕ → Bool, Monotone a ↔ ∀ i, a i ≤ a (f i) := by
  classical
  rintro ⟨f, hf⟩
  have htop : f ⊤ = ⊤ := by
    have hm : Monotone (fun i : WithTop ℕ => decide (i = ⊤)) := by
      intro i j hij
      by_cases hi : i = ⊤
      · subst hi
        have : j = ⊤ := top_le_iff.mp hij
        simp [this]
      · simp [hi]
    have := (hf _).1 hm ⊤
    by_contra hne
    simp only [hne, decide_true, decide_false] at this
    exact absurd this (by decide)
  let R : Set (WithTop ℕ) := {j | ∃ k, f^[k] 0 = j}
  have hR : Monotone (fun i : WithTop ℕ => decide (i ∈ R)) := by
    refine (hf _).2 fun i => ?_
    by_cases hi : i ∈ R
    · obtain ⟨k, hk⟩ := hi
      have : f i ∈ R := ⟨k + 1, by rw [Function.iterate_succ_apply', hk]⟩
      simp [this]
    · simp [hi]
  have hall : ∀ j, j ∈ R := by
    intro j
    have h0 : (0 : WithTop ℕ) ∈ R := ⟨0, rfl⟩
    have hle : (0 : WithTop ℕ) ≤ j := by
      cases j with
      | top => exact le_top
      | coe n => exact WithTop.coe_le_coe.mpr (Nat.zero_le n)
    have := hR hle
    by_contra hj
    simp only [h0, hj, decide_true, decide_false] at this
    exact absurd this (by decide)
  obtain ⟨K, hK⟩ := hall ⊤
  have hstay : ∀ m, f^[K + m] 0 = ⊤ := by
    intro m
    induction m with
    | zero => simpa using hK
    | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, htop]
  have hsub : Set.range (fun n : ℕ => (n : WithTop ℕ)) ⊆
      (fun k => f^[k] 0) '' (Set.Iio K) := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := hall n
    refine ⟨k, ?_, hk⟩
    by_contra hkK
    have := hstay (k - K)
    rw [Nat.add_sub_cancel' (not_lt.mp hkK), hk] at this
    exact WithTop.coe_ne_top this
  have hfin : (Set.range (fun n : ℕ => (n : WithTop ℕ))).Finite :=
    ((Set.finite_Iio K).image _).subset hsub
  exact Set.infinite_range_of_injective WithTop.coe_injective hfin

theorem OMA.solution : type_of% @OMA.S_mo_479630.main := by
  refine ⟨fun l D _ a => gen a, fun D _ a ha => nat_shift a ha, nogo⟩
