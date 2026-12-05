import OMAStatements.S_mo_344459
import Mathlib

open Set Function OMA.S_mo_344459

private lemma adv_mono {X : Type*} {S S' : Set (X → X)} {K K' : Set X} (hS : S ⊆ S')
    (hK : K ⊆ K') : advance S K ⊆ advance S' K' := by
  intro x hx
  simp only [advance, mem_iUnion, mem_image] at hx ⊢
  obtain ⟨f, hf, y, hy, rfl⟩ := hx
  exact ⟨f, hS hf, y, hK hy, rfl⟩

private lemma iter_mono {X : Type*} {S S' : Set (X → X)} (hS : S ⊆ S') :
    ∀ n : ℕ, ∀ {K K' : Set X}, K ⊆ K' → (advance S)^[n] K ⊆ (advance S')^[n] K' := by
  intro n
  induction n with
  | zero => intro K K' h; simpa using h
  | succ n ih =>
    intro K K' h
    rw [iterate_succ_apply', iterate_succ_apply']
    exact adv_mono hS (ih h)

private lemma iter_fix {X : Type*} {S : Set (X → X)} {C : Set X} (h : advance S C = C) :
    ∀ n : ℕ, (advance S)^[n] C = C := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, h]

private lemma approx {X : Type*} [MetricSpace X] (S : Set (X → X)) (K : NNReal) (hK : K < 1)
    (hL : ∀ f ∈ S, LipschitzWith K f) (D E : Set X) (hD : Bornology.IsBounded D)
    (hDD : D ⊆ advance S D) (hE : E.Nonempty) :
    D ⊆ closure (⋃ n : ℕ, (advance S)^[n] E) := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨R, hR⟩ := hD.subset_closedBall e
  have key : ∀ n : ℕ, ∀ x ∈ D, ∃ z ∈ (advance S)^[n] E, dist x z ≤ (K : ℝ) ^ n * R := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact ⟨e, he, by simpa using hR hx⟩
    | succ n ih =>
      intro x hx
      have hx' := hDD hx
      simp only [advance, mem_iUnion, mem_image] at hx'
      obtain ⟨f, hf, y, hy, rfl⟩ := hx'
      obtain ⟨z, hz, hdz⟩ := ih y hy
      refine ⟨f z, ?_, ?_⟩
      · rw [iterate_succ_apply']
        simp only [advance, mem_iUnion, mem_image]
        exact ⟨f, hf, z, hz, rfl⟩
      · calc dist (f y) (f z) ≤ K * dist y z := (hL f hf).dist_le_mul y z
          _ ≤ K * ((K : ℝ) ^ n * R) := by gcongr
          _ = (K : ℝ) ^ (n + 1) * R := by ring
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hR0 : 0 ≤ R := le_trans dist_nonneg (hR hx)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (R + 1) by positivity)
    (show (K : ℝ) < 1 by exact_mod_cast hK)
  obtain ⟨z, hz, hdz⟩ := key n x hx
  refine ⟨z, mem_iUnion.2 ⟨n, hz⟩, lt_of_le_of_lt hdz ?_⟩
  calc (K : ℝ) ^ n * R ≤ (K : ℝ) ^ n * (R + 1) := by gcongr; linarith
    _ < ε / (R + 1) * (R + 1) := by gcongr
    _ = ε := by field_simp

private lemma unifK {X : Type*} [MetricSpace X] (U : Set (X → X)) (hU : U.Finite)
    (h : ∀ f ∈ U, ∃ k : NNReal, ContractingWith k f) :
    ∃ K : NNReal, K < 1 ∧ ∀ f ∈ U, LipschitzWith K f := by
  induction U, hU using Set.Finite.induction_on with
  | empty => exact ⟨0, zero_lt_one, by simp⟩
  | @insert f s _ _ ih =>
    obtain ⟨K, hK, hKs⟩ := ih (fun g hg => h g (mem_insert_of_mem _ hg))
    obtain ⟨k, hk⟩ := h f (mem_insert _ _)
    refine ⟨max K k, max_lt hK hk.1, ?_⟩
    intro g hg
    rcases hg with rfl | hg
    · exact hk.2.weaken (le_max_right _ _)
    · exact (hKs g hg).weaken (le_max_left _ _)

theorem OMA.solution : type_of% @OMA.S_mo_344459.main := by
  intro X _ _ S T A B C hS hT hc hA hB hC
  obtain ⟨K, hK, hL⟩ := unifK (S ∪ T) (hS.union hT) hc
  have hLs : ∀ U ⊆ S ∪ T, ∀ f ∈ U, LipschitzWith K f := fun U hU f hf => hL f (hU hf)
  -- any attractor of a subsystem lies in any set fixed by a bigger system
  have sub : ∀ (U V : Set (X → X)) (D E : Set X), U ⊆ V → V ⊆ S ∪ T →
      IsAttractor U D → IsAttractor V E → D ⊆ E := by
    intro U V D E hUV hV hD hE
    have h1 := approx U K hK (hLs U (hUV.trans hV)) D E hD.2.1.isBounded hD.2.2.symm.le hE.1
    have h2 : (⋃ n : ℕ, (advance U)^[n] E) ⊆ E := by
      refine iUnion_subset fun n => ?_
      calc (advance U)^[n] E ⊆ (advance V)^[n] E := iter_mono hUV n subset_rfl
        _ = E := iter_fix hE.2.2 n
    exact h1.trans ((closure_mono h2).trans hE.2.1.isClosed.closure_subset)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · exact approx (S ∪ T) K hK hL C (A ∪ B) hC.2.1.isBounded hC.2.2.symm.le
        (hA.1.mono subset_union_left)
    · have hAC : A ∪ B ⊆ C := union_subset (sub S (S ∪ T) A C subset_union_left subset_rfl hA hC)
        (sub T (S ∪ T) B C subset_union_right subset_rfl hB hC)
      refine closure_minimal (iUnion_subset fun n => ?_) hC.2.1.isClosed
      calc (advance (S ∪ T))^[n] (A ∪ B) ⊆ (advance (S ∪ T))^[n] C := iter_mono subset_rfl n hAC
        _ = C := iter_fix hC.2.2 n
  · intro D hD
    exact subset_inter (sub (S ∩ T) S D A inter_subset_left subset_union_left hD hA)
      (sub (S ∩ T) T D B inter_subset_right subset_union_right hD hB)
  · intro D hD
    exact sub (S \ T) S D A diff_subset subset_union_left hD hA
  · intro D hD
    exact sub (T \ S) T D B diff_subset subset_union_right hD hB
