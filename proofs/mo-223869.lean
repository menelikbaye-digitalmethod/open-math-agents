import OMAStatements.S_mo_223869

/-!
Both parts follow from one compactness lemma. Let `I` be a nonempty compact space and
`a : I → Fin m → ℝ` continuous, and put `φ c i = |mix c (a i)|` on (simplex) × `I`.

* The sets `{c | ∀ i, t ≤ φ c i}`, for the `t` for which they are nonempty, form a chain of
  nonempty closed subsets of the compact simplex, so they have a common point `c`.
* For that `c`, pick `i₀` minimising `φ c ·`. Then `t ≤ φ c i₀` iff `t ≤ φ c i` for all `i`.
* If every finite `F ⊆ I` admits signs and weights with `t ≤ ± mix`, then the closed sets
  `{c | t ≤ φ c i}` have the finite intersection property, so some `c'` satisfies `t ≤ φ c' i` for all
  `i`, and hence `t ≤ φ c i₀` by the choice of `c`. The converse uses the signs of `mix c (a i)`.
-/

namespace MO223869

open OMA.S_mo_223869

variable {m : ℕ}

theorem continuous_mix {I : Type} [TopologicalSpace I] (a : I → Fin m → ℝ) (ha : Continuous a) :
    Continuous fun q : Weights m × I => |mix q.1 (a q.2)| := by
  unfold mix
  refine continuous_abs.comp (continuous_finsetSum _ fun j _ => ?_)
  exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_apply j).comp (ha.comp continuous_snd))

theorem le_abs_of_sign {x t : ℝ} (b : Bool) (h : t ≤ if b then x else -x) : t ≤ |x| := by
  split_ifs at h
  · exact h.trans (le_abs_self x)
  · exact h.trans (neg_le_abs x)

theorem general {I : Type} [TopologicalSpace I] [CompactSpace I] [Nonempty I] [NeZero m]
    (a : I → Fin m → ℝ) (ha : Continuous a) :
    ∃ (c : Weights m) (i₀ : I), ∀ t : ℝ,
      (t ≤ |mix c (a i₀)| ↔ ∀ F : Finset I, signLP (fun k : F => a k.val) t) ∧
      (t ≤ |mix c (a i₀)| ↔ ∀ i, t ≤ |mix c (a i)|) := by
  have hcomp : CompactSpace (Weights m) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin m))
  have hne : Nonempty (Weights m) := ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩
  have hφ := continuous_mix a ha
  have hcl : ∀ (t : ℝ) (i : I), IsClosed {c : Weights m | t ≤ |mix c (a i)|} := fun t i =>
    isClosed_le continuous_const (hφ.comp (Continuous.prodMk_left i))
  have hcl' : ∀ t : ℝ, IsClosed {c : Weights m | ∀ i, t ≤ |mix c (a i)|} := by
    intro t
    have e : {c : Weights m | ∀ i, t ≤ |mix c (a i)|}
        = ⋂ i, {c : Weights m | t ≤ |mix c (a i)|} := by
      ext c
      simp
    rw [e]
    exact isClosed_iInter (hcl t)
  have hT0 : ∃ c : Weights m, ∀ i, (0 : ℝ) ≤ |mix c (a i)| :=
    ⟨Classical.arbitrary _, fun i => abs_nonneg _⟩
  have hA : (⋂ t : {t : ℝ // ∃ c : Weights m, ∀ i, t ≤ |mix c (a i)|},
      {c : Weights m | ∀ i, (t : ℝ) ≤ |mix c (a i)|}).Nonempty := by
    have hT : Nonempty {t : ℝ // ∃ c : Weights m, ∀ i, t ≤ |mix c (a i)|} := ⟨⟨0, hT0⟩⟩
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_ ?_ ?_
    · intro t1 t2
      rcases le_total (t1 : ℝ) t2 with h | h
      · exact ⟨t2, fun c hc i => h.trans (hc i), fun c hc => hc⟩
      · exact ⟨t1, fun c hc => hc, fun c hc i => h.trans (hc i)⟩
    · intro t
      exact t.2
    · intro t
      exact (hcl' t).isCompact
    · intro t
      exact hcl' t
  obtain ⟨c, hc⟩ := hA
  have hc' : ∀ t : ℝ, (∃ c' : Weights m, ∀ i, t ≤ |mix c' (a i)|) → ∀ i, t ≤ |mix c (a i)| :=
    fun t ht i => (Set.mem_iInter.mp hc ⟨t, ht⟩) i
  obtain ⟨i₀, -, hi₀⟩ := (isCompact_univ : IsCompact (Set.univ : Set I)).exists_isMinOn
    Set.univ_nonempty (hφ.comp (Continuous.prodMk_right c)).continuousOn
  have hmin : ∀ i, |mix c (a i₀)| ≤ |mix c (a i)| := fun i => hi₀ (Set.mem_univ i)
  refine ⟨c, i₀, fun t => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · intro ht F
    refine ⟨fun k => decide (0 ≤ mix c (a k.val)), c, fun k => ?_⟩
    have h1 : t ≤ |mix c (a k.val)| := ht.trans (hmin k.val)
    by_cases h0 : 0 ≤ mix c (a k.val)
    · rw [abs_of_nonneg h0] at h1
      simpa [h0] using h1
    · rw [abs_of_neg (not_le.mp h0)] at h1
      simpa [h0] using h1
  · intro hF
    refine hc' t ?_ i₀
    have hfip := IsCompact.inter_iInter_nonempty
      (isCompact_univ : IsCompact (Set.univ : Set (Weights m)))
      (fun i : I => {c : Weights m | t ≤ |mix c (a i)|}) (hcl t) (fun u => by
        obtain ⟨sign, c', hs⟩ := hF u
        refine ⟨c', Set.mem_univ _, ?_⟩
        rw [Set.mem_iInter₂]
        intro i hi
        exact le_abs_of_sign (sign ⟨i, hi⟩) (hs ⟨i, hi⟩))
    obtain ⟨c', -, hc2⟩ := hfip
    exact ⟨c', fun i => Set.mem_iInter.mp hc2 i⟩
  · intro ht i
    exact ht.trans (hmin i)
  · intro h
    exact h i₀

end MO223869

theorem OMA.solution : type_of% @OMA.S_mo_223869.main := by
  refine ⟨?_, ?_⟩
  · intro n m _ _ A
    have hn : Nonempty (Fin n) := ⟨0⟩
    obtain ⟨c, i, h⟩ := MO223869.general (I := Fin n) (fun i => A i)
      continuous_of_discreteTopology
    refine ⟨c, i, fun t => ⟨?_, (h t).2⟩⟩
    rw [(h t).1]
    constructor
    · intro hF
      obtain ⟨sign, c', hs⟩ := hF Finset.univ
      exact ⟨fun k => sign ⟨k, Finset.mem_univ k⟩, c', fun k => hs ⟨k, Finset.mem_univ k⟩⟩
    · rintro ⟨sign, c', hs⟩ F
      exact ⟨fun k => sign k.val, c', fun k => hs k.val⟩
  · intro d m _ X hX hne f hf
    have hcomp : CompactSpace X := isCompact_iff_compactSpace.mp hX
    have hnonempty : Nonempty X := hne.to_subtype
    obtain ⟨c, x₀, h⟩ := MO223869.general (I := X) (fun x => fun j => f j x.val)
      (continuous_pi fun j => continuousOn_iff_continuous_domRestrict.mp (hf j).continuousOn)
    exact ⟨c, x₀, h⟩
