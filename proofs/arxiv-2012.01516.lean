import OMAStatements.S_arxiv_2012_01516
import Mathlib

-- Lemma 4.10, Propositions 4.11, 4.12 and Lemma 4.17 of arXiv:2012.01516. A true point on the
-- floor stays true when its i-th coordinate is raised, and both points have the same collapse.
-- The inverse of eta restricts h to the floor and the ceiling in the last direction.

namespace OMA.Proof_arxiv_2012_01516

open OMA.S_arxiv_2012_01516

theorem tle : ∀ b : Bool, true ≤ b → b = true := by decide

theorem l410 {n : ℕ} (i : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → Bool) (hf : Monotone f) :
    col i (truthSet f ∩ floor i) ⊆ col i (truthSet f ∩ ceiling i) := by
  rintro x ⟨y, ⟨hy, -⟩, rfl⟩
  refine ⟨Function.update y i true, ⟨?_, ?_⟩, ?_⟩
  · have hle : y ≤ Function.update y i true := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    have := hf hle
    have hy' : f y = true := hy
    rw [hy'] at this
    exact tle _ this
  · simp [ceiling]
  · funext j
    simp [Fin.removeNth]

theorem colmono {n : ℕ} (i : Fin (n + 1)) {U V : Set (Fin (n + 1) → Bool)} (h : U ⊆ V) :
    col i U ⊆ col i V := Set.image_mono h

theorem etamono {n : ℕ} (f g : (Fin n → Bool) → Bool) (hf : Monotone f) (hg : Monotone g)
    (hfg : truthSet f ⊆ truthSet g) : Monotone (eta f g) := by
  intro y z hyz
  have hi : Fin.init y ≤ Fin.init z := fun j => hyz _
  have hl := hyz (Fin.last n)
  have hfg' : ∀ x, f x ≤ g x := by
    intro x
    cases hx : f x
    · exact Bool.false_le _
    · have : g x = true := hfg hx
      rw [this]
  unfold eta
  cases hy : y (Fin.last n) <;> cases hz : z (Fin.last n)
  · simpa using hf hi
  · simpa using (hf hi).trans (hfg' _)
  · rw [hy, hz] at hl
    exact absurd (tle _ hl) (by decide)
  · simpa using hg hi

end OMA.Proof_arxiv_2012_01516

open OMA.S_arxiv_2012_01516 OMA.Proof_arxiv_2012_01516 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01516.main := by
  refine ⟨fun n i f hf => l410 i f hf, fun n i f g _ _ hfg => ⟨?_, ?_⟩,
    fun n i f g hf _ hfg => ?_, fun n f g => etamono f g, fun n h hh => ?_⟩
  · exact colmono i (Set.inter_subset_inter_left _ hfg)
  · exact colmono i (Set.inter_subset_inter_left _ hfg)
  · exact (l410 i f hf).trans (colmono i (Set.inter_subset_inter_left _ hfg))
  · have hs : ∀ b : Bool, Monotone (fun x : Fin n → Bool => h (Fin.snoc x b)) := by
      intro b x x' hx
      apply hh
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp
      · simpa using hx k
    refine ⟨(fun x => h (Fin.snoc x false), fun x => h (Fin.snoc x true)),
      ⟨hs false, hs true, ?_, ?_⟩, ?_⟩
    · intro x hx
      have hle : (Fin.snoc x false : Fin (n + 1) → Bool) ≤ Fin.snoc x true := by
        intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp
        · simp
      have := hh hle
      have hx' : h (Fin.snoc x false) = true := hx
      rw [hx'] at this
      exact tle _ this
    · funext y
      unfold eta
      cases hy : y (Fin.last n)
      · simp only [Bool.false_eq_true, if_false]
        rw [← hy, Fin.snoc_init_self]
      · simp only [if_true]
        rw [← hy, Fin.snoc_init_self]
    · rintro ⟨f, g⟩ ⟨-, -, -, he⟩
      subst he
      refine Prod.ext ?_ ?_
      · funext x
        simp [eta]
      · funext x
        simp [eta]
