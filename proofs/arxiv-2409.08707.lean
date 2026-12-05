import OMAStatements.S_arxiv_2409_08707
import Mathlib

-- Lemma 4.2 of arXiv:2409.08707. Symmetry, non-negativity and vanishing on constant tuples are
-- direct. Polygon inequality for the maximum: with a maximising pair a, b, the terms i = a and
-- i = b already dominate d(z, x_b) + d(x_a, z). For the minimum: each term is either a distance
-- between two untouched entries (at least the minimum) or a distance d(x_c, z) with c different
-- from i; in the latter case the terms i and c give d(x_c, z) + d(x_e, z) with e different from c.

namespace OMA.Proof_arxiv_2409_08707

open OMA.S_arxiv_2409_08707

variable {X : Type*} [MetricSpace X] {m : ℕ}

theorem min_le (hm : 2 ≤ m) (x : Fin m → X) (a b : Fin m) (hab : a ≠ b) :
    Dmin hm x ≤ dist (x a) (x b) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact Finset.inf'_le (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
      (show (a, b) ∈ pairs m by simp [pairs, h])
  · rw [dist_comm]
    exact Finset.inf'_le (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
      (show (b, a) ∈ pairs m by simp [pairs, h])

theorem le_max (hm : 2 ≤ m) (x : Fin m → X) (a b : Fin m) (hab : a ≠ b) :
    dist (x a) (x b) ≤ Dmax hm x := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact Finset.le_sup' (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
      (show (a, b) ∈ pairs m by simp [pairs, h])
  · rw [dist_comm]
    exact Finset.le_sup' (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
      (show (b, a) ∈ pairs m by simp [pairs, h])

theorem min_att (hm : 2 ≤ m) (x : Fin m → X) :
    ∃ a b : Fin m, a ≠ b ∧ Dmin hm x = dist (x a) (x b) := by
  obtain ⟨p, hp, h⟩ := Finset.exists_mem_eq_inf'
    (⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩ : (pairs m).Nonempty)
    (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
  have : p.1 < p.2 := by simpa [pairs] using hp
  exact ⟨p.1, p.2, this.ne, h⟩

theorem max_att (hm : 2 ≤ m) (x : Fin m → X) :
    ∃ a b : Fin m, a ≠ b ∧ Dmax hm x = dist (x a) (x b) := by
  obtain ⟨p, hp, h⟩ := Finset.exists_mem_eq_sup'
    (⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩ : (pairs m).Nonempty)
    (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
  have : p.1 < p.2 := by simpa [pairs] using hp
  exact ⟨p.1, p.2, this.ne, h⟩

theorem min_nonneg (hm : 2 ≤ m) (x : Fin m → X) : 0 ≤ Dmin hm x := by
  obtain ⟨a, b, -, h⟩ := min_att hm x
  rw [h]; exact dist_nonneg

theorem max_nonneg (hm : 2 ≤ m) (x : Fin m → X) : 0 ≤ Dmax hm x := by
  obtain ⟨a, b, -, h⟩ := max_att hm x
  rw [h]; exact dist_nonneg

theorem min_perm_le (hm : 2 ≤ m) (σ : Equiv.Perm (Fin m)) (x : Fin m → X) :
    Dmin hm (x ∘ σ) ≤ Dmin hm x := by
  obtain ⟨a, b, hab, h⟩ := min_att hm x
  have := min_le hm (x ∘ σ) (σ.symm a) (σ.symm b) (fun e => hab (σ.symm.injective e))
  simpa [h] using this

theorem max_perm_le (hm : 2 ≤ m) (σ : Equiv.Perm (Fin m)) (x : Fin m → X) :
    Dmax hm x ≤ Dmax hm (x ∘ σ) := by
  obtain ⟨a, b, hab, h⟩ := max_att hm x
  have := le_max hm (x ∘ σ) (σ.symm a) (σ.symm b) (fun e => hab (σ.symm.injective e))
  simpa [h] using this

theorem two_le_sum (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (a b : Fin m) (hab : a ≠ b) :
    f a + f b ≤ ∑ i, f i := by
  rw [← Finset.sum_pair hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)

theorem max_poly (hm : 2 ≤ m) (x : Fin m → X) (z : X) :
    Dmax hm x ≤ ∑ i, Dmax hm (Function.update x i z) := by
  obtain ⟨a, b, hab, h⟩ := max_att hm x
  have h1 := le_max hm (Function.update x a z) a b hab
  have h2 := le_max hm (Function.update x b z) a b hab
  rw [Function.update_self, Function.update_of_ne hab.symm] at h1
  rw [Function.update_self, Function.update_of_ne hab] at h2
  have h3 := two_le_sum (fun i => Dmax hm (Function.update x i z)) (fun i => max_nonneg hm _)
    a b hab
  have h4 := dist_triangle (x a) z (x b)
  linarith

theorem min_poly (hm : 2 ≤ m) (x : Fin m → X) (z : X) :
    Dmin hm x ≤ ∑ i, Dmin hm (Function.update x i z) := by
  have key : ∀ i : Fin m, Dmin hm x ≤ Dmin hm (Function.update x i z) ∨
      ∃ c, c ≠ i ∧ Dmin hm (Function.update x i z) = dist (x c) z := by
    intro i
    obtain ⟨a, b, hab, h⟩ := min_att hm (Function.update x i z)
    by_cases ha : a = i
    · subst ha
      right
      refine ⟨b, hab.symm, ?_⟩
      rw [h, Function.update_self, Function.update_of_ne hab.symm, dist_comm]
    · by_cases hb : b = i
      · subst hb
        right
        refine ⟨a, ha, ?_⟩
        rw [h, Function.update_self, Function.update_of_ne ha]
      · left
        rw [h, Function.update_of_ne ha, Function.update_of_ne hb]
        exact min_le hm x a b hab
  have hnn : ∀ i, 0 ≤ Dmin hm (Function.update x i z) := fun i => min_nonneg hm _
  by_cases hg : ∃ i, Dmin hm x ≤ Dmin hm (Function.update x i z)
  · obtain ⟨i, hi⟩ := hg
    exact hi.trans (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
  · have hg' : ∀ i, ∃ c, c ≠ i ∧ Dmin hm (Function.update x i z) = dist (x c) z := by
      intro i
      rcases key i with h | h
      · exact absurd ⟨i, h⟩ hg
      · exact h
    obtain ⟨c, hc, h1⟩ := hg' ⟨0, by omega⟩
    obtain ⟨e, he, h2⟩ := hg' c
    have h3 := two_le_sum (fun i => Dmin hm (Function.update x i z)) hnn _ c hc.symm
    have h4 := min_le hm x c e he.symm
    have h5 := dist_triangle (x c) z (x e)
    have h6 := dist_comm (x e) z
    linarith

end OMA.Proof_arxiv_2409_08707

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_08707.main := by
  intro X _ m hm
  refine ⟨⟨OMA.Proof_arxiv_2409_08707.min_nonneg hm, ?_, ?_, OMA.Proof_arxiv_2409_08707.min_poly hm⟩,
    ⟨OMA.Proof_arxiv_2409_08707.max_nonneg hm, ?_, ?_, OMA.Proof_arxiv_2409_08707.max_poly hm⟩⟩
  · intro σ x
    refine le_antisymm (OMA.Proof_arxiv_2409_08707.min_perm_le hm σ x) ?_
    have := OMA.Proof_arxiv_2409_08707.min_perm_le hm σ.symm (x ∘ σ)
    simpa [Function.comp_assoc] using this
  · intro a
    obtain ⟨i, j, -, h⟩ := OMA.Proof_arxiv_2409_08707.min_att hm (fun _ : Fin m => a)
    rw [h, dist_self]
  · intro σ x
    refine le_antisymm ?_ (OMA.Proof_arxiv_2409_08707.max_perm_le hm σ x)
    have := OMA.Proof_arxiv_2409_08707.max_perm_le hm σ.symm (x ∘ σ)
    simpa [Function.comp_assoc] using this
  · intro a
    obtain ⟨i, j, -, h⟩ := OMA.Proof_arxiv_2409_08707.max_att hm (fun _ : Fin m => a)
    rw [h, dist_self]
