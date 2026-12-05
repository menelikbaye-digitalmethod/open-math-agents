import OMAStatements.S_arxiv_2207_13455
import Mathlib

open OMA.S_arxiv_2207_13455 Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_13455.main := by
  classical
  intro X _ _ ⟨le, hlin, hF⟩ U hU hcov
  have := hlin
  by_contra hno
  have hpick (k : ℕ) : ∃ p, ∀ j ≤ k, p ∉ U j := by
    obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 fun e => hno ⟨k + 1, e⟩
    exact ⟨p, fun j hj hpj => hp (mem_iUnion₂.2 ⟨j, by omega, hpj⟩)⟩
  choose x hx using hpick
  have hcv (y : X) : ∃ j, y ∈ U j := mem_iUnion.1 (hcov.symm ▸ mem_univ y)
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq le x
  have hTc : IsClosed (range (x ∘ g)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨j, hj⟩ := hcv y
    let F : Set X := ((Finset.range j).image x : Set X) \ {y}
    refine ⟨U j \ F, fun z ⟨hzU, hzF⟩ ⟨n, hzn⟩ => ?_,
      (hU j).sdiff (((Finset.range j).image x).finite_toSet.diff).isClosed, hj, fun h => h.2 rfl⟩
    dsimp only [Function.comp_apply] at hzn; subst hzn
    have hk : g n < j := by by_contra hge; exact hx (g n) j (by omega) hzU
    by_cases hny : x (g n) = y
    · exact hy (hny ▸ ⟨n, rfl⟩)
    · exact hzF ⟨Finset.mem_coe.2 (Finset.mem_image.2 ⟨g n, Finset.mem_range.2 hk, rfl⟩), hny⟩
  obtain ⟨⟨_, ⟨k0, rfl⟩, ha⟩, _, ⟨k, rfl⟩, hb⟩ := hF _ hTc ⟨_, 0, rfl⟩
  rcases hg with hinc | hdec
  · obtain ⟨j, hj⟩ := hcv (x (g k))
    have heq : x (g (k + j + 1)) = x (g k) :=
      antisymm (hb _ ⟨k + j + 1, rfl⟩) (hinc k (k + j + 1) (by omega))
    have hge : j ≤ g (k + j + 1) := (Nat.le_add_left j k).trans ((Nat.le_succ _).trans (g.strictMono.id_le _))
    exact hx (g (k + j + 1)) j hge (heq ▸ hj)
  · exact hdec k0 (k0 + 1) k0.lt_succ_self (ha _ ⟨k0 + 1, rfl⟩)
