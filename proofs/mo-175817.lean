import OMAStatements.S_mo_175817
import Mathlib

open OMA.S_mo_175817

private abbrev R := ZMod 4
private abbrev M := R × R
private def L (s : R) : Submodule R M := LinearMap.ker (LinearMap.snd R R R - s • LinearMap.fst R R R)
private def P : Submodule R M := LinearMap.ker ((2 : R) • LinearMap.snd R R R)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175817.main) := by
  intro h
  let _ : Nontrivial R := ⟨0, 1, by decide⟩
  have hLP : L 0 ⊔ L 2 = P := by
    ext x; rw [Submodule.mem_sup]
    change (∃ u : M, u.2 - 0 * u.1 = 0 ∧ ∃ v : M, v.2 - 2 * v.1 = 0 ∧ u + v = x) ↔ 2 * x.2 = 0
    exact (by decide : ∀ x : M, (∃ u : M, u.2 - 0 * u.1 = 0 ∧ ∃ v : M, v.2 - 2 * v.1 = 0 ∧ u + v = x) ↔ 2 * x.2 = 0) x
  have hL (s : R) : (L s).colon Set.univ = ⊥ := le_bot_iff.1 fun r hr => by
    simpa [L] using Submodule.mem_colon.1 hr (0, 1) trivial
  have hPp : primeSubmodule P := ⟨fun ht => (by decide : (2 : R) * 1 ≠ 0) (ht ▸ Submodule.mem_top : ((0, 1) : M) ∈ P),
    fun r m => by
      simp only [P, LinearMap.mem_ker, Submodule.mem_colon, Set.mem_univ, forall_const]
      exact (by decide : ∀ (r : R) (m : M), 2 * (r * m.2) = 0 → (∀ y : M, 2 * (r * y.2) = 0) ∨ 2 * m.2 = 0) r m⟩
  have hPr : primeRadical P = P := le_antisymm (sInf_le ⟨le_rfl, hPp⟩) (le_sInf fun _ hQ => hQ.1)
  have hPc (r : R) : r ∈ P.colon Set.univ ↔ 2 * r = 0 := by
    simp only [P, LinearMap.mem_ker, Submodule.mem_colon, Set.mem_univ, forall_const]
    exact (by decide : ∀ r : R, (∀ y : M, 2 * (r * y.2) = 0) ↔ 2 * r = 0) r
  have heq : P.colon Set.univ = (⊥ : Ideal R).radical := Ideal.ext fun r => by
    rw [hPc, Ideal.mem_radical_iff]
    exact ⟨fun hr => ⟨2, (by decide : ∀ r : R, 2 * r = 0 → r ^ 2 = 0) r hr⟩, fun ⟨k, hk⟩ => by
      by_contra h2
      obtain ⟨t, ht⟩ := (by decide : ∀ s : R, 2 * s ≠ 0 → ∃ t, s * t = 1) r h2
      exact (isUnit_iff_exists_inv.2 ⟨t, ht⟩).not_isNilpotent ⟨k, hk⟩⟩
  have hm := h R M (L 0) (L 2)
  rw [hLP, hPr, hL, hL, sup_idem] at hm
  have hm2 : (2 : R) ∈ P.colon Set.univ := (hPc 2).2 (by decide)
  rw [hm heq] at hm2
  exact (by decide : (2 : R) ≠ 0) hm2
