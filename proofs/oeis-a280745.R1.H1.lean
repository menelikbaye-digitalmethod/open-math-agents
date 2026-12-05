import OMAReductions.R_oeis_a280745_R1
import Mathlib

open OMA.S_oeis_a280745

theorem OMA.solution : OMA.R_oeis_a280745_R1.H1 := by
  intro a ha k hk hp hc
  have hright : ¬ a k ∣ a (k + 1) := hp.coprime_iff_not_dvd.mp hc
  have hnext : a (k + 1) ≠ 0 := by
    intro hzero
    exact hright (hzero ▸ dvd_zero (a k))
  -- The positive next term ensures that the infimum comes from a valid extension.
  let candidates : Set ℕ := {v | ∃ f, Valid f ∧
    (∀ i, 1 ≤ i → i < k + 1 → f i = a i) ∧ f (k + 1) = v}
  have hmin : a (k + 1) = sInf candidates := ha (k + 1) (by omega)
  have hnonempty : candidates.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    exact hnext (by simpa [hempty] using hmin)
  have hmem : a (k + 1) ∈ candidates := hmin.symm ▸ Nat.sInf_mem hnonempty
  obtain ⟨f, ⟨hpos, hinj, hrun⟩, hprefix, hfnext⟩ := hmem
  have hprevIndex : 1 ≤ k - 1 := by omega
  have hfprev : f (k - 1) = a (k - 1) := hprefix (k - 1) hprevIndex (by omega)
  have hfk : f k = a k := hprefix k (by omega) (by omega)
  have hnotFirst : k ≠ 1 := by omega
  have hdiv : a k ∣ a (k - 1) := by
    have h := hrun k (by omega) (a k) hp (hfk.symm ▸ dvd_refl (a k))
    rw [if_neg hnotFirst, hfprev, hfnext] at h
    exact (Xor.or h).resolve_right hright
  have hprevPos : 0 < a (k - 1) := hfprev ▸ hpos (k - 1) hprevIndex
  have hdistinct : a (k - 1) ≠ a k := by
    intro heq
    have heqIndex := hinj (k - 1) k hprevIndex (by omega) (by rw [hfprev, hfk, heq])
    omega
  obtain ⟨j, hj⟩ := hdiv
  have hj0 : j ≠ 0 := by
    intro hzero
    exact (ne_of_gt hprevPos) (by simpa [hzero] using hj)
  have hj1 : j ≠ 1 := by
    intro hone
    exact hdistinct (by simpa [hone] using hj)
  exact ⟨j, by omega, hj.trans (Nat.mul_comm _ _)⟩
