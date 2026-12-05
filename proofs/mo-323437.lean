import OMAStatements.S_mo_323437
import Mathlib

open Set

private lemma same_value {g : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (hc : ContinuousOn g (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) : g b = g a := by
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope g h hc (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
  rw [(hd s hs).deriv] at he
  have hz := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr h.ne')
  exact sub_eq_zero.mp hz

theorem OMA.solution : type_of% @OMA.S_mo_323437.main := by
  intro p u hu
  rintro ⟨x, hx0, hinit, hode⟩
  let g := fun t : ℝ => x t + (t * deriv x t) / 2
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt g 0 t := by
    obtain ⟨hx, hv⟩ := hode t ht
    have hd := hx.hasDerivAt.add (((hasDerivAt_id t).mul hv).div_const 2)
    change HasDerivAt g (deriv x t + (1 * deriv x t + t * (-(3 / t) * deriv x t)) / 2) t at hd
    have he : deriv x t + (1 * deriv x t + t * (-(3 / t) * deriv x t)) / 2 = 0 := by field_simp [ht.ne'] <;> ring
    rwa [he] at hd
  have hgab (a b : ℝ) (ha : 0 < a) (hab : a < b) : g b = g a :=
    same_value hab (fun s hs => (hg s (ha.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => hg s (ha.trans hs.1))
  have hval (t : ℝ) (ht : 0 < t) : g t = g 1 := by
    rcases lt_trichotomy t 1 with h|h|h
    · exact (hgab t 1 ht h).symm
    · rw [h]
    · exact hgab 1 t one_pos h
  let k := fun t : ℝ => t ^ 2 * (x t - g 1)
  have hk (t : ℝ) (ht : 0 < t) : HasDerivAt k 0 t := by
    have hd := ((hasDerivAt_id t).pow 2).mul ((hode t ht).1.hasDerivAt.sub_const (g 1))
    have he := hval t ht
    change x t + t * deriv x t / 2 = g 1 at he
    change HasDerivAt k ((2 : ℕ) * t ^ (2 - 1 : ℕ) * 1 * (x t - g 1) + t ^ 2 * deriv x t) t at hd
    have hz : ((2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ) * 1 * (x t - g 1) + t ^ 2 * deriv x t = 0 := by rw [← he]; norm_num <;> ring
    rwa [hz] at hd
  have hxc : ContinuousOn x (Ici 0) := by
    intro s hs
    rcases eq_or_lt_of_le (show 0 ≤ s from hs) with h|h
    · subst s; exact hinit.continuousWithinAt
    · exact (hode s h).1.continuousAt.continuousWithinAt
  have hkc : ContinuousOn k (Ici 0) := (continuousOn_id.pow 2).mul (hxc.sub continuousOn_const)
  have hxpos (t : ℝ) (ht : 0 < t) : x t = g 1 := by
    have he := same_value ht (hkc.mono (fun _ h => h.1)) (fun s hs => hk s hs.1)
    simpa [k, ht.ne', sub_eq_zero] using he
  have hvz (t : ℝ) (ht : 0 < t) : HasDerivAt x 0 t := by
    have he := hval t ht
    change x t + t * deriv x t / 2 = g 1 at he
    rw [hxpos t ht] at he
    have hz : t * deriv x t = 0 := by linarith
    simpa [(mul_eq_zero.mp hz).resolve_left ht.ne'] using (hode t ht).1.hasDerivAt
  have hxall : EqOn x (fun _ => x 0) (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with h|h
    · rw [← h]
    · exact same_value h (hxc.mono (fun _ h => h.1)) (fun s hs => hvz s hs.1)
  have hz : HasDerivWithinAt x 0 (Ici 0) 0 := (hasDerivWithinAt_const 0 (Ici 0) (x 0)).congr hxall rfl
  have hU := uniqueDiffOn_Ici 0 0 (by simp)
  exact hu ((hinit.derivWithin hU).symm.trans (hz.derivWithin hU))
