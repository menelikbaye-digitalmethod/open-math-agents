import OMAReductions.R_oeis_a261302_R1_H2_R1

namespace OMA.R_oeis_a261302_R1_H2_R1_H1_R1

open OMA.S_oeis_a261302 (a)
open OMA.R_oeis_a261302_R1 (step restart gcd_dvd_candidate block_terminates)
open OMA.R_oeis_a261302_R1_H2_R1 (unit_stretch gap_before_full)

def H1 : Prop :=
  ∀ start stop : ℕ, 27 ≤ start → start < stop → a start = 0 → a stop = 0 →
    (∀ mid, start < mid → mid < stop → 0 < a mid) →
    let jumps := (Finset.Ioo start stop).filter (fun mid => 1 < Nat.gcd (a mid) (2 * mid + 1))
    21 * (jumps.card * (6 * start + 5).sqrt) + 40 < 8 * start

def H2 : Prop :=
  ∀ start stop : ℕ, 27 ≤ start → start < stop → a start = 0 → a stop = 0 →
    (∀ mid, start < mid → mid < stop → 0 < a mid) →
    let jumps := (Finset.Ioo start stop).filter (fun mid => 1 < Nat.gcd (a mid) (2 * mid + 1))
    (∑ mid ∈ Finset.Ioo start stop, (Nat.gcd (a mid) (2 * mid + 1) - 1)) ≤
      jumps.card * (6 * start + 5).sqrt

theorem jump_budget (index : ℕ) (hindex : 1 ≤ index) (hpos : 0 < a index)
    (hjump : 1 < Nat.gcd (a index) (2 * index + 1)) :
    ∃ start, 1 ≤ start ∧ start < index ∧ a start = 0 ∧
      (∀ mid, start < mid → mid ≤ index → 0 < a mid) ∧
      4 * (index - start) + 3 * (2 * a (index + 1) + (2 * (index + 1) + 1)) ≤
        3 * (6 * start + 5) := by
  induction index using Nat.strong_induction_on with
  | h index previous =>
    rcases unit_stretch index hindex hpos with
      ⟨last, hlast, hlt, hkind, hstart, hsame, hunit⟩ | hone
    · have hgap := gap_before_full index last hlt hstart hunit
      have hfac := Nat.minFac_le_of_dvd hjump (gcd_dvd_candidate (a index) index)
      have hdiv := Nat.gcd_dvd_right (a index) (2 * index + 1)
      have hthree : 3 ≤ Nat.gcd (a index) (2 * index + 1) := by
        by_contra hsmall
        have heq : Nat.gcd (a index) (2 * index + 1) = 2 := by omega
        rw [heq] at hdiv
        omega
      have hstep := step index hindex hpos
      have hle := Nat.gcd_le_left (2 * index + 1) hpos
      have hlocal : 4 * (index - last) + 3 * (2 * a (index + 1) + (2 * (index + 1) + 1)) ≤
          3 * (2 * a (last + 1) + (2 * (last + 1) + 1)) := by omega
      have htail (mid : ℕ) (hafter : last < mid) (hbefore : mid ≤ index) : 0 < a mid := by
        by_cases heq : mid = index
        · simpa only [heq] using hpos
        · have := (hunit mid hafter (by omega)).1
          omega
      rcases hkind with hzero | ⟨hpositive, hnonunit⟩
      · refine ⟨last, hlast, hlt, hzero, htail, ?_⟩
        rw [restart last hlast hzero] at hlocal
        omega
      · obtain ⟨start, hfirst, hbefore, hzero, hbetween, hbudget⟩ :=
          previous last hlt hlast hpositive hnonunit
        refine ⟨start, hfirst, by omega, hzero, ?_, by omega⟩
        intro mid hafter hend
        by_cases hm : mid ≤ last
        · exact hbetween mid hafter hm
        · exact htail mid (by omega) hend
    · subst index
      exact False.elim ((by decide : ¬ 1 < Nat.gcd (a 1) (2 * 1 + 1)) hjump)

theorem failure_requires_short_cycle (index : ℕ) (hindex : 1 ≤ index) (hpos : 0 < a index)
    (hjump : 1 < Nat.gcd (a index) (2 * index + 1))
    (hfive : 5 ∣ 2 * a (index + 1) + (2 * (index + 1) + 1))
    (hfail : let cand := 2 * a (index + 1) + (2 * (index + 1) + 1)
             cand ≥ 5 * (a (index + 1) + 1 - cand.minFac)) :
    ∃ start stop, 1 ≤ start ∧ start < index ∧ index < stop ∧ a start = 0 ∧ a stop = 0 ∧
      (∀ mid, start < mid → mid < stop → 0 < a mid) ∧ 21 * stop ≤ 55 * start + 82 := by
  classical
  obtain ⟨start, hfirst, hlt, hzero, hbetween, hbudget⟩ := jump_budget index hindex hpos hjump
  obtain ⟨bound, hbound, hupper, hend⟩ :=
    block_terminates (a (index + 1)) (index + 1) (by omega) le_rfl
  have hex : ∃ stop : ℕ, index + 1 ≤ stop ∧ a stop = 0 := ⟨bound, hbound, hend⟩
  have hstop := Nat.find_spec hex
  have hminimal := Nat.find_min' hex (show index + 1 ≤ bound ∧ a bound = 0 from ⟨hbound, hend⟩)
  have hfac := Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) hfive
  dsimp only at hfail
  refine ⟨start, Nat.find hex, hfirst, hlt, by omega, hzero, hstop.2, ?_, by omega⟩
  intro mid hafter hbefore
  by_cases hm : mid ≤ index
  · exact hbetween mid hafter hm
  · by_contra hn
    exact Nat.find_min hex hbefore ⟨by omega, by omega⟩

theorem cycle_loss (start stop : ℕ) (hstart : 1 ≤ start) (hzero : a start = 0)
    (hlt : start < stop) (hbetween : ∀ mid, start < mid → mid < stop → 0 < a mid) :
    a stop + stop + (∑ mid ∈ Finset.Ioo start stop, (Nat.gcd (a mid) (2 * mid + 1) - 1)) =
      3 * start + 2 := by
  induction stop with
  | zero => omega
  | succ stop previous =>
    by_cases heq : start = stop
    · subst stop
      have hempty : Finset.Ioo start (start + 1) = ∅ := by
        ext mid
        simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        omega
      rw [hempty, Finset.sum_empty, restart start hstart hzero]
      omega
    · have hlt' : start < stop := by omega
      have hprevious := previous hlt' (fun mid hafter hbefore => hbetween mid hafter (by omega))
      have hpos := hbetween stop hlt' (by omega)
      have hstep := step stop (by omega) hpos
      have hgp := Nat.gcd_pos_of_pos_left (2 * stop + 1) hpos
      have hle := Nat.gcd_le_left (2 * stop + 1) hpos
      have hsplit : Finset.Ioo start (stop + 1) = insert stop (Finset.Ioo start stop) := by
        ext mid
        simp only [Finset.mem_insert, Finset.mem_Ioo]
        omega
      have hnot : stop ∉ Finset.Ioo start stop := by simp
      rw [hsplit, Finset.sum_insert hnot]
      omega

theorem early (index : ℕ) (hlt : index < 72) :
    ¬ (1 < Nat.gcd (a index) (2 * index + 1) ∧
      5 ∣ 2 * a (index + 1) + (2 * (index + 1) + 1)) := by
  have hfinite : ∀ mid : Fin 72,
      ¬ (1 < Nat.gcd (a mid) (2 * (mid : ℕ) + 1) ∧
        5 ∣ 2 * a ((mid : ℕ) + 1) + (2 * ((mid : ℕ) + 1) + 1)) := by decide
  exact hfinite ⟨index, hlt⟩

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1_H2_R1.H1 := by
  intro hcount hsize index hindex hpos hjump _
  dsimp only
  intro _ hfive
  by_contra hfalse
  obtain ⟨start, stop, hfirst, hlt, hgt, hzero, hend, hbetween, hshort⟩ :=
    failure_requires_short_cycle index hindex hpos hjump hfive (Nat.le_of_not_gt hfalse)
  by_cases hlarge : 27 ≤ start
  · have hcard := hcount start stop hlarge (by omega) hzero hend hbetween
    have hsum := hsize start stop hlarge (by omega) hzero hend hbetween
    have hloss := cycle_loss start stop hfirst hzero (by omega) hbetween
    rw [hend, Nat.zero_add] at hloss
    dsimp only at hcard hsum
    omega
  · exact early index (by omega) ⟨hjump, hfive⟩

end OMA.R_oeis_a261302_R1_H2_R1_H1_R1
