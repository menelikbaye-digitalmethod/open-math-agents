import OMAReductions.R_oeis_a373634_R1
import Mathlib

/-! Proof of oeis-a373634.R1.H1.
Shows `9314` is not the sum of a practical number and a 17-gonal number `k * (15 * k - 13) / 2`:
any representation has `k < 36`, and for every `k < 36` the remainder `p = 9314 - polygonal k`
has an explicit `m ≤ min 121 p` exceeding the sum of all divisors of `p` in `[1, m]`. -/

open OMA.S_oeis_a373634

private lemma not_isPractical_of_gap {p m : ℕ} (hm : m ≤ p)
    (hlt : ∑ x ∈ (Finset.Icc 1 m).filter (· ∣ p), x < m) : ¬ IsPractical p := by
  rintro ⟨_, hprac⟩
  obtain ⟨s, hs, hsum⟩ := hprac m hm
  have hsub : s ⊆ (Finset.Icc 1 m).filter (· ∣ p) := by
    intro d hd
    have hdp := Nat.mem_divisors.mp (hs hd)
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hdp)
    have hd_le : d ≤ m := by
      have := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hd
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hdp.1⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun i => i) hsub
  omega

private def witness (k : ℕ) : ℕ :=
  match k with
  | 0 => 4
  | 1 => 2
  | 2 => 2
  | 3 => 4
  | 4 => 43
  | 5 => 2
  | 6 => 2
  | 7 => 64
  | 8 => 13
  | 9 => 2
  | 10 => 2
  | 11 => 121
  | 12 => 16
  | 13 => 2
  | 14 => 2
  | 15 => 8
  | 16 => 4
  | 17 => 2
  | 18 => 2
  | 19 => 4
  | 20 => 92
  | 21 => 2
  | 22 => 2
  | 23 => 61
  | 24 => 4
  | 25 => 2
  | 26 => 2
  | 27 => 4
  | 28 => 64
  | 29 => 2
  | 30 => 2
  | 31 => 8
  | 32 => 13
  | 33 => 2
  | 34 => 2
  | 35 => 13
  | _ => 0

private lemma check_all :
    ∀ k ∈ Finset.range 36,
      let p := 9314 - polygonal k
      let m := witness k
      m ≤ p ∧ ∑ x ∈ (Finset.Icc 1 m).filter (· ∣ p), x < m := by
  decide

theorem OMA.solution : OMA.R_oeis_a373634_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, hprac, hsum⟩
  have hk_lt : k < 36 := by
    by_contra hge
    push Not at hge
    have hpoly : 9314 < polygonal k := by
      unfold polygonal
      have hmul : 2 * 9315 ≤ k * (15 * k - 13) := by
        have h1 : 36 ≤ k := hge
        have h2 : 527 ≤ 15 * k - 13 := by omega
        nlinarith
      omega
    omega
  have hp_eq : p = 9314 - polygonal k := by omega
  have hchk := check_all k (Finset.mem_range.mpr hk_lt)
  dsimp only at hchk
  rw [← hp_eq] at hchk
  exact not_isPractical_of_gap hchk.1 hchk.2 hprac
