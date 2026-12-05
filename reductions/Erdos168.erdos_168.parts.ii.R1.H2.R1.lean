import OMAReductions.R_Erdos168_erdos_168_parts_ii_R1

-- Reduction Erdos168.erdos_168.parts.ii.R1.H2.R1 of step Erdos168.erdos_168.parts.ii.R1.H2
-- Credit: @ACabrejas

/-!
# Denominator-Parity Reduction of the Quadratic-Subsequence `limsup` Irrationality Core

Reduces `Erdos168.erdos_168.parts.ii.R1.H2` (irrationality of
`c := Filter.atTop.limsup (fun k : ℕ => ((Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)))`)
into two coprime rational exclusion steps split by denominator parity (`q % 2 = 0` vs `q % 2 = 1`),
discharging negative rationals unconditionally via `0 ≤ c` and reducing positive rationals to
coprime `p / q` with `0 < q`.
-/

namespace OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R1

open Filter

private lemma F_le (N : ℕ) : Erdos168.F N ≤ N := by
  refine Finset.sup_le fun S hS => ?_
  rw [Erdos168.mem_IntervalNonTernarySets_iff] at hS
  calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS.2
    _ = N := by simp

private lemma seq_nonneg (k : ℕ) :
    (0 : ℝ) ≤ (Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ) := by
  positivity

private lemma seq_le_one (k : ℕ) :
    (Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ) ≤ 1 := by
  by_cases hk : ((k ^ 2 : ℕ) : ℝ) = 0
  · simp [hk]
  · have hpos : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hk)
    rw [div_le_one hpos]
    exact_mod_cast F_le (k ^ 2)

private lemma limsup_nonneg :
    (0 : ℝ) ≤ Filter.atTop.limsup
      (fun k : ℕ => ((Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ))) := by
  refine Filter.le_limsup_of_le ?_ (fun b hb => ?_)
  · exact ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall seq_le_one)⟩
  · obtain ⟨k, hk⟩ := hb.exists
    exact le_trans (seq_nonneg k) hk

private lemma irrational_of_forall_coprime_ne
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p q : ℕ, 0 < q → p.Coprime q → (p : ℝ) / (q : ℝ) ≠ c) :
    Irrational c := by
  intro ⟨r, hr⟩
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := hr.symm ▸ hc
  have hrq : (0 : ℚ) ≤ r := by exact_mod_cast hr_nonneg
  have hnum : (0 : ℤ) ≤ r.num := Rat.num_nonneg.mpr hrq
  have hq : 0 < r.den := r.pos
  have hcop : r.num.toNat.Coprime r.den := by
    have hnat : r.num.toNat = r.num.natAbs := by omega
    rw [hnat]
    exact r.reduced
  refine h r.num.toNat r.den hq hcop ?_
  have hcast : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  rw [hcast, ← Rat.cast_def]
  exact hr

/-- Even-denominator exclusion: no reduced rational `p / q` with `2 ∣ q` equals the quadratic
`limsup`. -/
def H1 : Prop :=
  ∀ p q : ℕ, 0 < q → p.Coprime q → q % 2 = 0 →
    (p : ℝ) / (q : ℝ) ≠
      Filter.atTop.limsup (fun k : ℕ => ((Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)))

/-- Odd-denominator exclusion: no reduced rational `p / q` with `q % 2 = 1` equals the quadratic
`limsup`. -/
def H2 : Prop :=
  ∀ p q : ℕ, 0 < q → p.Coprime q → q % 2 = 1 →
    (p : ℝ) / (q : ℝ) ≠
      Filter.atTop.limsup (fun k : ℕ => ((Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos168_erdos_168_parts_ii_R1.H2 := by
  intro h1 h2
  refine irrational_of_forall_coprime_ne limsup_nonneg fun p q hq hcop => ?_
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · exact h1 p q hq hcop hq0
  · exact h2 p q hq hcop hq1

end OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R1
