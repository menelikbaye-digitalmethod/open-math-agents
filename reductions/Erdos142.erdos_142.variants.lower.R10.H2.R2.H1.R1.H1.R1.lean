import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1_H1_R1

open Real

/-- Averaging over coordinate sums gives a dense projected slice. -/
def H1 : Prop :=
  ∀ m N : ℕ, ∀ A : Finset (Fin (m+1) → ℕ), 2 ≤ N →
    (∀ x ∈ A, ∀ j, x j < N) → 0 < A.card →
    ∃ s : ℕ, ∃ B : Finset (Fin m → ℕ), 0 < B.card ∧
      (∀ y ∈ B, ∀ j, y j < N) ∧
      (∀ y ∈ B, ∃ a : ℕ, Fin.cons a y ∈ A ∧ a + ∑ j, y j = s) ∧
      log ((N : ℝ)^m / B.card) ≤ log ((N : ℝ)^(m+1) / A.card) + log (m+1 : ℝ)

/-- Positive ordinary corners in even dimension at logarithmic density. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m % 2 = 0 → ∃ C : ℝ, ∀ N : ℕ, ∀ B : Finset (Fin m → ℕ),
    2 ≤ N → (∀ y ∈ B, ∀ j, y j < N) → 0 < B.card →
    log ((N : ℝ)^m / B.card) + C ≤ 8 * log (log (N : ℝ)) →
    ∃ y ∈ B, ∃ d : ℕ, 0 < d ∧
      ∀ i : Fin m, (fun j ↦ y j + if i = j then d else 0) ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1.H1 := by
  intro slice corners k hk hp
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨C, hc⟩ := corners m (by omega) (by omega)
    refine ⟨log (m+1 : ℝ) + C, ?_⟩
    intro N A hN hbox hpos hlog
    obtain ⟨s, B, hb, hB, liftB, hl⟩ := slice m N A hN hbox hpos
    obtain ⟨y, hy, d, hd, hv⟩ := hc N B hN hB hb (by linarith)
    obtain ⟨a, ha, hsum⟩ := liftB y hy
    have lifts (i : Fin m) := liftB _ (hv i)
    have heads (i : Fin m) : ∃ b, Fin.cons b (fun j ↦ y j + if i = j then d else 0) ∈ A ∧ b + d = a := by
      obtain ⟨b, h, e⟩ := lifts i
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
      exact ⟨b, h, by omega⟩
    obtain ⟨b, _, he⟩ := heads ⟨0, by omega⟩
    refine ⟨Fin.cons b y, d, hd, ?_⟩
    intro i
    refine Fin.cases ?_ (fun t ↦ ?_) i
    · convert ha using 1
      funext j
      refine Fin.cases ?_ (fun u ↦ ?_) j <;> simp [he, Ne.symm (Fin.succ_ne_zero _)]
    · obtain ⟨b', h', he'⟩ := heads t
      have eqb : b' = b := by omega
      subst b'
      convert h' using 1
      funext j
      refine Fin.cases ?_ (fun u ↦ ?_) j <;> simp

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1_H1_R1
