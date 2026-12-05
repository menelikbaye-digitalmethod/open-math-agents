import OMAStatements.S_mo_355222
import Mathlib

namespace OMA.S_mo_355222

open Filter Topology

private lemma tendsto_of_monotoneOn_bddAbove {g : ℕ → ℝ} {A : Set ℕ} {N : ℕ}
    (hA : A.Infinite) (hmono : MonotoneOn g (A ∩ Set.Ici N))
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, |g n| ≤ C) :
    ∃ l : ℝ, Tendsto g (atTop ⊓ 𝓟 A) (𝓝 l) := by
  have hS_nonempty : (g '' (A ∩ Set.Ici N)).Nonempty := by
    obtain ⟨m, hmA, hNm⟩ := hA.exists_gt N
    exact ⟨g m, m, ⟨hmA, le_of_lt hNm⟩, rfl⟩
  have hS_bdd : BddAbove (g '' (A ∩ Set.Ici N)) := by
    rcases hbdd with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact (abs_le.1 (hC n)).2
  let l : ℝ := sSup (g '' (A ∩ Set.Ici N))
  refine ⟨l, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨y, ⟨m, hm, rfl⟩, hml⟩ := exists_lt_of_lt_csSup hS_nonempty (sub_lt_self l hε)
  rw [Filter.eventually_inf_principal]
  filter_upwards [Filter.eventually_ge_atTop m] with n hmn hnA
  have hn : n ∈ A ∩ Set.Ici N := ⟨hnA, le_trans hm.2 hmn⟩
  have h1 : g m ≤ g n := hmono hm hn hmn
  have h2 : g n ≤ l := le_csSup hS_bdd ⟨n, hn, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma part1 (κ : Type) (hM : M κ) : BW κ := by
  intro f hbdd
  obtain ⟨A, hA_inf, hA_mono⟩ := hM f
  refine ⟨A, hA_inf, fun α => ?_⟩
  obtain ⟨N, hmono | hanti⟩ := hA_mono α
  · exact tendsto_of_monotoneOn_bddAbove hA_inf hmono (hbdd α)
  · have hmono_neg : MonotoneOn (fun n => -f n α) (A ∩ Set.Ici N) := fun a ha b hb hab =>
      neg_le_neg (hanti ha hb hab)
    have hbdd_neg : ∃ C : ℝ, ∀ n : ℕ, |-f n α| ≤ C := by
      rcases hbdd α with ⟨C, hC⟩
      exact ⟨C, fun n => by simpa [abs_neg] using hC n⟩
    obtain ⟨l, hl⟩ := tendsto_of_monotoneOn_bddAbove hA_inf hmono_neg hbdd_neg
    refine ⟨-l, ?_⟩
    simpa [neg_neg] using hl.neg

private lemma exists_monotone_or_antitone_subseq (g : ℕ → ℝ) :
    ∃ A : Set ℕ, A.Infinite ∧
      (MonotoneOn g A ∨ AntitoneOn g A) := by
  let P : Set ℕ := {n : ℕ | ∀ m : ℕ, n ≤ m → g m ≤ g n}
  by_cases hP : P.Infinite
  · refine ⟨P, hP, Or.inr ?_⟩
    intro a ha b _ hab
    exact ha b hab
  · rw [Set.not_infinite] at hP
    have hbd : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∉ P := by
      by_cases hne : P.Nonempty
      · let s := hP.toFinset
        have hs : s.Nonempty := by
          rcases hne with ⟨x, hx⟩
          exact ⟨x, hP.mem_toFinset.2 hx⟩
        refine ⟨s.max' hs + 1, fun n hn hnP => ?_⟩
        have hle : n ≤ s.max' hs := Finset.le_max' s n (hP.mem_toFinset.2 hnP)
        omega
      · refine ⟨0, fun n _ hnP => hne ⟨n, hnP⟩⟩
    obtain ⟨N, hN⟩ := hbd
    have hstep : ∀ n : ℕ, N ≤ n → ∃ m : ℕ, n < m ∧ g n < g m := by
      intro n hn
      have hnP : n ∉ P := hN n hn
      simp only [P, Set.mem_ofPred_eq, not_forall, not_le] at hnP
      obtain ⟨m, hnm, hlt⟩ := hnP
      have hne : n ≠ m := by
        rintro rfl
        exact lt_irrefl _ hlt
      exact ⟨m, lt_of_le_of_ne hnm hne, hlt⟩
    let next : ℕ → ℕ := fun n =>
      if h : N ≤ n then Classical.choose (hstep n h) else N
    have hnext_gt : ∀ n, N ≤ n → n < next n := fun n h => by
      simp only [next, dif_pos h]
      exact (Classical.choose_spec (hstep n h)).1
    have hnext_val : ∀ n, N ≤ n → g n < g (next n) := fun n h => by
      simp only [next, dif_pos h]
      exact (Classical.choose_spec (hstep n h)).2
    let seq : ℕ → ℕ := Nat.rec N (fun _ prev => next prev)
    have hseq_ge : ∀ k : ℕ, N ≤ seq k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact le_of_lt (lt_of_le_of_lt ih (hnext_gt (seq k) ih))
    have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ fun k =>
      hnext_gt (seq k) (hseq_ge k)
    have hval_strict : StrictMono (g ∘ seq) := strictMono_nat_of_lt_succ fun k =>
      hnext_val (seq k) (hseq_ge k)
    refine ⟨Set.range seq, Set.infinite_range_of_injective hseq_strict.injective, Or.inl ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hle : i ≤ j := hseq_strict.le_iff_le.1 hij
    exact hval_strict.monotone hle

private lemma M_unit : M Unit := by
  intro f
  obtain ⟨A, hA_inf, hA_mono⟩ := exists_monotone_or_antitone_subseq (fun n => f n ())
  refine ⟨A, hA_inf, fun u => ?_⟩
  cases u
  refine ⟨0, ?_⟩
  rcases hA_mono with hm | ha
  · exact Or.inl (hm.mono Set.inter_subset_left)
  · exact Or.inr (ha.mono Set.inter_subset_left)

private lemma not_BWGloss_unit : ¬ BWGloss Unit := by
  intro hBW
  let f : ℕ → Unit → ℝ := fun n _ => (n : ℝ)
  have hbdd : ∀ n : ℕ, ∃ C : ℝ, ∀ α : Unit, |f n α| ≤ C := fun n =>
    ⟨(n : ℝ), fun _ => by simp [f]⟩
  obtain ⟨A, hA_inf, hconv⟩ := hBW f hbdd
  obtain ⟨l, hl⟩ := hconv ()
  have hev := (Metric.tendsto_nhds.1 hl) 1 zero_lt_one
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨K, hK⟩ := exists_nat_gt (|l| + 1)
  obtain ⟨n, hnA, hngt⟩ := hA_inf.exists_gt (max N K)
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_of_lt hngt)
  have hnK : K < n := lt_of_le_of_lt (le_max_right _ _) hngt
  have hdist : dist (f n ()) l < 1 := hN n hnN hnA
  rw [Real.dist_eq] at hdist
  have hK_lt : |l| + 1 < (n : ℝ) := lt_trans hK (by exact_mod_cast hnK)
  have habs := abs_lt.1 hdist
  have hle : l ≤ |l| := le_abs_self l
  dsimp only [f] at habs
  linarith

end OMA.S_mo_355222

theorem OMA.solution : type_of% @OMA.S_mo_355222.main :=
  ⟨OMA.S_mo_355222.part1, fun h => OMA.S_mo_355222.not_BWGloss_unit (h Unit OMA.S_mo_355222.M_unit)⟩
