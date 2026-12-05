import OMAStatements.S_oeis_a119347
import Mathlib

open OMA.S_oeis_a119347

theorem OMA.a_image_subset (n : ℕ) :
    ((n.divisors.powerset.filter (fun s => s.Nonempty)).image (fun s => ∑ d ∈ s, d))
      ⊆ Finset.Icc 1 (sigma n) := by
  intro j hj
  rw [Finset.mem_image] at hj
  obtain ⟨s, hs, rfl⟩ := hj
  rw [Finset.mem_filter, Finset.mem_powerset] at hs
  obtain ⟨hsub, d, hd⟩ := hs
  rw [Finset.mem_Icc]
  constructor
  · have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors (hsub hd)
    have hle : d ≤ ∑ x ∈ s, x :=
      Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
    omega
  · exact Finset.sum_le_sum_of_subset hsub

theorem OMA.a_le_sigma (n : ℕ) : a n ≤ sigma n := by
  have h := Finset.card_le_card (OMA.a_image_subset n)
  rw [Nat.card_Icc] at h
  exact (show a n ≤ sigma n + 1 - 1 from h).trans (by omega)

theorem OMA.a_eq_sigma {n : ℕ} (hp : Practical n) : a n = sigma n := by
  have hsub := OMA.a_image_subset n
  have heq : ((n.divisors.powerset.filter (fun s => s.Nonempty)).image (fun s => ∑ d ∈ s, d))
      = Finset.Icc 1 (sigma n) := by
    apply Finset.Subset.antisymm hsub
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨s, hs, hsum⟩ := hp.2 j hj.2
    rw [Finset.mem_image]
    refine ⟨s, ?_, hsum⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hs, ?_⟩
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.sum_empty] at hsum
    omega
  have hc : a n = (Finset.Icc 1 (sigma n)).card := congrArg Finset.card heq
  rw [Nat.card_Icc] at hc
  omega

theorem OMA.exists_ha (n : ℕ) (hn : 2 ≤ n) :
    ∃ h, 1 ≤ h ∧ h < n ∧ HighlyAbundant h ∧ ∀ m, 1 ≤ m → m < n → sigma m ≤ sigma h := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, le_refl _, by norm_num, ⟨le_refl _, ?_⟩, ?_⟩
    · intro m hm1 hm2; omega
    · intro m hm1 hm2
      have : m = 1 := by omega
      subst this; exact le_refl _
  | succ n hn ih =>
    obtain ⟨h, h1, h2, hHA, hmax⟩ := ih
    by_cases hc : sigma n ≤ sigma h
    · refine ⟨h, h1, by omega, hHA, ?_⟩
      intro m hm1 hm2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | heq
      · exact hmax m hm1 hlt
      · rw [heq]; exact hc
    · push_neg at hc
      refine ⟨n, by omega, by omega, ⟨by omega, ?_⟩, ?_⟩
      · intro m hm1 hm2
        exact lt_of_le_of_lt (hmax m hm1 hm2) hc
      · intro m hm1 hm2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | heq
        · exact le_of_lt (lt_of_le_of_lt (hmax m hm1 hlt) hc)
        · rw [heq]

theorem OMA.small_vals :
    ∀ n ∈ Finset.range 13,
      ((1 ≤ n ∧ ∀ m ∈ Finset.Icc 1 (n - 1), a m < a n) ↔
        ((1 ≤ n ∧ ∀ m ∈ Finset.Icc 1 (n - 1), sigma m < sigma n) ∧ n ≠ 3 ∧ n ≠ 10)) := by
  decide +kernel

theorem OMA.sigma_small : ∀ h ∈ Finset.Icc 1 10, sigma h < sigma 12 := by
  decide +kernel

theorem OMA.small_case (n : ℕ) (hn : n ≤ 12) :
    IsRecord n ↔ (HighlyAbundant n ∧ n ≠ 3 ∧ n ≠ 10) := by
  have key := OMA.small_vals n (Finset.mem_range.mpr (by omega))
  have e1 : IsRecord n ↔ (1 ≤ n ∧ ∀ m ∈ Finset.Icc 1 (n - 1), a m < a n) := by
    unfold IsRecord
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun m hm => ?_⟩
      rw [Finset.mem_Icc] at hm
      exact h2 m hm.1 (by omega)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun m hm1 hm2 => h2 m ?_⟩
      rw [Finset.mem_Icc]
      omega
  have e2 : HighlyAbundant n ↔ (1 ≤ n ∧ ∀ m ∈ Finset.Icc 1 (n - 1), sigma m < sigma n) := by
    unfold HighlyAbundant
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun m hm => ?_⟩
      rw [Finset.mem_Icc] at hm
      exact h2 m hm.1 (by omega)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun m hm1 hm2 => h2 m ?_⟩
      rw [Finset.mem_Icc]
      omega
  rw [e1, e2]
  exact key

theorem OMA.solution : type_of% @OMA.S_oeis_a119347.main := by
  intro hyp n
  by_cases hn : n ≤ 12
  · exact OMA.small_case n hn
  · push_neg at hn
    constructor
    · intro hrec
      obtain ⟨h, h1, h2, hHA, hmax⟩ := OMA.exists_ha n (by omega)
      have h12 : sigma 12 ≤ sigma h := hmax 12 (by norm_num) (by omega)
      have hgt : 10 < h := by
        by_contra hle
        push_neg at hle
        have := OMA.sigma_small h (Finset.mem_Icc.mpr ⟨h1, hle⟩)
        omega
      have hprac := hyp h hHA hgt
      have haeq := OMA.a_eq_sigma hprac
      have hlt := hrec.2 h h1 h2
      have hle := OMA.a_le_sigma n
      refine ⟨⟨hrec.1, fun m hm1 hm2 => ?_⟩, by omega, by omega⟩
      have := hmax m hm1 hm2
      omega
    · rintro ⟨hHA, -, -⟩
      have hprac := hyp n hHA (by omega)
      have haeq := OMA.a_eq_sigma hprac
      refine ⟨hHA.1, fun m hm1 hm2 => ?_⟩
      have h3 := hHA.2 m hm1 hm2
      have h4 := OMA.a_le_sigma m
      omega
