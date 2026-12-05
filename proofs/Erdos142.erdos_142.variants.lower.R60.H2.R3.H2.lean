import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R60.H2.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H2.R3
-- Credit: @josusanmartin
-- Average the hypothesis over the 2 N translates of a maximal k-AP-free subset of 1..N: translates restricted to 1..N stay AP-free, and every point of 1..N is covered exactly r k N times.

open Erdos142

lemma oma_up (X : Set ℕ) (k c : ℕ) (hX : X.IsAPOfLengthFree k) :
    ((· + c) '' X).IsAPOfLengthFree k := by
  intro t ht hap
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  obtain ⟨a, d, hcard, heq⟩ := hap
  have hat : a ∈ t := by
    rw [heq]
    exact ⟨0, by exact_mod_cast hk, by simp⟩
  obtain ⟨y, _, hy⟩ := ht hat
  simp only at hy
  apply hX ((· + c) ⁻¹' t)
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := ht hx
    simp only at hzx
    have : z = x := by omega
    rw [← this]
    exact hz
  · refine ⟨a - c, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq] at hcard ⊢
      rw [Set.encard_preimage_of_injective_subset_range (add_left_injective c)]
      · exact hcard
      · intro x hx
        obtain ⟨z, _, hz⟩ := ht hx
        exact ⟨z, hz⟩
    · ext x
      simp only [Set.mem_preimage, heq, Set.mem_setOf_eq]
      constructor
      · rintro ⟨n, hn, h⟩
        refine ⟨n, hn, ?_⟩
        simp only [smul_eq_mul] at h ⊢
        omega
      · rintro ⟨n, hn, h⟩
        refine ⟨n, hn, ?_⟩
        simp only [smul_eq_mul] at h ⊢
        omega

lemma oma_down (B : Set ℕ) (k c : ℕ) (h : ((· + c) '' B).IsAPOfLengthFree k) :
    B.IsAPOfLengthFree k := by
  intro t ht hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply h ((· + c) '' t) (Set.image_mono ht)
  refine ⟨a + c, d, ?_, ?_⟩
  · rw [ENat.card_coe_set_eq] at hcard ⊢
    rw [(add_left_injective c).injOn.encard_image]
    exact hcard
  · ext x
    simp only [Set.mem_image, heq, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by ring⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩

lemma oma_max (k N : ℕ) : ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
    A.card = Set.IsAPOfLengthFree.maxCard k N := by
  have hne : ({x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hap
    obtain ⟨a, d, hc, _⟩ := hap
    have h0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst h0
    simp at hc
    rw [← hc]
    simp
  have hbdd : BddAbove ({x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} : Set ℕ) := by
    refine ⟨N, ?_⟩
    rintro x ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨A, hA1, hA2, hA3⟩ := Nat.sSup_mem hne hbdd
  exact ⟨A, hA1, hA2, hA3⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3.H2 := by
  classical
  intro k N w C hN hC hw
  obtain ⟨A, hA1, hA2, hA3⟩ := oma_max k N
  have hr : r k N = A.card := hA3.symm
  let B : ℕ → Finset ℕ := fun c => (Finset.Icc 1 N).filter (fun m => ∃ a ∈ A, m + N = a + c)
  have hB : ∀ c, ∑ m ∈ B c, w m ≤ C := by
    intro c
    apply hw (B c) (Finset.filter_subset _ _)
    apply oma_down _ k N
    have hsub : (· + N) '' (B c : Set ℕ) ⊆ (· + c) '' (A : Set ℕ) := by
      rintro x ⟨m, hm, rfl⟩
      obtain ⟨_, a, ha, he⟩ := Finset.mem_filter.mp hm
      exact ⟨a, ha, he.symm⟩
    exact fun t ht hap => oma_up _ k c hA2 t (ht.trans hsub) hap
  have hcount : ∀ m ∈ Finset.Icc 1 N,
      ((Finset.range (2 * N)).filter (fun c => ∃ a ∈ A, m + N = a + c)).card = A.card := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    symm
    apply Finset.card_nbij' (fun a => m + N - a) (fun c => m + N - c)
    · intro a ha
      try simp only [Finset.mem_coe] at ha ⊢
      have ha' := Finset.mem_Icc.mp (hA1 ha)
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, a, ha, by omega⟩
    · intro c hc
      try simp only [Finset.mem_coe] at hc ⊢
      obtain ⟨_, a, ha, he⟩ := Finset.mem_filter.mp hc
      have : m + N - c = a := by omega
      rw [this]
      exact ha
    · intro a ha
      try simp only [Finset.mem_coe] at ha
      have ha' := Finset.mem_Icc.mp (hA1 ha)
      simp only
      omega
    · intro c hc
      try simp only [Finset.mem_coe] at hc
      obtain ⟨_, a, ha, he⟩ := Finset.mem_filter.mp hc
      simp only
      omega
  have hswap : ∑ c ∈ Finset.range (2 * N), ∑ m ∈ B c, w m =
      ∑ m ∈ Finset.Icc 1 N, (A.card : ℝ) * w m := by
    simp only [B, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount m hm]
  have hle : ∑ c ∈ Finset.range (2 * N), ∑ m ∈ B c, w m ≤ ∑ c ∈ Finset.range (2 * N), C :=
    Finset.sum_le_sum (fun c _ => hB c)
  rw [hswap, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hle
  rw [hr]
  push_cast at hle
  linarith
