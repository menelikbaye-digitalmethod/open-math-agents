import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R1

namespace OMA.P_Erdos142_erdos_142_variants_lower_R99_H2_R1_H2


open Erdos142 Finset
open scoped BigOperators Classical

private lemma exists_extremal_apfree (k N : ℕ) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧ B.card = r k N := by
  let E : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : E.Nonempty := by
    refine ⟨0, ∅, empty_subset _, ?_, card_empty⟩
    intro t ht ⟨a, d, hcard, _⟩
    have ht0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    rw [ht0, ENat.card_coe_set_eq, Set.encard_empty] at hcard
    have hk0 : k = 0 := by exact_mod_cast hcard.symm
    simp [hk0]
  have hfin : E.Finite := by
    refine (Set.finite_le_nat N).subset ?_
    rintro _ ⟨S, hS, _, rfl⟩
    calc S.card ≤ (Finset.Icc 1 N).card := card_le_card hS
      _ = N := by simp
  rcases Nat.sSup_mem hne hfin.bddAbove with ⟨B, hB, hfree, hcard⟩
  exact ⟨B, hB, hfree, hcard⟩

private lemma apfree_of_shift_eq {A B : Finset ℕ} {k u v : ℕ}
    (hB : (B : Set ℕ).IsAPOfLengthFree k) (hshift : ∀ x ∈ A, ∃ b ∈ B, x + u = b + v) :
    (A : Set ℕ).IsAPOfLengthFree k := by
  intro t ht ⟨a, d, hcard, heq⟩
  let f : ℕ → ℕ := fun x => x + u - v
  have hf_add : ∀ x ∈ t, f x + v = x + u := by
    intro x hx
    obtain ⟨b, _, hb⟩ := hshift x (ht hx)
    simp only [f]; omega
  have hf_mem : ∀ x ∈ t, f x ∈ B := by
    intro x hx
    obtain ⟨b, hbB, hb⟩ := hshift x (ht hx)
    have : f x = b := by simp only [f]; omega
    rwa [this]
  have hf_inj : Set.InjOn f t := by
    intro x1 hx1 x2 hx2 heq'
    have h1 := hf_add x1 hx1
    have h2 := hf_add x2 hx2
    omega
  let t' : Set ℕ := f '' t
  have ht'sub : t' ⊆ (B : Set ℕ) := by
    rintro _ ⟨x, hx, rfl⟩; exact hf_mem x hx
  have hcard' : ENat.card t' = k := by
    rw [← hcard]
    exact ENat.card_congr (Equiv.Set.imageOfInjOn f t hf_inj).symm
  by_cases hk0 : k = 0
  · simp [hk0]
  have ha_mem : a ∈ t := by
    rw [heq]; refine ⟨0, ?_, by simp⟩
    have : 0 < k := Nat.pos_of_ne_zero hk0
    exact_mod_cast this
  have heq' : t' = {f a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext z
    simp only [t', Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := hx
      rw [heq] at hx'
      rcases hx' with ⟨n, hn, rfl⟩
      refine ⟨n, hn, ?_⟩
      have h1 := hf_add (a + n • d) hx
      have h2 := hf_add a ha_mem
      simp only [smul_eq_mul] at h1 ⊢
      omega
    · rintro ⟨n, hn, rfl⟩
      have hmem : a + n • d ∈ t := by rw [heq]; exact ⟨n, hn, rfl⟩
      refine ⟨a + n • d, hmem, ?_⟩
      have h1 := hf_add (a + n • d) hmem
      have h2 := hf_add a ha_mem
      simp only [smul_eq_mul] at h1 ⊢
      omega
  exact hB t' ht'sub ⟨f a, d, hcard', heq'⟩

theorem test_69235 :
    ∀ k N : ℕ, 0 < N → ∀ w : ℕ → ℝ,
      ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
        (r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤
          (2 * (N : ℝ)) * (∑ n ∈ A, w n) := by
  intro k N hN w
  obtain ⟨B, hBsub, hBfree, hBcard⟩ := exists_extremal_apfree k N
  let At (t : ℕ) : Finset ℕ := (Finset.range N).filter (fun n => ∃ b ∈ B, n + N = b + t)
  have hsum_eq : ∑ t ∈ Finset.range (2 * N), ∑ n ∈ At t, w n =
      (B.card : ℝ) * ∑ n ∈ Finset.range N, w n := by
    have h1 : ∀ t, ∑ n ∈ At t, w n = ∑ n ∈ Finset.range N, if ∃ b ∈ B, n + N = b + t then w n else 0 := by
      intro t; simp only [At, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_lt : n < N := mem_range.mp hn
    have hcnt : ((Finset.range (2 * N)).filter (fun t => ∃ b ∈ B, n + N = b + t)).card = B.card := by
      symm
      refine Finset.card_bij (fun b _ => n + N - b) ?_ ?_ ?_
      · intro b hb
        have hbI := mem_Icc.mp (hBsub hb)
        rw [mem_filter, mem_range]
        exact ⟨by omega, b, hb, by omega⟩
      · intro b1 hb1 b2 hb2 heq
        have h1 := mem_Icc.mp (hBsub hb1)
        have h2 := mem_Icc.mp (hBsub hb2)
        omega
      · intro t ht
        rw [mem_filter, mem_range] at ht
        rcases ht.2 with ⟨b, hb, heq⟩
        exact ⟨b, hb, by omega⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
  have hne : (Finset.range (2 * N)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨t0, _, ht0max⟩ := Finset.exists_max_image (Finset.range (2 * N))
    (fun t => ∑ n ∈ At t, w n) hne
  have hle : (r k N : ℝ) * ∑ n ∈ Finset.range N, w n ≤
      (2 * (N : ℝ)) * ∑ n ∈ At t0, w n := by
    rw [← hBcard, ← hsum_eq]
    calc ∑ t ∈ Finset.range (2 * N), ∑ n ∈ At t, w n
        ≤ ∑ _t ∈ Finset.range (2 * N), ∑ n ∈ At t0, w n := Finset.sum_le_sum ht0max
      _ = ((Finset.range (2 * N)).card : ℝ) * ∑ n ∈ At t0, w n := by simp
      _ = (2 * (N : ℝ)) * ∑ n ∈ At t0, w n := by
            rw [card_range, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨At t0, filter_subset _ _, ?_, hle⟩
  exact apfree_of_shift_eq hBfree (fun x hx => (mem_filter.mp hx).2)


end OMA.P_Erdos142_erdos_142_variants_lower_R99_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1.H2 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R99_H2_R1_H2.test_69235
