import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R2
import Mathlib

open Finset

private lemma exists_extremal_ap_free (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Erdos142.r k N := by
  let C : Set ℕ :=
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : C.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht htap
    have ht0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst ht0
    have hc : ENat.card (∅ : Set ℕ) = (k : ℕ∞) := htap.card
    simp at hc
    have hk0 : k = 0 := by exact_mod_cast hc.symm
    simp [hk0]
  have hbdd : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro m ⟨S, hS, _, rfl⟩
    exact (Finset.card_le_card hS).trans (by simp)
  have hmem : sSup C ∈ C := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨S, hSsub, hSfree, hScard⟩
  exact ⟨S, hSsub, hSfree, hScard⟩

private lemma ap_of_nat_step {S : Finset ℕ} {k a s : ℕ} (hs : 0 < s)
    (hmem : ∀ i < k, a + i * s ∈ S) :
    ∃ u ⊆ (S : Set ℕ), u.IsAPOfLength (k : ℕ∞) := by
  let u : Set ℕ := {a + n • s | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))}
  refine ⟨u, ?_, a, s, ?_, rfl⟩
  · rintro x ⟨n, hn, rfl⟩
    have hnk : n < k := by exact_mod_cast hn
    simpa [smul_eq_mul] using hmem n hnk
  · have hu : u = ↑((Finset.range k).image (fun n => a + n * s)) := by
      ext x
      simp only [u, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio, smul_eq_mul]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, by exact_mod_cast hn, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, by exact_mod_cast hn, rfl⟩
    rw [hu, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
    have hinj : Function.Injective (fun n : ℕ => a + n * s) := by
      intro x y hxy
      have h1 : x * s = y * s := Nat.add_left_cancel hxy
      exact Nat.eq_of_mul_eq_mul_right hs h1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R2.H2 := by
  classical
  intro k j hk
  set N : ℕ := 2 ^ j
  set M : ℕ := 2 * N
  have hNpos : 0 < N := pow_pos (by decide) j
  have hMpos : 0 < M := by omega
  have : NeZero M := ⟨hMpos.ne'⟩
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_extremal_ap_free k N
  let A : Finset (ZMod M) := S.image (Nat.cast : ℕ → ZMod M)
  refine ⟨A, ?_, ?_⟩
  · intro t ht htap
    obtain ⟨a, d, ht_card, ht_eq⟩ := htap
    have hd0 : d ≠ 0 := by
      intro hd
      have hsub_sing : t ⊆ ({a} : Set (ZMod M)) := by
        rw [ht_eq]
        rintro x ⟨n, _, rfl⟩
        simp [hd]
      have hle1 : t.encard ≤ ({a} : Set (ZMod M)).encard := Set.encard_le_encard hsub_sing
      rw [← ENat.card_coe_set_eq, ht_card, Set.encard_singleton] at hle1
      have hk1 : k ≤ 1 := by exact_mod_cast hle1
      omega
    have hterm_mem : ∀ i < k, ∃ x ∈ S, (x : ZMod M) = a + i • d := by
      intro i hi
      have hmem_t : a + i • d ∈ t := by
        rw [ht_eq]
        exact ⟨i, by exact_mod_cast hi, rfl⟩
      have hmem_A : a + i • d ∈ (A : Set (ZMod M)) := ht hmem_t
      simp only [A, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hmem_A
      exact hmem_A
    let f : ℕ → ℕ := fun i =>
      if h : i < k then Classical.choose (hterm_mem i h) else 0
    have hf_mem : ∀ i < k, f i ∈ S := fun i hi => by
      simp only [f, dif_pos hi]
      exact (Classical.choose_spec (hterm_mem i hi)).1
    have hf_cast : ∀ i < k, (f i : ZMod M) = a + i • d := fun i hi => by
      simp only [f, dif_pos hi]
      exact (Classical.choose_spec (hterm_mem i hi)).2
    have hf_bounds : ∀ i < k, 1 ≤ f i ∧ f i ≤ N := fun i hi =>
      Finset.mem_Icc.mp (hSsub (hf_mem i hi))
    let Δ : ℕ → ℤ := fun i => (f (i + 1) : ℤ) - (f i : ℤ)
    have hΔ_cast : ∀ i, i + 1 < k → ((Δ i : ℤ) : ZMod M) = d := by
      intro i hi
      simp only [Δ, Int.cast_sub, Int.cast_natCast]
      rw [hf_cast (i + 1) hi, hf_cast i (by omega), succ_nsmul]
      abel
    have hΔ_eq : ∀ i, i + 1 < k → Δ i = Δ 0 := by
      intro i hi
      have h0 : ((Δ i - Δ 0 : ℤ) : ZMod M) = 0 := by
        rw [Int.cast_sub, hΔ_cast i hi, hΔ_cast 0 (by omega), sub_self]
      have hdvd : (M : ℤ) ∣ (Δ i - Δ 0) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      obtain ⟨q, hq⟩ := hdvd
      have hb_i := hf_bounds i (by omega)
      have hb_i1 := hf_bounds (i + 1) hi
      have hb_0 := hf_bounds 0 (by omega)
      have hb_1 := hf_bounds 1 (by omega)
      have hΔi_lo : -(N : ℤ) < Δ i := by simp only [Δ]; omega
      have hΔi_hi : Δ i < (N : ℤ) := by simp only [Δ]; omega
      have hΔ0_lo : -(N : ℤ) < Δ 0 := by simp only [Δ, zero_add]; omega
      have hΔ0_hi : Δ 0 < (N : ℤ) := by simp only [Δ, zero_add]; omega
      have hMN : (M : ℤ) = 2 * (N : ℤ) := by simp [M]
      have hq0 : q = 0 := by
        rcases lt_trichotomy q 0 with hneg | rfl | hpos
        · have : q ≤ -1 := by omega
          nlinarith
        · rfl
        · have : 1 ≤ q := by omega
          nlinarith
      rw [hq0, mul_zero] at hq
      omega
    have hδ_ne : Δ 0 ≠ 0 := by
      intro h0
      have := hΔ_cast 0 (by omega)
      rw [h0, Int.cast_zero] at this
      exact hd0 this.symm
    have hf_lin : ∀ i < k, (f i : ℤ) = (f 0 : ℤ) + (i : ℤ) * Δ 0 := by
      intro i
      induction i with
      | zero =>
        intro _; simp
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hstep := hΔ_eq i hi
        simp only [Δ] at hstep
        push_cast
        linarith
    rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
    · set s : ℕ := (-Δ 0).toNat
      have hs_pos : 0 < s := by omega
      have hs_cast : (s : ℤ) = -Δ 0 := Int.toNat_of_nonneg (by omega)
      have hmem_rev : ∀ i < k, f (k - 1) + i * s ∈ S := by
        intro i hi
        have hidx : k - 1 - i < k := by omega
        have h1 := hf_lin (k - 1) (by omega)
        have h2 := hf_lin (k - 1 - i) hidx
        have heq_int : (f (k - 1 - i) : ℤ) = (f (k - 1) : ℤ) + (i : ℤ) * (s : ℤ) := by
          rw [h1, h2, hs_cast]
          have hsub_cast : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
          rw [hsub_cast]
          ring
        have heq_nat : f (k - 1 - i) = f (k - 1) + i * s := by
          exact_mod_cast heq_int
        rw [← heq_nat]
        exact hf_mem (k - 1 - i) hidx
      obtain ⟨u, hu_sub, hu_ap⟩ := ap_of_nat_step hs_pos hmem_rev
      exact hSfree u hu_sub hu_ap
    · set s : ℕ := (Δ 0).toNat
      have hs_pos : 0 < s := by omega
      have hs_cast : (s : ℤ) = Δ 0 := Int.toNat_of_nonneg (by omega)
      have hmem_fwd : ∀ i < k, f 0 + i * s ∈ S := by
        intro i hi
        have h1 := hf_lin i hi
        have heq_int : (f i : ℤ) = (f 0 : ℤ) + (i : ℤ) * (s : ℤ) := by
          rw [h1, hs_cast]
        have heq_nat : f i = f 0 + i * s := by
          exact_mod_cast heq_int
        rw [← heq_nat]
        exact hf_mem i hi
      obtain ⟨u, hu_sub, hu_ap⟩ := ap_of_nat_step hs_pos hmem_fwd
      exact hSfree u hu_sub hu_ap
  · rw [← hScard]
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod M) (S : Set ℕ) := by
      intro x hx y hy hxy
      have hxB := Finset.mem_Icc.mp (hSsub hx)
      have hyB := Finset.mem_Icc.mp (hSsub hy)
      have hval := congrArg ZMod.val hxy
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      exact hval
    rw [Finset.card_image_of_injOn hinj]
