import OMAStatements.S_mo_355455
import Mathlib
open OMA.S_mo_355455

theorem OMA.solution : type_of% @OMA.S_mo_355455.main := by
  intro R E F H _ _ _ _ _ _ _ G A W d C P L n hL hC hd hn hA
  have hLi (u : Rˣ) : L u⁻¹ = -L u := by
    have h0 := hL (1 : Rˣ) 1
    simp only [one_mul] at h0
    have h1 : L 1 = 0 := add_left_cancel (show L 1 + L 1 = L 1 + 0 by rw [add_zero, ← h0])
    exact eq_neg_of_add_eq_zero_left (by rw [← hL, inv_mul_cancel, h1])
  have step : ∀ u ∈ G, ∀ a ∈ A, ∀ t,
      let b := gaugePair L u a t
      b.1 ∈ A ∧ (Sol W d C P n b.1 b.2 ↔ Sol W d C P n a t) ∧
        normalized L n b.1 b.2 = normalized L n a t := by
    intro u hu a ha t
    change (u : R) • a ∈ A ∧ (Sol W d C P n ((u : R) • a) (t - L u) ↔ Sol W d C P n a t) ∧ _
    obtain ⟨ha', he⟩ := hA u hu a ha
    have hs (x : F) : (((u * n a)⁻¹ : Rˣ) : R) • ((u : R) • x) =
        (((n a)⁻¹ : Rˣ) : R) • x := by
      rw [smul_smul, ← Units.val_mul]
      simp
    refine ⟨ha', ?_, ?_⟩
    · simp only [Sol, hd, map_sub, hC, sub_zero, map_smul, he, hs, LinearMap.sub_apply]
      rw [← smul_add]
      have hh : d a + W (L u) a + (W t a - W (L u) a) = d a + W t a := by abel
      rw [hh]
      constructor
      · rintro ⟨h, k⟩
        refine ⟨?_, k⟩
        have hh := congrArg (fun z : H => (((u⁻¹ : Rˣ) : R)) • z) h
        simpa [smul_smul, ← Units.val_mul] using hh
      · rintro ⟨h, k⟩
        exact ⟨by simp [h], k⟩
    · change normalized L n ((u : R) • a) (t - L u) = normalized L n a t
      apply Prod.ext
      · change (((n ((u : R) • a))⁻¹ : Rˣ) : R) • ((u : R) • a) = _
        rw [he, hs]
        rfl
      · change t - L u + L (n ((u : R) • a)) = t + L (n a)
        rw [he, hL]
        abel
  have norm_step (a : F) (t : E) : normalized L n a t = gaugePair L (n a)⁻¹ a t := by
    unfold normalized gaugePair
    rw [hLi, sub_neg_eq_add]
  refine ⟨step, ?_, ?_⟩
  · intro a ha t
    change (normalized L n a t).1 ∈ A ∧ n (normalized L n a t).1 = 1 ∧ _
    simp only [norm_step]
    have hu := G.inv_mem (hn a ha)
    obtain ⟨hb, hh, _⟩ := step _ hu a ha t
    refine ⟨hb, ?_, hh⟩
    exact (hA _ hu a ha).2.trans (inv_mul_cancel _)
  · intro a ha b hb t s
    constructor
    · intro h
      have hf := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      change ((n a)⁻¹ : Rˣ) • a = ((n b)⁻¹ : Rˣ) • b at hf
      change t + L (n a) = s + L (n b) at ht
      refine ⟨n b * (n a)⁻¹, G.mul_mem (hn b hb) (G.inv_mem (hn a ha)), ?_⟩
      apply Prod.ext
      · change (n b * (n a)⁻¹) • a = b
        rw [mul_smul, hf, ← mul_smul, mul_inv_cancel, one_smul]
      · change t - L (n b * (n a)⁻¹) = s
        rw [hL, hLi, ← sub_eq_add_neg, sub_sub_eq_add_sub, ht, add_sub_cancel_right]
    · rintro ⟨u, hu, hh⟩
      have h := (step u hu a ha t).2.2
      change normalized L n (gaugePair L u a t).1 (gaugePair L u a t).2 = _ at h
      rw [hh] at h
      exact h.symm
