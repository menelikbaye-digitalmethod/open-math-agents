import OMAStatements.S_arxiv_1905_10483
import Mathlib

-- Proposition 4.1 of arXiv:1905.10483 and the remark before it. A covering difference is a
-- surjection from the q coordinates onto Z_s, so q < s forces at most one vector, and for q = s
-- it is a bijection. Pigeonhole on v 0 - v 1 gives the bound s; the multiples a * (0, 1, ..., s-1)
-- with a below the least prime factor give the lower bound; for even s the coordinate sum of a
-- bijective difference is the nonzero sum of all of Z_s, which three vectors cannot sustain.

namespace OMA.Proof_arxiv_1905_10483

open OMA.S_arxiv_1905_10483 Finset

lemma diff_bij {s : ℕ} [NeZero s] {F : Finset (Fin s → ZMod s)} (hF : IsCovering F)
    {u v : Fin s → ZMod s} (hu : u ∈ F) (hv : v ∈ F) (h : u ≠ v) :
    Function.Bijective (fun i => u i - v i) :=
  (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun a => hF u hu v hv h a, by simp [ZMod.card]⟩

lemma card_le {s : ℕ} (hs : 2 ≤ s) (F : Finset (Fin s → ZMod s)) (hF : IsCovering F) :
    F.card ≤ s := by
  have : NeZero s := ⟨by omega⟩
  by_contra hcon
  push Not at hcon
  have hc : (univ : Finset (ZMod s)).card < F.card := by simpa [ZMod.card] using hcon
  obtain ⟨u, hu, v, hv, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun v : Fin s → ZMod s => v ⟨0, by omega⟩ - v ⟨1, by omega⟩) (fun _ _ => mem_univ _)
  have h2 := (diff_bij hF hu hv hne).1 (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
    (by simp only at heq ⊢; linear_combination heq)
  simp [Fin.ext_iff] at h2

lemma exists_family {s : ℕ} (hs : 2 ≤ s) :
    ∃ F : Finset (Fin s → ZMod s), IsCovering F ∧ F.card = s.minFac := by
  have : NeZero s := ⟨by omega⟩
  have hp : s.minFac ≤ s := Nat.minFac_le (by omega)
  let f : ℕ → (Fin s → ZMod s) := fun a i => (a : ZMod s) * ((i : ℕ) : ZMod s)
  have key : ∀ a b, a < b → b < s.minFac → ∀ c : ZMod s,
      (∃ i, f a i - f b i = c) ∧ (∃ i, f b i - f a i = c) := by
    intro a b hab hb c
    have hu : IsUnit (((b - a : ℕ) : ZMod s)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact (Nat.coprime_of_lt_minFac (by omega) (by omega)).symm
    obtain ⟨w, hw⟩ := hu
    have hw2 : (b : ZMod s) - a = w := by rw [hw, Nat.cast_sub hab.le]
    have e : ∀ x : ZMod s, (((⟨x.val, ZMod.val_lt x⟩ : Fin s) : ℕ) : ZMod s) = x :=
      fun x => ZMod.natCast_zmod_val x
    have hc : (w : ZMod s) * (↑w⁻¹ * c) = c := Units.mul_inv_cancel_left w c
    refine ⟨⟨⟨(-(↑w⁻¹ * c)).val, ZMod.val_lt _⟩, ?_⟩, ⟨⟨(↑w⁻¹ * c).val, ZMod.val_lt _⟩, ?_⟩⟩
    · simp only [f]
      rw [e]
      linear_combination (↑w⁻¹ * c) * hw2 + hc
    · simp only [f]
      rw [e]
      linear_combination (↑w⁻¹ * c) * hw2 + hc
  have hinj : Set.InjOn f (range s.minFac : Finset ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h1 := congrFun hab ⟨1, by omega⟩
    simp only [f, Nat.cast_one, mul_one] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h2
  refine ⟨(range s.minFac).image f, ?_, ?_⟩
  · intro u hu v hv huv c
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hv
    rw [mem_range] at ha hb
    have hab : a ≠ b := fun h => huv (by rw [h])
    rcases lt_or_gt_of_ne hab with h | h
    · exact (key a b h hb c).1
    · exact (key b a h ha c).2
  · rw [card_image_of_injOn hinj, card_range]

lemma sum_all (s : ℕ) [NeZero s] :
    (∑ x : ZMod s, x) = ((∑ i ∈ range s, i : ℕ) : ZMod s) := by
  have hb : Function.Bijective (fun i : Fin s => ((i : ℕ) : ZMod s)) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => by
      have h2 := congrArg ZMod.val h
      simp only [ZMod.val_cast_of_lt i.2, ZMod.val_cast_of_lt j.2] at h2
      exact Fin.ext h2, by simp [ZMod.card]⟩
  rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => ((i : ℕ) : ZMod s)) s]
  exact (hb.sum_comp (fun x => x)).symm

lemma sum_all_ne_zero (s : ℕ) [NeZero s] (he : Even s) : (∑ x : ZMod s, x) ≠ 0 := by
  intro h
  rw [sum_all, ZMod.natCast_eq_zero_iff] at h
  have g := Finset.sum_range_id_mul_two s
  have hs0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  obtain ⟨m, hm⟩ := he
  obtain ⟨k, hk⟩ := h
  rw [hk, mul_assoc] at g
  have g2 := Nat.eq_of_mul_eq_mul_left hs0 g
  omega

lemma card_le_two {s : ℕ} (hs : 2 ≤ s) (he : Even s) (F : Finset (Fin s → ZMod s))
    (hF : IsCovering F) : F.card ≤ 2 := by
  have : NeZero s := ⟨by omega⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.1 hcon
  have h1 := (diff_bij hF hu hv huv).sum_comp (fun x => x)
  have h2 := (diff_bij hF hv hw hvw).sum_comp (fun x => x)
  have h3 := (diff_bij hF hw hu (Ne.symm huw)).sum_comp (fun x => x)
  have h0 : (∑ i, (u i - v i)) + (∑ i, (v i - w i)) + (∑ i, (w i - u i)) = 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    simp
  have hneg : (∑ x : ZMod s, -x) = ∑ x : ZMod s, x :=
    Equiv.sum_comp (Equiv.neg (ZMod s)) (fun x => x)
  rw [sum_neg_distrib] at hneg
  rw [h1, h2, h3] at h0
  exact sum_all_ne_zero s he (by linear_combination h0 + hneg)

end OMA.Proof_arxiv_1905_10483

open OMA.S_arxiv_1905_10483 OMA.Proof_arxiv_1905_10483 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_10483.main := by
  intro s hs
  have : NeZero s := ⟨by omega⟩
  refine ⟨?_, card_le hs, exists_family hs, ?_⟩
  · intro q hq
    refine ⟨⟨{0}, ?_, card_singleton _⟩, ?_⟩
    · intro u hu v hv huv
      rw [mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) huv
    · rintro n ⟨F, hF, rfl⟩
      refine Finset.card_le_one.2 fun u hu v hv => ?_
      by_contra huv
      have hsurj : Function.Surjective (fun i => u i - v i) := fun a => hF u hu v hv huv a
      have := Fintype.card_le_of_surjective _ hsurj
      simp [ZMod.card] at this
      omega
  · intro he
    refine ⟨?_, ?_⟩
    · obtain ⟨F, hF, hc⟩ := exists_family hs
      exact ⟨F, hF, by rw [hc]; exact (Nat.minFac_eq_two_iff s).2 he.two_dvd⟩
    · rintro n ⟨F, hF, rfl⟩
      exact card_le_two hs he F hF
