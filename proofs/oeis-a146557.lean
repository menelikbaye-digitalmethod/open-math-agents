import OMAStatements.S_oeis_a146557
import Mathlib

-- Translations act freely on valid triples when 3 ∤ n, so n^2 divides their number.

open OMA.S_oeis_a146557

theorem V {n : ℕ} (t : Point n) {s : Finset (Point n)} (h : valid s) : valid (s.image (t + ·)) := by
  refine ⟨(Finset.card_image_of_injective s (add_right_injective t)).trans h.1, ?_, ?_⟩ <;>
    simp only [Finset.mem_image]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    simpa using h.2.1 x hx y hy (by rintro rfl; exact hne rfl)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    simpa using h.2.2 x hx y hy z hz

noncomputable instance (n : ℕ) : AddAction (Point n) {s : Finset (Point n) // valid s} where
  vadd t s := ⟨s.1.image (t + ·), V t s.2⟩
  zero_vadd s := Subtype.ext (by show s.1.image (0 + ·) = s.1; simp)
  add_vadd t u s := Subtype.ext (by
    show s.1.image (t + u + ·) = (s.1.image (u + ·)).image (t + ·)
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => by simp [add_assoc])

theorem F {n : ℕ} (h3 : ¬ 3 ∣ n) (t : Point n) (s : {s : Finset (Point n) // valid s})
    (h : t +ᵥ s = s) : t = 0 := by
  have h2 : ∑ x ∈ s.1.image (t + ·), x = ∑ x ∈ s.1, x := by
    rw [show s.1.image (t + ·) = s.1 from congrArg Subtype.val h]
  rw [Finset.sum_image (fun x _ y _ hxy => add_right_injective t hxy), Finset.sum_add_distrib,
    Finset.sum_const, s.2.1] at h2
  have h4 : (3 : ℕ) • t = 0 := by simpa using h2
  have hu : IsUnit ((3 : ℕ) : ZMod n) :=
    (ZMod.isUnit_iff_coprime 3 n).2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
  have h5 := congrArg Prod.fst h4
  have h6 := congrArg Prod.snd h4
  simp only [Prod.fst_zero, Prod.snd_zero, nsmul_eq_mul] at h5 h6
  exact Prod.ext (hu.mul_right_eq_zero.1 h5) (hu.mul_right_eq_zero.1 h6)

theorem OMA.solution : type_of% @OMA.S_oeis_a146557.main := by
  intro n hn h3
  have : NeZero n := ⟨hn.ne'⟩
  unfold a
  rw [Nat.card_congr ((Equiv.ofBijective (fun x => (⟨0, x, zero_vadd _ x⟩ :
      Σ g : Point n, AddAction.fixedBy {s : Finset (Point n) // valid s} g))
      ⟨fun x y h => congrArg (fun p => (p.2 : {s : Finset (Point n) // valid s})) h, by
        rintro ⟨g, x, hx⟩
        obtain rfl := F h3 g x hx
        exact ⟨x, rfl⟩⟩).trans (AddAction.sigmaFixedByEquivOrbitsProdAddGroup (Point n) _)),
    Nat.card_prod, Nat.card_prod, Nat.card_zmod, ← sq]
  exact dvd_mul_left _ _
