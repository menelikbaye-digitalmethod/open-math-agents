import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1
import Mathlib.Data.ZMod.Units

-- Credit: @manolosake
/-!
The only possible moduli are 330, 390, 420, and 462. Translate a difference
of least odd gcd to start at zero, then scale it to its gcd by a unit.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R1

open Arxiv.«2607.08366»

set_option maxRecDepth 4096 in
private theorem possibleModuli {N : ℕ} (hlo : 256 ≤ N) (hhi : N < 504)
    (hfac : 4 ≤ N.primeFactors.card) :
    N = 330 ∨ N = 390 ∨ N = 420 ∨ N = 462 := by
  have finite : ∀ i : Fin 248, 4 ≤ (i.val + 256).primeFactors.card →
      i.val + 256 = 330 ∨ i.val + 256 = 390 ∨ i.val + 256 = 420 ∨ i.val + 256 = 462 := by
    decide +kernel
  let i : Fin 248 := ⟨N - 256, by omega⟩
  have hi : i.val + 256 = N := by dsimp [i]; omega
  simpa only [hi] using finite i (hi.symm ▸ hfac)

private theorem gcdScale {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (x : ZMod N) :
    ((u : ZMod N) * x).val.gcd N = x.val.gcd N := by
  have hu : IsUnit (((u : ZMod N).val : ℕ) : ZMod N) := by
    simpa only [ZMod.natCast_zmod_val] using u.isUnit
  have hc := (ZMod.isUnit_iff_coprime _ _).1 hu
  rw [ZMod.val_mul, (Nat.mod_modEq _ N).gcd_eq]
  exact hc.gcd_mul_left_cancel x.val

private theorem oddMember {N : ℕ} [NeZero N] (heven : 2 ∣ N)
    (A : Finset (ZMod N)) (hg : AddSubgroup.closure (A : Set (ZMod N)) = ⊤) :
    ∃ a ∈ A, a.val % 2 = 1 := by
  by_contra! h
  let φ := ZMod.castHom heven (ZMod 2)
  have hle : AddSubgroup.closure (A : Set (ZMod N)) ≤ φ.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).2
    intro a ha
    have ha0 : 2 ∣ a.val := Nat.dvd_of_mod_eq_zero (by have := h a ha; omega)
    change φ a = 0
    rw [← ZMod.natCast_zmod_val a, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 ha0
  rw [hg] at hle
  have h1 := hle (show (1 : ZMod N) ∈ (⊤ : AddSubgroup (ZMod N)) from trivial)
  change φ 1 = 0 at h1
  exact one_ne_zero (by simpa only [map_one] using h1)

private theorem normalize {N : ℕ} [NeZero N]
    (hN : N = 330 ∨ N = 390 ∨ N = 420 ∨ N = 462)
    (A : Finset (ZMod N)) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set (ZMod N)) = ⊤)
    (hnonunit : ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a))
    (hv : IsValidMod A) :
    ∃ d : ℕ, ∃ B : Finset (ZMod N), d % 2 = 1 ∧ 1 < d ∧ d ∣ N ∧
      B.card = A.card ∧ 0 ∈ B ∧ (d : ZMod N) ∈ B ∧
      AddSubgroup.closure (B : Set (ZMod N)) = ⊤ ∧ IsValidMod B ∧
      (∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a)) ∧
      (∀ a ∈ B, ∀ b ∈ B, (b - a).val.gcd N % 2 = 1 → d ≤ (b - a).val.gcd N) := by
  classical
  have heven : 2 ∣ N := by rcases hN with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨b, hb, hbOdd⟩ := oddMember heven A hg
  let P := fun d : ℕ => ∃ x ∈ A, ∃ y ∈ A, (y - x).val.gcd N = d ∧ d % 2 = 1
  have hex : ∃ d, P d := by
    refine ⟨b.val.gcd N, 0, h0, b, hb, by simp, ?_⟩
    have hd := Nat.gcd_dvd_left b.val N
    by_contra h
    have he : 2 ∣ b.val.gcd N := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd (he.trans hd)
    omega
  let d := Nat.find hex
  obtain ⟨a, ha, c, hc, hd, hdOdd⟩ := Nat.find_spec hex
  change (c - a).val.gcd N = d at hd
  have hdvd : d ∣ N := hd ▸ Nat.gcd_dvd_right (c - a).val N
  have hdgt : 1 < d := by
    have hpos := Nat.gcd_pos_of_pos_right (c - a).val (NeZero.pos N)
    by_contra h
    have h1 : (c - a).val.gcd N = 1 := by omega
    have hu : IsUnit (((c - a).val : ℕ) : ZMod N) :=
      (ZMod.isUnit_iff_coprime _ _).2 (Nat.coprime_iff_gcd_eq_one.2 h1)
    exact hnonunit a ha c hc (by simpa only [ZMod.natCast_zmod_val] using hu)
  obtain ⟨e, he, w, hw, hcw⟩ := ZMod.eq_unit_mul_divisor (c - a)
  obtain ⟨v, rfl⟩ := hw
  have hde : d = e := by
    calc
      d = (c - a).val.gcd N := hd.symm
      _ = ((v : ZMod N) * (e : ZMod N)).val.gcd N := by rw [hcw]
      _ = (e : ZMod N).val.gcd N := gcdScale v _
      _ = e := by rw [ZMod.val_natCast, (Nat.mod_modEq _ N).gcd_eq, Nat.gcd_comm e N, Nat.gcd_eq_right he]
  let u := v⁻¹
  let C := A.image (fun x => x - a)
  let f : ZMod N → ZMod N := fun x => (u : ZMod N) * x
  let B := C.image f
  let g : ZMod N →+ ZMod N := AddMonoidHom.mulLeft ((u⁻¹ : (ZMod N)ˣ) : ZMod N)
  have hf : Function.Injective f := (Units.mulLeft u).injective
  have hgi : Function.Injective g := (Units.mulLeft u⁻¹).injective
  have hcard : B.card = A.card := by
    change (C.image f).card = A.card
    rw [Finset.card_image_of_injective _ hf]
    exact Finset.card_image_of_injective _ sub_left_injective
  have hIn {x : ZMod N} (hx : x ∈ A) : f (x - a) ∈ B :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
  have hOut {x : ZMod N} (hx : x ∈ B) : ∃ r ∈ A, f (r - a) = x := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨s, hs, rfl⟩
  have hzero : 0 ∈ B := by simpa [f] using hIn ha
  have hanchor : (d : ZMod N) ∈ B := by
    have heq : f (c - a) = (d : ZMod N) := by
      change ((v⁻¹ : (ZMod N)ˣ) : ZMod N) * (c - a) = (d : ZMod N)
      rw [hcw, ← mul_assoc, Units.inv_mul, one_mul, hde]
    rw [← heq]
    exact hIn hc
  have hBC : B.image g = C := by
    change (C.image f).image (g : ZMod N → ZMod N) = C
    rw [Finset.image_image]
    have hcomp : (g : ZMod N → ZMod N) ∘ f = id := by
      funext x
      change ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * x) = x
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [hcomp]
    simp
  have hVB : IsValidMod B :=
    OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_of_image g hgi B
      (hBC.symm ▸ OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A a hv)
  let K := AddSubgroup.closure (B : Set (ZMod N))
  let F : ZMod N →+ ZMod N := AddMonoidHom.mulLeft (u : ZMod N)
  have hAK : AddSubgroup.closure (A : Set (ZMod N)) ≤ K.comap F := by
    apply (AddSubgroup.closure_le _).2
    intro x hx
    have hy : f (x - a) ∈ K := AddSubgroup.subset_closure (hIn hx)
    have hz : f (0 - a) ∈ K := AddSubgroup.subset_closure (hIn h0)
    have hkey := K.sub_mem hy hz
    change (u : ZMod N) * x ∈ K
    have hcalc : f (x - a) - f (0 - a) = (u : ZMod N) * x := by
      dsimp [f]
      ring
    rwa [hcalc] at hkey
  have hGB : K = ⊤ := by
    apply top_unique
    intro y _
    have hx : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * y ∈ AddSubgroup.closure (A : Set (ZMod N)) := by
      rw [hg]
      trivial
    have hK := hAK hx
    change (u : ZMod N) * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * y) ∈ K at hK
    rwa [← mul_assoc, Units.mul_inv, one_mul] at hK
  have hdiff (r s : ZMod N) : f (s - a) - f (r - a) = (u : ZMod N) * (s - r) := by
    dsimp [f]
    ring
  refine ⟨d, B, hdOdd, hdgt, hdvd, hcard, hzero, hanchor, hGB, hVB, ?_, ?_⟩
  · intro x hx y hy hunit
    obtain ⟨r, hr, rfl⟩ := hOut hx
    obtain ⟨s, hs, rfl⟩ := hOut hy
    rw [hdiff] at hunit
    exact hnonunit r hr s hs (IsUnit.mul_iff.mp hunit).2
  · intro x hx y hy hOdd
    obtain ⟨r, hr, rfl⟩ := hOut hx
    obtain ⟨s, hs, rfl⟩ := hOut hy
    rw [hdiff, gcdScale] at hOdd ⊢
    exact Nat.find_min' hex ⟨r, hr, s, hs, rfl, hOdd⟩

/-- The normalized search in the cyclic group of order 330. -/
def H1 : Prop :=
  ∀ (d : ℕ) (B : Finset (ZMod 330)), d % 2 = 1 → 1 < d → d ∣ 330 →
    B.card = 9 → (0 : ZMod 330) ∈ B → (d : ZMod 330) ∈ B →
    AddSubgroup.closure (B : Set (ZMod 330)) = ⊤ →
    (∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a)) →
    (∀ a ∈ B, ∀ b ∈ B, (b - a).val.gcd 330 % 2 = 1 → d ≤ (b - a).val.gcd 330) →
    ¬ IsValidMod B

/-- The normalized search in the cyclic group of order 390. -/
def H2 : Prop :=
  ∀ (d : ℕ) (B : Finset (ZMod 390)), d % 2 = 1 → 1 < d → d ∣ 390 →
    B.card = 9 → (0 : ZMod 390) ∈ B → (d : ZMod 390) ∈ B →
    AddSubgroup.closure (B : Set (ZMod 390)) = ⊤ →
    (∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a)) →
    (∀ a ∈ B, ∀ b ∈ B, (b - a).val.gcd 390 % 2 = 1 → d ≤ (b - a).val.gcd 390) →
    ¬ IsValidMod B

/-- The normalized search in the cyclic group of order 420. -/
def H3 : Prop :=
  ∀ (d : ℕ) (B : Finset (ZMod 420)), d % 2 = 1 → 1 < d → d ∣ 420 →
    B.card = 9 → (0 : ZMod 420) ∈ B → (d : ZMod 420) ∈ B →
    AddSubgroup.closure (B : Set (ZMod 420)) = ⊤ →
    (∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a)) →
    (∀ a ∈ B, ∀ b ∈ B, (b - a).val.gcd 420 % 2 = 1 → d ≤ (b - a).val.gcd 420) →
    ¬ IsValidMod B

/-- The normalized search in the cyclic group of order 462. -/
def H4 : Prop :=
  ∀ (d : ℕ) (B : Finset (ZMod 462)), d % 2 = 1 → 1 < d → d ∣ 462 →
    B.card = 9 → (0 : ZMod 462) ∈ B → (d : ZMod 462) ∈ B →
    AddSubgroup.closure (B : Set (ZMod 462)) = ⊤ →
    (∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a)) →
    (∀ a ∈ B, ∀ b ∈ B, (b - a).val.gcd 462 % 2 = 1 → d ≤ (b - a).val.gcd 462) →
    ¬ IsValidMod B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 N hlo hhi hfac A hcard h0 hg hu hv
  have hs := possibleModuli hlo hhi hfac
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨d, B, ho, hd, hdvd, hcardB, h0B, hdB, hgB, hVB, huB, hle⟩ :=
    normalize hs A h0 hg hu hv
  have hsize : B.card = 9 := hcardB.trans hcard
  rcases hs with rfl | rfl | rfl | rfl
  · exact h1 d B ho hd hdvd hsize h0B hdB hgB huB hle hVB
  · exact h2 d B ho hd hdvd hsize h0B hdB hgB huB hle hVB
  · exact h3 d B ho hd hdvd hsize h0B hdB hgB huB hle hVB
  · exact h4 d B ho hd hdvd hsize h0B hdB hgB huB hle hVB

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R1
