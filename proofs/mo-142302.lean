import OMAStatements.S_mo_142302
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Tactic.Ring

open scoped Pointwise

namespace OMA.S_mo_142302

open scoped Classical

variable {G : Type*} [Group G]

/-- An injection by finitely many left translations can be made surjective. -/
private theorem paradoxical_of_bounded_injection (K : Finset G) (f : Bool × G → G)
    (hf : Function.Injective f) (hK : ∀ p, ∃ g ∈ K, g * p.2 = f p) :
    Paradoxical G := by
  let includeFirst : G → Bool × G := fun x => (false, x)
  have hinclude : Function.Injective includeFirst :=
    fun _ _ h => congrArg Prod.snd h
  let R (p : Bool × G) (x : G) := ∃ g ∈ insert 1 K, g * p.2 = x
  have hforward (p : Bool × G) : R p (f p) := by
    obtain ⟨g, hg, heq⟩ := hK p
    exact ⟨g, Finset.mem_insert_of_mem hg, heq⟩
  have hbackward (x : G) : R (includeFirst x) x :=
    ⟨1, Finset.mem_insert_self _ _, one_mul x⟩
  obtain ⟨e, he, hR⟩ :=
    Function.Embedding.schroeder_bernstein_of_rel hf hinclude R hforward hbackward
  exact ⟨insert 1 K, Equiv.ofBijective e he, hR⟩

section

variable [DecidableEq G]

/-- Restricting the two copies to a finite set gives its doubling inequality. -/
private theorem paradoxical_expansion (h : Paradoxical G) :
    ∃ K : Finset G, ∀ A : Finset G, 2 * A.card ≤ (K * A).card := by
  obtain ⟨K, f, hf⟩ := h
  refine ⟨K, fun A => ?_⟩
  have hcard := Finset.card_le_card_of_injOn f
    (s := (Finset.univ : Finset Bool) ×ˢ A) (t := K * A)
    (fun p hp => by
      obtain ⟨g, hg, heq⟩ := hf p
      have hA := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
      exact Finset.mem_coe.mpr (heq ▸ Finset.mul_mem_mul hg hA))
    f.injective.injOn
  simpa [Finset.card_product] using hcard

/-- Hall's theorem produces two disjoint copies from uniform finite-set doubling. -/
private theorem paradoxical_of_doubling (K : Finset G)
    (hK : ∀ A : Finset G, 2 * A.card ≤ (K * A).card) : Paradoxical G := by
  let neighbors (p : Bool × G) := K.image fun g => g * p.2
  have hall (U : Finset (Bool × G)) : U.card ≤ (U.biUnion neighbors).card := by
    let A := U.image Prod.snd
    have hsub : U ⊆ (Finset.univ : Finset Bool) ×ˢ A := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
    have hcard : U.card ≤ 2 * A.card := by
      simpa [Finset.card_product] using Finset.card_le_card hsub
    have hunion : U.biUnion neighbors = K * A := by
      ext x
      constructor
      · intro hx
        obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hxp
        exact Finset.mul_mem_mul hg (Finset.mem_image_of_mem _ hp)
      · intro hx
        obtain ⟨g, hg, y, hy, rfl⟩ := Finset.mem_mul.mp hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hg⟩
    rw [hunion]
    exact hcard.trans (hK A)
  obtain ⟨f, hf, hneighbors⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective neighbors).mp hall
  exact paradoxical_of_bounded_injection K f hf fun p =>
    Finset.mem_image.mp (hneighbors p)

/-- If every nonempty set expands by at least `4/3`, three products give doubling. -/
private theorem exists_small_expansion (hG : ¬ Paradoxical G) (K : Finset G) :
    ∃ A : Finset G, A.Nonempty ∧ 3 * (K * A).card < 4 * A.card := by
  by_contra h
  have step (A : Finset G) : 4 * A.card ≤ 3 * (K * A).card := by
    by_cases hA : A.Nonempty
    · exact Nat.le_of_not_gt fun hlt => h ⟨A, hA, hlt⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
  apply hG
  apply paradoxical_of_doubling (K * (K * K))
  intro A
  have h₁ := step A
  have h₂ := step (K * A)
  have h₃ := step (K * (K * A))
  calc
    2 * A.card ≤ (K * (K * (K * A))).card := by omega
    _ = ((K * (K * K)) * A).card := by simp only [mul_assoc]

end

/-- Products of finite sets in the quotient and the kernel give finite sets in the group
with controlled expansion. -/
private theorem not_paradoxical_extension (N : Subgroup G) [N.Normal]
    (hQ : ¬ Paradoxical (G ⧸ N)) (hN : ¬ Paradoxical N) : ¬ Paradoxical G := by
  intro hG
  obtain ⟨K, hK⟩ := paradoxical_expansion hG
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let s (q : G ⧸ N) : G := (QuotientGroup.mk'_surjective N q).choose
  have hs (q : G ⧸ N) : π (s q) = q := (QuotientGroup.mk'_surjective N q).choose_spec
  let liftPair (p : (G ⧸ N) × N) : G := s p.1 * (p.2 : G)
  have hproj (p : (G ⧸ N) × N) : π (liftPair p) = p.1 := by
    have hn : π (p.2 : G) = 1 := (QuotientGroup.eq_one_iff _).mpr p.2.property
    change π (s p.1 * (p.2 : G)) = p.1
    rw [map_mul, hs, hn, mul_one]
  have hinj : Function.Injective liftPair := by
    intro p q hpq
    have hfst : p.1 = q.1 := by simpa only [hproj] using congrArg π hpq
    apply Prod.ext hfst
    apply Subtype.ext
    change s p.1 * (p.2 : G) = s q.1 * (q.2 : G) at hpq
    rw [hfst] at hpq
    exact mul_left_cancel hpq
  let liftProduct (A : Finset (G ⧸ N)) (B : Finset N) := (A ×ˢ B).image liftPair
  have card_liftProduct (A : Finset (G ⧸ N)) (B : Finset N) :
      (liftProduct A B).card = A.card * B.card := by
    simp only [liftProduct, Finset.card_image_of_injective _ hinj, Finset.card_product]
  -- Left multiplication moves a quotient point and introduces a kernel correction.
  let correction (g : G) (q : G ⧸ N) : N :=
    ⟨(s (π g * q))⁻¹ * (g * s q), (QuotientGroup.eq_one_iff _).mp (by
      change π ((s (π g * q))⁻¹ * (g * s q)) = 1
      simp only [map_mul, map_inv, hs, inv_mul_cancel])⟩
  have hmove (g : G) (q : G ⧸ N) (b : N) :
      liftPair (π g * q, correction g q * b) = g * liftPair (q, b) := by
    change s (π g * q) * (((s (π g * q))⁻¹ * (g * s q)) * (b : G)) =
      g * (s q * (b : G))
    rw [← mul_assoc, mul_inv_cancel_left, mul_assoc]
  let KQ := K.image π
  obtain ⟨A, hA, hKA⟩ := exists_small_expansion hQ KQ
  let KN := (K ×ˢ A).image fun p => correction p.1 p.2
  obtain ⟨B, hB, hKB⟩ := exists_small_expansion hN KN
  have hsub : K * liftProduct A B ⊆ liftProduct (KQ * A) (KN * B) := by
    intro x hx
    obtain ⟨g, hg, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨⟨q, b⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hq, hb⟩ := Finset.mem_product.mp hp
    have hgq : π g * q ∈ KQ * A :=
      Finset.mul_mem_mul (Finset.mem_image_of_mem π hg) hq
    have hgb : correction g q * b ∈ KN * B :=
      Finset.mul_mem_mul (Finset.mem_image_of_mem _ (Finset.mk_mem_product hg hq)) hb
    exact Finset.mem_image.mpr
      ⟨(π g * q, correction g q * b), Finset.mk_mem_product hgq hgb, hmove g q b⟩
  have hlower := (hK (liftProduct A B)).trans (Finset.card_le_card hsub)
  rw [card_liftProduct, card_liftProduct] at hlower
  have hupper : 9 * ((KQ * A).card * (KN * B).card) ≤ 16 * (A.card * B.card) := calc
    9 * ((KQ * A).card * (KN * B).card) =
        (3 * (KQ * A).card) * (3 * (KN * B).card) := by ring
    _ ≤ (4 * A.card) * (4 * B.card) := Nat.mul_le_mul hKA.le hKB.le
    _ = 16 * (A.card * B.card) := by ring
  have hpos : 0 < A.card * B.card :=
    Nat.mul_pos (Finset.card_pos.mpr hA) (Finset.card_pos.mpr hB)
  omega

end OMA.S_mo_142302

open OMA.S_mo_142302 in
theorem OMA.solution : type_of% @OMA.S_mo_142302.main := by
  intro G _ N _ hG
  by_contra h
  exact not_paradoxical_extension N (fun hQ => h (Or.inl hQ))
    (fun hN => h (Or.inr hN)) hG
