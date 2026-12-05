import OMAReductions.R_oeis_a351413_R1
import Mathlib

-- Credit: @alchemist2014 (research direction), OpenAI Codex (proof and computation).
namespace OMA.R_oeis_a351413_R1_H2_R2

open OMA.S_oeis_a351413

private theorem stable_chain {I : Instance 8} (hl : IsLatin I)
    {μ : Equiv.Perm (Fin 8)} (hs : IsStable I μ) :
    let v := fun x => I.1 x (μ x)
    ∀ i j : Fin 8, i.val + 1 = j.val →
      (Finset.univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm i) =
      (Finset.univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm j) := by
  let factor (I : Instance 8) (r x : (Fin 8)) : (Fin 8) := (I.1 x).symm r
  let rankOf (I : Instance 8) (μ : Equiv.Perm (Fin 8)) (x : (Fin 8)) := I.1 x (μ x)
  let waiting (v : (Fin 8) → (Fin 8)) (k : (Fin 8)) : Finset (Fin 8) :=
    Finset.univ.filter (fun x => k ≤ v x)
  have factor_inj {I : Instance 8} (hl : IsLatin I) (i : (Fin 8)) :
      Function.Injective (factor I i) := by
    intro x y h
    let w := factor I i x
    have hx : I.1 x w = i := (I.1 x).apply_symm_apply i
    have hy : I.1 y w = i := by
      change I.1 y (factor I i x) = i
      rw [h]
      exact (I.1 y).apply_symm_apply i
    apply (I.2 w).injective
    apply Fin.ext
    have h1 := hl x w
    have h2 := hl y w
    rw [hx] at h1
    rw [hy] at h2
    omega

  have cut_image {I : Instance 8} (hl : IsLatin I)
      {μ : Equiv.Perm (Fin 8)} (hs : IsStable I μ) (i k : (Fin 8))
      (hik : i.val ≤ k.val) (hki : k.val ≤ i.val + 1) :
      (waiting (rankOf I μ) k).image (factor I i) =
        (waiting (rankOf I μ) k).image μ := by
    let S := waiting (rankOf I μ) k
    change S.image (factor I i) = S.image μ
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      let w := factor I i x
      let b := μ.symm w
      have hb : μ b = w := μ.apply_symm_apply w
      have hxk : k ≤ rankOf I μ x := (Finset.mem_filter.mp hx).2
      have hxi : I.1 x w = i := (I.1 x).apply_symm_apply i
      have hbi : I.1 b w = rankOf I μ b := by simp only [rankOf, hb]
      refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hb⟩
      by_contra bad
      have hbad : (rankOf I μ b).val < k.val := lt_of_not_ge bad
      have hgood : k.val ≤ (rankOf I μ x).val := hxk
      have hne : x ≠ b := by
        intro h
        rw [h] at hgood
        exact (Nat.not_lt_of_ge hgood) hbad
      have hxr : rankOf I μ x ≠ i := by
        intro he
        have hm : μ x = w := (I.1 x).injective (he.trans hxi.symm)
        exact hne (μ.injective (hm.trans hb.symm))
      have hbr : rankOf I μ b ≠ i := by
        intro he
        have hbw : factor I i b = w := by
          change (I.1 b).symm i = w
          rw [← hbi.trans he, Equiv.symm_apply_apply]
        exact hne (factor_inj hl i hbw).symm
      have hxm : (rankOf I μ x).val ≠ i.val := fun h => hxr (Fin.ext h)
      have hbm : (rankOf I μ b).val ≠ i.val := fun h => hbr (Fin.ext h)
      have below : (rankOf I μ b).val < i.val := by omega
      have above : i.val < (rankOf I μ x).val := by omega
      have hm : I.1 x w < I.1 x (μ x) := by
        rw [hxi]
        exact above
      have hw' : I.2 w x < I.2 w (μ.symm w) := by
        change I.2 w x < I.2 w b
        have h1 := hl x w
        have h2 := hl b w
        rw [hxi] at h1
        rw [hbi] at h2
        omega
      exact hs x w ⟨hm, hw'⟩
    · rw [Finset.card_image_of_injective _ μ.injective,
          Finset.card_image_of_injective _ (factor_inj hl i)]

  intro v i j hij
  exact (cut_image hl hs i j (by omega) (by omega)).trans
    (cut_image hl hs j j (by omega) (by omega)).symm

def H1 : Prop := ∀ I : Instance 8, IsLatin I →
    let bad : Set (Fin 7) := {i : Fin 7 | ¬ ∀ x : Fin 8, ∃ y : Fin 8,
      (I.1 y).symm i.castSucc = (I.1 x).symm i.succ ∧
      (I.1 y).symm i.succ = (I.1 x).symm i.castSucc}
    bad.Subsingleton → Nat.card {v : Fin 8 → Fin 8 // ∀ i j : Fin 8, i.val + 1 = j.val →
      (Finset.univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm i) =
      (Finset.univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm j)} ≤ 268

def H2 : Prop := ∀ I : Instance 8, IsLatin I →
    let bad : Set (Fin 7) := {i : Fin 7 | ¬ ∀ x : Fin 8, ∃ y : Fin 8,
      (I.1 y).symm i.castSucc = (I.1 x).symm i.succ ∧
      (I.1 y).symm i.succ = (I.1 x).symm i.castSucc}
    ¬ bad.Subsingleton → Nat.card {v : Fin 8 → Fin 8 // ∀ i j : Fin 8, i.val + 1 = j.val →
      (Finset.univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm i) =
      (Finset.univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm j)} ≤ 268

theorem main : H1 → H2 → OMA.R_oeis_a351413_R1.H2 := by
  intro lo hi I hl
  let ok (v : Fin 8 → Fin 8) : Prop := ∀ i j : Fin 8, i.val + 1 = j.val →
      (Finset.univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm i) =
      (Finset.univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm j)
  let f : {μ : Equiv.Perm (Fin 8) // IsStable I μ} → {v : Fin 8 → Fin 8 // ok v} :=
    fun μ => ⟨fun x => I.1 x (μ.val x), stable_chain hl μ.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply (I.1 x).injective
    exact congrFun (congrArg Subtype.val h) x
  let bad : Set (Fin 7) := {i : Fin 7 | ¬ ∀ x : Fin 8, ∃ y : Fin 8,
      (I.1 y).symm i.castSucc = (I.1 x).symm i.succ ∧
      (I.1 y).symm i.succ = (I.1 x).symm i.castSucc}
  apply (Nat.card_le_card_of_injective f hf).trans
  by_cases h : bad.Subsingleton
  · exact lo I hl h
  · exact hi I hl h

end OMA.R_oeis_a351413_R1_H2_R2
