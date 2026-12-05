import OMAStatements.S_mo_255593
import Mathlib
open OMA.S_mo_255593
private abbrev G := Equiv.Perm (Fin 3)
private def H (i : Fin 3) : Subgroup G := MulAction.stabilizer G i
private theorem crit (m : G) (A : Subgroup G) : Reduction m A ↔ ∃ g : G, g⁻¹ * m * g ∈ A := by
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (s 0)
    refine ⟨g, ?_⟩
    have h : s 0 = m • s 0 := (hs.apply_eq_of_preconnectedSpace 0 (0+1)).trans (he 0)
    rw [← hg] at h
    change (g : G ⧸ A) = ((m*g : G) : G ⧸ A) at h
    simpa [mul_assoc] using (QuotientGroup.eq.mp h)
  · rintro ⟨g,h⟩
    refine ⟨fun _ => (g : G ⧸ A), IsLocallyConstant.const _, fun _ => ?_⟩
    apply QuotientGroup.eq.mpr
    simpa [mul_assoc] using h
private lemma recenter {X K : Type} [TopologicalSpace X] [Group K] [TopologicalSpace K] {A : Subgroup K} {Q : X → Set K} (h : Adapted A Q) (y : X) {a : K} (ha : a ∈ Q y) (g : K) : g ∈ Q y ↔ a⁻¹ * g ∈ A := by
  obtain ⟨U,_,hy,f,_,hf⟩ := h y
  have ha' := (hf y hy a).1 ha
  rw [hf y hy g]
  constructor
  · intro hg
    simpa [mul_assoc] using A.mul_mem (A.inv_mem ha') hg
  · intro hg
    simpa [mul_assoc] using A.mul_mem ha' hg

theorem OMA.solution : type_of% @OMA.S_mo_255593.main := by
  constructor
  · intro X K _ _ _ _ A B Q R hQ hR
    constructor
    · intro h x
      obtain ⟨U,oU,hx,f,hf,hm⟩ := h x
      refine ⟨U,oU,hx,f,hf,fun y hy g => ?_⟩
      exact and_congr (recenter hQ y (hm y hy).1 g) (recenter hR y (hm y hy).2 g)
    · intro h x
      obtain ⟨U,oU,hx,f,hf,hm⟩ := h x
      exact ⟨U,oU,hx,f,hf,fun y hy => (hm y hy (f y)).2 (by simp)⟩
  intro hall
  let m : G := Equiv.swap 1 2
  let p : G := Equiv.swap 0 1
  have ha : m ∈ H 0 := by change m 0 = 0; decide
  have hb : m ∉ H 1 := by change ¬m 1 = 1; decide
  have hab : H 0 ≠ H 1 := fun h => hb (h ▸ ha)
  have hA : Reduction m (H 0) := (crit ..).2 ⟨1, by simpa using ha⟩
  have hB : Reduction m (H 1) := (crit ..).2 ⟨p, by change (p⁻¹ * m * p) 1 = 1; decide⟩
  obtain ⟨g,hg⟩ := (crit ..).1 (hall G m _ _ hab hA hB)
  have h0 : g.symm (m (g 0)) = 0 := hg.1
  have h1 : g.symm (m (g 1)) = 1 := hg.2
  have fix : ∀ i, m i = i → i = 0 := by decide
  have e0 := fix _ (g.symm_apply_eq.mp h0)
  have e1 := fix _ (g.symm_apply_eq.mp h1)
  exact (by decide : (0 : Fin 3) ≠ 1) (g.injective (e0.trans e1.symm))
