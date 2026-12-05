import OMAStatements.S_mo_280231
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_280231.main := by
  intro V _ _ n c hc F hF ⟨a, ha⟩ ⟨b, hb⟩
  classical
  let G := fun i => (F i).comap c.toLinearMap
  have hG : Antitone G := fun _ _ h => Submodule.comap_mono (hF h)
  constructor
  · intro h
    change ∀ p, IsCompl (F p) (G (n-p+1)) at h
    let H := fun p : ℤ => F p ⊓ G (n-p)
    have h' (p : ℤ) : IsCompl (F (p+1)) (G (n-p)) := by
      convert h (p+1) using 2 <;> congr 1 <;> omega
    have split (p : ℤ) : F p ≤ F (p+1) ⊔ H p := by
      intro x hx
      have ht : x ∈ F (p+1) ⊔ G (n-p) := (h' p).sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ht
      have hy' := hF (show p ≤ p+1 by omega) hy
      exact Submodule.mem_sup.mpr ⟨y,hy,z,⟨by simpa using (F p).sub_mem hx hy', hz⟩,rfl⟩
    have tail (p : ℤ) : F p = ⨆ i ≥ p, H i := by
      apply le_antisymm _ (iSup₂_le fun i hi => le_trans (show H i ≤ F i from inf_le_left) (hF hi))
      suffices key : ∀ (k : ℕ) (q : ℤ), b-q ≤ k → F q ≤ ⨆ i ≥ q, H i by
        exact key (b-p).toNat p (by omega)
      intro k
      induction k with
      | zero => intro q hq; exact (hF (show b ≤ q by omega)).trans (hb.symm ▸ bot_le)
      | succ k ih =>
        intro q hq
        apply (split q).trans
        apply sup_le
        · apply (ih (q+1) (by omega)).trans
          exact iSup₂_le fun i hi => le_iSup_of_le i (le_iSup_of_le (by omega) le_rfl)
        · exact le_iSup₂ (f := fun (i : ℤ) (_ : i ≥ q) => H i) q le_rfl
    refine ⟨H, ?_, ?_, ?_, tail⟩
    · intro p
      have oth : (⨆ j, ⨆ (_ : j ≠ p), H j) ≤ F (p+1) ⊔ G (n-p+1) := by
        apply iSup₂_le
        intro j hj
        by_cases hle : p < j
        · exact le_sup_of_le_left ((show H j ≤ F j from inf_le_left).trans (hF (by omega)))
        · exact le_sup_of_le_right ((show H j ≤ G (n-j) from inf_le_right).trans (hG (by omega)))
      apply Disjoint.mono_right oth
      apply Submodule.disjoint_def.mpr
      intro x hx hsum
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hsum
      have hy' := hF (show p ≤ p+1 by omega) hy
      have hz' : z ∈ F p := by simpa using (F p).sub_mem hx.1 hy'
      have he := Submodule.disjoint_def.mp (h p).disjoint z hz' hz
      subst z
      simp only [add_zero] at *
      exact Submodule.disjoint_def.mp (h' p).disjoint y hy hx.2
    · apply top_unique
      rw [← ha, tail]
      exact iSup₂_le fun i _ => le_iSup H i
    · intro p
      ext x
      change (c x ∈ F p ∧ c (c x) ∈ F (n-p)) ↔ (x ∈ F (n-p) ∧ c x ∈ F (n-(n-p)))
      rw [hc, show n-(n-p) = p by omega, and_comm]
  · intro ⟨H, hI, hT, hC, hS⟩ p
    have mc (S : Submodule ℂ V) : S.comap c.toLinearMap = S.map c.toLinearMap := by
      ext x
      change c x ∈ S ↔ ∃ y ∈ S, c y = x
      constructor
      · exact fun hx => ⟨c x,hx,hc x⟩
      · rintro ⟨y,hy,rfl⟩
        simpa [hc y] using hy
    have left : (F (n-p+1)).comap c.toLinearMap = ⨆ i < p, H i := by
      rw [mc, hS, Submodule.map_iSup]
      simp_rw [Submodule.map_iSup, ← mc, hC]
      apply le_antisymm
      · apply iSup₂_le
        intro i hi
        exact le_iSup_of_le (n-i) (le_iSup_of_le (by omega) le_rfl)
      · apply iSup₂_le
        intro i hi
        exact le_iSup_of_le (n-i) (le_iSup_of_le (by omega) (by rw [show n-(n-i) = i by omega]))
    rw [left, hS p]
    constructor
    · exact hI.disjoint_biSup_biSup (s := Set.Ici p) (t := Set.Iio p) (Set.disjoint_left.mpr (by
        intro x hx hy
        change p ≤ x at hx
        change x < p at hy
        exact (not_lt_of_ge hx) hy))
    · apply codisjoint_iff.mpr
      apply top_unique
      rw [← hT]
      apply iSup_le
      intro i
      by_cases hi : p ≤ i
      · exact le_sup_of_le_left (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
      · exact le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le (lt_of_not_ge hi) le_rfl))
