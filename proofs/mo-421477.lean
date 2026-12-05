import OMAStatements.S_mo_421477
import Mathlib
open OMA.S_mo_421477

theorem OMA.solution : type_of% @OMA.S_mo_421477.main := by
  intro K G S V _ _ _ _ _ i ρ R U C L n e he hC hL hU a ha b hb hab
  obtain ⟨hc, hn, hl⟩ := (hU a ha _).mp rfl
  apply (hU b hb _).mpr
  refine ⟨hC _ hc, ?_, ?_⟩
  · intro z hz y hy
    obtain ⟨x,hx,rfl⟩ := hy
    let f := MulAut.conj n
    have hz' : ∀ s, Commute (f.symm z) (i s) := by
      intro s
      change f.symm z * i s = i s * f.symm z
      apply f.injective
      rw [map_mul, map_mul, f.apply_symm_apply, show f (i s) = i (e s) from he s]
      exact (hz (e s)).eq
    refine ⟨f.symm z * x * (f.symm z)⁻¹, hn _ hz' _ hx, ?_⟩
    change f (_ * _ * _) = z * f x * z⁻¹
    simp
  · have comm (s : S) (x : V) : ρ (i (e s)) (ρ n x) = ρ n (ρ (i s) x) := by
      have h := he s
      rw [MulAut.conj_apply] at h
      have h' : i (e s) * n = n * i s := by rw [← h]; group
      simpa using congrArg (fun g => ρ g x) h'
    have transport (c d : S →* Kˣ) (h : ∀ s, d (e s) = c s) :
        (weight (ρ.comp i) c).map (ρ n).toLinearMap = weight (ρ.comp i) d := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩ t
        obtain ⟨s,rfl⟩ := e.surjective t
        change ρ (i (e s)) (ρ n x) = (d (e s) : K) • ρ n x
        rw [comm, h, ← (ρ n).map_smul]
        exact congrArg (ρ n) (hx s)
      · intro hy
        refine ⟨(ρ n).symm y, ?_, (ρ n).apply_symm_apply y⟩
        intro s
        apply (ρ n).injective
        change ρ n (ρ (i s) _) = ρ n ((c s : K) • _)
        rw [← comm, LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, ← h]
        exact hy (e s)
    rw [hL _ hc, hl, Submodule.map_sup, transport a b hab, transport (a*a) (b*b) (by intro s; simp [hab])]
