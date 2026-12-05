import OMAStatements.S_mo_477263
import Mathlib
open OMA.S_mo_477263 Bundle Manifold
open scoped ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_477263.main := by
  intro G B _ _ V W _ _ _ _ H K _ _ I J _ _ _ _ _ _ _ _ F D L _ _ _ _ _ _ _ _ _ E Q T
  intros
  constructor
  swap
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.2.1 + p.1 * p.2.2,p.2.2))
      fun_prop
    · intro x
      ext <;> simp [shear]
    · intro t u x
      apply Prod.ext
      · change x.1 + (t+u)*x.2 = (x.1+u*x.2)+t*x.2
        ring
      · rfl
    · intro t x
      rfl
    · rintro ⟨s,hs,he⟩
      have h := congrArg Prod.fst (he 1 1)
      change (s 1).1 + 1 * (s 1).2 = (s 1).1 at h
      rw [hs] at h
      linarith
  intro S q s hker hs hq hsm a ha hinv
  let c := fun (g : G) (b : B) => (q _).comp ((a g b).comp (s b))
  have diff := fun b x => show s b (q b x) - x ∈ S b by rw [← hker, LinearMap.mem_ker, map_sub, hs, sub_self]
  have hc : ∀ g b x, c g b (q b x) = q _ (a g b x) := by
    intro g b x
    have h := hinv g b _ (diff b x)
    rw [← hker, LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at h
    exact h
  refine ⟨c, ⟨⟨?_, ?_, ?_⟩, hc, ?_⟩, ?_⟩
  · exact hq.comp (ha.1.comp (contMDiff_fst.prodMk (hsm.comp contMDiff_snd)))
  · intro b x
    have h := congrArg (fun p : TotalSpace F E => (⟨p.1,q p.1 p.2⟩ : TotalSpace D Q)) (ha.2.1 b (s b x))
    simpa [c,hs] using h
  · intro g h b x
    have e := congrArg (fun p : TotalSpace F E => (⟨p.1,q p.1 p.2⟩ : TotalSpace D Q)) (ha.2.2 g h b (s b x))
    change (⟨_, q _ (a _ _ _)⟩ : TotalSpace D Q) = ⟨_, c g _ (q _ (a h _ _))⟩
    rw [hc]
    exact e
  · intro d hd f hf he hk
    let k := fun b => (f b).comp (s b)
    have fac : ∀ b x, k b (q b x) = f b x := by
      intro b x
      have h := hk b (diff b x)
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
      exact h
    refine ⟨k, ⟨hf.comp hsm, ?_, fac⟩, ?_⟩
    · intro g b x
      change k _ (q _ (a g b (s b x))) = _
      rw [fac, he]; rfl
    · intro l hl
      funext b
      ext x
      simpa [hs,k] using hl.2.2 b (s b x)
  · intro z hz
    funext g b
    ext x
    simpa [hs,c] using hz.2.1 g b (s b x)
