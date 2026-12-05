import OMAStatements.S_mo_259096
import Mathlib
open OMA.S_mo_259096
theorem OMA.solution : type_of% @OMA.S_mo_259096.main := by
  intro R M P _ _ _ _ _ q hq f hf
  dsimp only
  let S := relations q f
  let t := q.comp (LinearMap.snd R M P)
  have ht : S ≤ t.ker := by
    rintro _ ⟨k,rfl⟩
    exact k.property
  let d := S.liftQ t ht
  refine ⟨d, fun _ _ => rfl, LinearMap.ker_eq_bot.mp ?_, ?_, ?_, ?_⟩
  · apply le_antisymm _ (bot_le)
    intro m hm
    have hmem : (m,(0:P)) ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hm
    obtain ⟨k,hk⟩ := hmem
    change (-f k, (k:P)) = (m,0) at hk
    have hk0 : k = 0 := Subtype.ext (congrArg Prod.snd hk)
    change m = 0
    simpa [hk0] using (congrArg Prod.fst hk).symm
  · apply le_antisymm
    · rintro _ ⟨m,rfl⟩
      exact map_zero q
    · intro w hw
      obtain ⟨⟨m,p⟩,rfl⟩ := S.mkQ_surjective w
      change q p = 0 at hw
      let k : q.ker := ⟨p,hw⟩
      refine ⟨m + f k, ?_⟩
      symm
      apply (Submodule.Quotient.eq S).mpr
      refine ⟨k, ?_⟩
      change (-f k,p) = (m,p) - (m + f k,0)
      ext <;> simp
  · intro m
    obtain ⟨p,rfl⟩ := hq m
    exact ⟨S.mkQ (0,p),rfl⟩
  · rintro ⟨r,hr⟩
    apply hf
    refine ⟨(r.comp S.mkQ).comp (LinearMap.inr R M P), ?_⟩
    apply LinearMap.ext
    intro k
    have he := LinearMap.congr_fun hr (f k)
    change r (S.mkQ (f k,0)) = f k at he
    change r (S.mkQ (0,(k:P))) = f k
    rw [← he]
    apply congrArg r
    apply (Submodule.Quotient.eq S).mpr
    refine ⟨k, ?_⟩
    change (-f k,(k:P)) = (0,(k:P)) - (f k,0)
    ext <;> simp
