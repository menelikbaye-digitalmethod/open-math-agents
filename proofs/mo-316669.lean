import OMAStatements.S_mo_316669
import Mathlib

open OMA.S_mo_316669

theorem OMA.solution : type_of% @OMA.S_mo_316669.main := by
  intro F E _ _ _ _ h2 s _ hs
  ext ⟨t,b⟩
  constructor
  · rintro ⟨⟨⟨z,w⟩,hp⟩,he⟩
    change (normVal s z - normVal s w, 2*z*s w) = (t,b) at he
    cases he
    change z*s z + w*s w = 1 at hp
    change s (z*s z - w*s w) = z*s z - w*s w ∧
      (z*s z - w*s w)^2 + (2*z*s w)*s (2*z*s w) = 1 ∧ _
    refine ⟨?_, ?_, z, ?_⟩
    · simp only [map_sub, map_mul]
      rw [hs z, hs w]
      ring
    · simp only [map_mul, map_ofNat]
      rw [show s (s w) = w by exact hs w]
      calc
        (z*s z - w*s w)^2 + (2*z*s w) * (2*s z*w) =
            (z*s z + w*s w)^2 := by ring
        _ = 1 := by rw [hp]; ring
    · change z*s z = (1+(z*s z-w*s w))/2
      apply (eq_div_iff h2).2
      linear_combination hp
  · rintro ⟨ht,hb,u,hu⟩
    change t^2 + b*s b = 1 at hb
    change u*s u = (1+t)/2 at hu
    have hu' := (eq_div_iff h2).1 hu
    by_cases h : u = 0
    · subst u
      simp at hu'
      have ht' : t = -1 := by linear_combination -hu'
      subst t
      have hb' : b*s b = 0 := by linear_combination hb
      have hb0 : b = 0 := by simpa using hb'
      subst b
      exact ⟨⟨(0,1), by simp [normVal]⟩, by simp [hopf,normVal]⟩
    · let w := s b / (2*s u)
      have hn : s u ≠ 0 := by simpa using h
      have hw : s w = b / (2*u) := by
        simp only [w,map_div₀,map_mul,map_ofNat,hs b,hs u]
      have hnw : w * s w = (1-t)/2 := by
        rw [hw]
        dsimp [w]
        field_simp [hn]
        linear_combination hb + (t-1)*hu'
      have hp : normVal s u + normVal s w = 1 := by
        unfold normVal; rw [hu,hnw]; field_simp; ring
      refine ⟨⟨(u,w),hp⟩, Prod.ext ?_ ?_⟩
      · change u*s u - w*s w = t
        rw [hu,hnw]; field_simp; ring
      · change 2*u*s w = b
        rw [hw]; field_simp
