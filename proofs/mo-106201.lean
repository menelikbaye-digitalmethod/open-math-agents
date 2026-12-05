import OMAStatements.S_mo_106201
import Mathlib

open OMA.S_mo_106201

theorem OMA.solution : type_of% @OMA.S_mo_106201.main := by
  intro A T _ _ q hodd hq f hn hc
  let z : isometries q := ⟨(AddEquiv.neg A).toEquiv, fun _ _ => neg_add _ _, hq⟩
  let act (g : isometries q) : A ≃+ A := ⟨g.val, g.property.1⟩
  have hz (g : isometries q) : z * g = g * z := by
    apply Subtype.ext
    ext x
    change -(act g x) = act g (-x)
    simp
  obtain ⟨n, hncard⟩ := hodd
  have half (x : A) : (n + 1) • (x + x) = x := by
    have ht : Fintype.card A • x = 0 := card_nsmul_eq_zero
    rw [hncard] at ht
    rw [nsmul_add, ← add_nsmul]
    have he : n + 1 + (n + 1) = (2 * n + 1) + 1 := by omega
    rw [he, add_nsmul, ht, one_nsmul, zero_add]
  let c : isometries q → A := fun g => f g z - f z g
  refine ⟨fun g => (n + 1) • c g, ?_, ?_⟩
  · simp [c, (hn z).1, (hn z).2]
  intro g h
  have h₁ := hc z g h
  have h₂ := hc g z h
  have h₃ := hc g h z
  change f z g + f (z * g) h = -f g h + f z (g * h) at h₁
  change f g z + f (g * z) h = act g (f z h) + f g (z * h) at h₂
  change f g h + f (g * h) z = act g (f h z) + f g (h * z) at h₃
  rw [hz g] at h₁
  rw [hz h] at h₂
  have hd : f g h + f g h = c g + act g (c h) - c (g * h) := by
    dsimp only [c]
    rw [map_sub]
    symm
    calc
      _ = f g h + f g h
          - ((f z g + f (g * z) h) - (-f g h + f z (g * h)))
          + ((f g z + f (g * z) h) - (act g (f z h) + f g (h * z)))
          - ((f g h + f (g * h) z) - (act g (f h z) + f g (h * z))) := by abel
      _ = _ := by rw [h₁, h₂, h₃]; simp
  change f g h = (n + 1) • c g + act g ((n + 1) • c h) - (n + 1) • c (g * h)
  calc
    f g h = (n + 1) • (f g h + f g h) := (half _).symm
    _ = _ := by rw [hd, nsmul_sub, nsmul_add, map_nsmul]
