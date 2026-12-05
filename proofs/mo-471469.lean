import OMAStatements.S_mo_471469
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_471469.main := by
  intro K A B C D _ _ _ _ _ _ _ _ _ p q r f g hp hq hc s t hs ht hf hg x y
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨b,hb⟩ := hg x hx
    have h : - (q y + q b) = t • x := by
      rw [hb] at hy
      calc
        -(q y + q b) = t • x - (q y + (t • x + q b)) := by abel
        _ = t • x := by rw [hy, sub_zero]
    let u := t⁻¹ • (-(y+b))
    have hu : q u = x := by
      change q (t⁻¹ • (-(y+b))) = x
      rw [map_smul, map_neg, map_add, h, smul_smul, inv_mul_cancel₀ ht, one_smul]
    let z := y - f u
    have hz : q z = 0 := by
      have he := hc u
      rw [hu] at he
      change q (y - f u) = 0
      rw [map_sub]
      calc
        q y - q (f u) = (q y + g x) - (q (f u) + g x) := by abel
        _ = 0 := by rw [hy, he, sub_self]
    obtain ⟨a,ha⟩ := hf z hz
    refine ⟨u + s⁻¹ • z, -(s⁻¹ • a), ?_, ?_⟩
    · simp [hz, hu]
    · simp only [map_neg,map_smul,map_add,ha,smul_add,smul_smul,inv_mul_cancel₀ hs,one_smul]
      dsimp [z]
      abel
  · rintro ⟨u,v,rfl,rfl⟩
    exact ⟨hq u, by simp [hp, hc]⟩
