import OMAStatements.S_mo_259094
import Mathlib
open OMA.S_mo_259094

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259094.main) := by
  rintro ⟨E, ag, modl, fd, L, R, i, p, hLL, hRR, hLR, hi, hp, hex, hLi, hRi, hpL, hpR, hn⟩
  obtain ⟨e, he⟩ := hp (1,0)
  have hk : L e - R e ∈ LinearMap.ker p := by
    simp [LinearMap.mem_ker, hpL, hpR]
  rw [← hex] at hk
  obtain ⟨a, ha⟩ := hk
  have hd : L (i a) + R (i a) = 0 := by
    rw [ha, map_sub, map_sub, hLL, hRR, hLR]
    abel
  rw [hLi, hRi, ← map_add] at hd
  have haa : X a + X a = 0 := hi (hd.trans i.map_zero.symm)
  have ha0 : a.1 = 0 := by
    have hh := congrArg Prod.snd haa
    change a.1 + a.1 = 0 at hh
    linarith
  have hxa : X (a.2,0) = a := Prod.ext ha0.symm rfl
  apply hn
  refine ⟨e, by simp [he], e + i (a.2,0), ?_⟩
  rw [map_add, hRi, hxa, ha]
  abel
