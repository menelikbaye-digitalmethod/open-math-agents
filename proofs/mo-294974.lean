import OMAStatements.S_mo_294974
import Mathlib
open OMA.S_mo_294974

theorem OMA.solution : type_of% @OMA.S_mo_294974.main := by
  intro G R _ _ _ B P N act neg D T pos l v w hBP hTD hk hv ho hlD hlpos hvT hvD uniq
  have he : act (l*v) = act w := by
    apply uniq
    · intro a ha
      obtain ⟨b,hb,eq⟩ := hvT a ha
      simpa [map_mul, Equiv.Perm.mul_apply, eq] using hlD b (hTD hb)
    · intro a ha
      simpa [map_mul, Equiv.Perm.mul_apply] using hlpos _ (hvD a ha)
  let k := (l*v)⁻¹*w
  have hkm : k ∈ act.ker := by
    change act k = 1
    dsimp [k]
    rw [map_mul, map_inv, he]
    simp
  let t : P := ⟨(v:G)*(k:G), P.mul_mem hv (hk k hkm)⟩
  have hw : (w:G) = (l:G)*(t:G) := by
    change (w:G) = (l:G) * ((v:G) * (k:G))
    simp [k, mul_assoc]
  have cover : cell P (w:G) = ⋃ p : P, ⋃ q : P, (fun x : G => (p:G)⁻¹*x*(q:G)⁻¹) ⁻¹' cell B (l:G) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨p, q, rfl⟩
      refine ⟨p,t*q,1,1,?_⟩
      simp [hw,mul_assoc]
    · rintro ⟨p,q,b,c,eq⟩
      let b' : P := ⟨(b:G),hBP b.property⟩
      let c' : P := ⟨(c:G),hBP c.property⟩
      refine ⟨p*b',t⁻¹*c'*q,?_⟩
      have hh := congrArg (fun y : G => (p:G)*y*(q:G)) eq
      simpa [hw,b',c',mul_assoc] using hh
  rw [cover]
  apply isOpen_iUnion
  intro p
  apply isOpen_iUnion
  intro q
  exact ho.preimage (by fun_prop)
