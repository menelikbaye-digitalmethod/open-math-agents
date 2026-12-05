import Mathlib
/-! # Splitting of homomorphism from cactus group to permutation group
Source: https://mathoverflow.net/questions/65280
For three strands the cactus presentation is
⟨a,b,c | a²=b²=c²=1, ca=bc, cb=ac⟩.
Eliminating b=cac identifies it with the infinite dihedral group,
with a=sr 0, c=sr 1. The canonical map sends these to (01) and (02).
The assertion tested here is that this map has a group-homomorphic section.
-/
namespace OMA.S_mo_65280
 theorem main : ∃ (π : DihedralGroup 0 →* Equiv.Perm (Fin 3)),
    π (DihedralGroup.sr 0) = Equiv.swap 0 1 ∧
    π (DihedralGroup.sr 1) = Equiv.swap 0 2 ∧
    ∃ s : Equiv.Perm (Fin 3) →* DihedralGroup 0, π.comp s = MonoidHom.id _ := by sorry
end OMA.S_mo_65280
