import Mathlib
open CategoryTheory

namespace OMA.S_mo_371532

theorem main :
    Mono (CommRingCat.ofHom (Int.castRingHom ℚ)) ∧
      ¬ Nonempty (RegularMono (CommRingCat.ofHom (Int.castRingHom ℚ))) := by
  sorry

end OMA.S_mo_371532
