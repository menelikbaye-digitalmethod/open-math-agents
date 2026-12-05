import Mathlib

/-!
# Partitions of six elements into arithmetic triples
The question asks about partitions into arithmetic progressions of length at
least three. For six elements there are exactly two unordered partitions
into two arithmetic triples. The count below is four because it records the
choice of either of the two complementary blocks; indices are 0 through 5.

Source: https://mathoverflow.net/questions/304295
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_304295

def apTriple (s : Finset (Fin 6)) : Prop :=
  ∃ x y z : Fin 6, x.val < y.val ∧ y.val < z.val ∧
    x.val + z.val = 2*y.val ∧ s = {x,y,z}

instance (s : Finset (Fin 6)) : Decidable (apTriple s) := by
  unfold apTriple
  infer_instance

theorem main : (Finset.univ.filter fun s : Finset (Fin 6) =>
    apTriple s ∧ apTriple (Finset.univ \ s)).card = 4 := by sorry

end OMA.S_mo_304295