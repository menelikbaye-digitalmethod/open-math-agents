import Mathlib

/-!
# Find a subdistribution

Source: https://mathoverflow.net/questions/406751
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- All parts of the composition have size 1, so a part is an index in `Fin n`.
- The two words of the set are the identity and a permutation `π`, letters in `Fin n`.
- The multiset of letters a word puts on S is `S.val.map w`.
- The claim: S is a subdistribution exactly when `π` maps S onto itself.
-/

namespace OMA.S_mo_406751

theorem main :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)),
      S.val.map (fun i => i) = S.val.map π ↔ S.image π = S := by
  sorry

end OMA.S_mo_406751
