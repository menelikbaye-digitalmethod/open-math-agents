import Mathlib

/-! Source: https://mathoverflow.net/questions/80285 -/

open Finset
open scoped Classical

namespace OMA.S_mo_80285

/-- Each pair excludes multiples of its first coordinate up through its
second coordinate. The first two pairs enforce coprimality. -/
def exclusions (p a : ℕ) : Finset (ℕ × ℕ) :=
  insert (2, p ^ a - 1) (insert (p, p ^ a - 1)
    ((Ioo 1 (a - 1)).biUnion fun b =>
      (Ioo 0 (p ^ b)).image fun d => (d, d * p ^ (a - b))))

/-- An exact count by inclusion-exclusion. An intersection of excluded
sets is a single interval of multiples of the least common multiple,
so its cardinality is a difference of integer quotients. -/
theorem main : ∀ (p a : ℕ) (_ : p.Prime),
    let L := p ^ (a - 1)
    let U := p ^ a - 1
    let E := exclusions p a
    (((Ioc L U).filter fun x => x.Coprime (2 * p) ∧
      ∀ b d : ℕ, 1 < b → b < a - 1 → d ∣ x → d < p ^ b → p ^ (a - b) < x / d).card : ℤ) =
      ((U - L : ℕ) : ℤ) -
      ∑ T : E.powerset.filter (·.Nonempty),
        let m := T.1.lcm Prod.fst
        let H := T.1.inf' (mem_filter.mp T.2).2 (fun t => min U t.2)
        (-1 : ℤ) ^ (T.1.card + 1) * ((H / m - L / m : ℕ) : ℤ) := by sorry

end OMA.S_mo_80285
