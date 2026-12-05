import Mathlib

/-!
# Efficient computation of x^n mod g(x) in F₂[x]

Source: https://mathoverflow.net/questions/478472
Credit: @marcusbuffett

Use four tables of 65,536 residues for the four 16-bit digits of the
exponent. After tabulation, a query uses four lookups and three
modular polynomial multiplications.
-/

namespace OMA.S_mo_478472

open Polynomial

def digit (n i : ℕ) : Fin 65536 :=
  ⟨n / 65536 ^ i % 65536, Nat.mod_lt _ (by decide)⟩

noncomputable def table (g : (ZMod 2)[X]) (i : Fin 4) (d : Fin 65536) :
    (ZMod 2)[X] :=
  X ^ (65536 ^ (i : ℕ) * (d : ℕ)) %ₘ g

noncomputable def query (g : (ZMod 2)[X]) (n : ℕ) : (ZMod 2)[X] :=
  ((table g 0 (digit n 0) * table g 1 (digit n 1)) %ₘ g *
    ((table g 2 (digit n 2) * table g 3 (digit n 3)) %ₘ g)) %ₘ g

theorem main : ∀ (g : (ZMod 2)[X]) (n : ℕ), n < 2 ^ 64 →
    query g n = X ^ n %ₘ g := by
  sorry

end OMA.S_mo_478472
