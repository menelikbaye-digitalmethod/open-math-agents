import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1

-- Reduction HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R1 of step HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Symmetry-Reduced Shifted-Window Prime-Dominance Form (`HardyLittlewood`)

Unfolds `HardyLittlewood.SecondHardyLittlewoodConjectureFor` and `Nat.primeCounting`, exploits
symmetry `x + y = y + x` to restrict to `27 ≤ x ≤ y`, and decomposes `(0, y + x]` into the disjoint
union `(0, y] ∪ (y, y + x]`, reducing `π (x + y) ≤ π x + π y` equivalently to the shifted-interval
prime-count inequality `|((Finset.Ioc y (y + x)).filter Nat.Prime)| ≤ |((Finset.Ioc 0 x).filter Nat.Prime)|`.
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ x y : ℕ, 27 ≤ x → x ≤ y →
    ((Finset.Ioc y (y + x)).filter Nat.Prime).card ≤
      ((Finset.Ioc 0 x).filter Nat.Prime).card) →
  (∀ x y : ℕ, 27 ≤ x → 27 ≤ y → HardyLittlewood.SecondHardyLittlewoodConjectureFor x y)

def H2 : Prop :=
  ∀ x y : ℕ, 27 ≤ x → x ≤ y →
    ((Finset.Ioc y (y + x)).filter Nat.Prime).card ≤
      ((Finset.Ioc 0 x).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1
