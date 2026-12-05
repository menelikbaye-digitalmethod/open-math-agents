import Mathlib

/-!
# Maximal p-extension and pro-p extension

Source: https://mathoverflow.net/questions/458150
Credit: @pankajarm

What is stated: on the Iwasawa algebra of Z_p with coefficients in Z_p, identified as usual with
the power series ring Z_p[[T]], the three adic topologies named in the question (the p-adic one,
the T-adic one and the (p,T)-adic one) are pairwise different. The asker writes that it seems the
three are the same; they are not.
Reading choices: the Iwasawa algebra is taken in its standard power series model
`PowerSeries ℤ_[p]`, with T the variable `PowerSeries.X` and p the image of the prime. The I-adic
topology of an ideal I is Mathlib's `Ideal.adicTopology` (the ring topology in which the powers of
I form a basis of neighbourhoods of 0). The statement is for every prime p.
Asks left out: the questions on the terminology p-extension versus pro-p extension, on the union
of the p-Hilbert class fields, on the existence of the maximal pro-p extension, on the topology of
the Iwasawa module X and the continuity of the action, and on other coefficient rings or
non-commutative groups.
How it is settled: refuted by a proof in the proof file: equal adic topologies would force a power
of one ideal into the other, which fails on the elements p^m and T^m.
-/

namespace OMA.S_mo_458150

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (Ideal.span {((p : ℕ) : PowerSeries ℤ_[p])}).adicTopology ≠
        (Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])}).adicTopology ∧
    (Ideal.span {((p : ℕ) : PowerSeries ℤ_[p])}).adicTopology ≠
        (Ideal.span {((p : ℕ) : PowerSeries ℤ_[p]), PowerSeries.X}).adicTopology ∧
    (Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])}).adicTopology ≠
        (Ideal.span {((p : ℕ) : PowerSeries ℤ_[p]), PowerSeries.X}).adicTopology := by sorry

end OMA.S_mo_458150
