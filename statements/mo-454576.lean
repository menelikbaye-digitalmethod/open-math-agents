import Mathlib

/-!
# A uniform finite upper bound for value-assigned partitions with a fixed collision count
Source: tony, MathOverflow 454576 (2023), https://mathoverflow.net/q/454576, CC BY-SA 4.0.
Formalization: @AndrewG179. A valued partition is a word on the alphabet of its
possible labels: blocks are precisely the nonempty fibers. We count by first choosing
which `m` of the `n` ordered positions bear either of two distinguished labels,
then assigning all other positions in order (`w`), then choosing the subset `s`
of the `m` positions bearing the first distinguished label. This parametrization
is bijective, not a restriction on the partitions. The number of pairs with equal
labels is the sum of the binomial collision counts. The bound includes even the
constant words, so applies to the question's exclusion of the one-block partition;
it applies to all N, not just the stated range. There are `L+2` labels (with one
label the question's nonconstant count is zero). Related exact distribution:
Good, Gover & Mitchell (1970), DOI 10.2307/2283591. No claim of a new asymptotic law.
-/
namespace OMA.S_mo_454576

open Finset

def otherPairs {q L : ℕ} (w : Fin q → Fin L) : ℕ :=
  ∑ a : Fin L, ((univ.filter (fun i => w i = a)).card).choose 2

def assignmentCount (n L N : ℕ) : ℕ :=
  ∑ m ∈ range (n+1), n.choose m *
    ∑ w : Fin (n-m) → Fin L,
      (univ.filter (fun s : Finset (Fin m) =>
        otherPairs w + s.card.choose 2 + (m-s.card).choose 2 = N)).card

theorem main : ∀ (n L N : ℕ), assignmentCount n L N ≤
    ∑ m ∈ range (n+1), n.choose m * (L^(n-m) * (2*m.choose (m/2))) := by
  sorry

end OMA.S_mo_454576
