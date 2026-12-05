import Mathlib

/-!
# Existence of enough local sections

Source: https://mathoverflow.net/questions/233681
Credit: @joaonevess

Question, quoted: Let π : G → X be a continuous open surjection of locally compact Hausdorff
spaces. Assume that each fiber G_x = π⁻¹(x), x ∈ X, carries a group structure making it a
locally compact group. Suppose the unit section ε : X → G is continuous as well as the
multiplication M : G^(2) → G, where G^(2) ⊆ G × G is the union of all G_x × G_x, x ∈ X.
Finally the inversion i : G → G is continuous as well. Are there enough local sections, i.e.
is G the union of the images of continuous local sections? More explicitly: for every g ∈ G
is there an open set U ⊆ X and a continuous map s : U → G with π ∘ s = id_U such that g lies
in the image of s?

The thread has no answer. The answer is no, settled here (`OMA.disproof`) by an explicit
example: X = ℝ and G = {(x, y) ∈ ℝ² : x = 0 or y ∈ xℤ} with π(x, y) = x, fiberwise addition
in y, unit section x ↦ (x, 0) and inversion (x, y) ↦ (x, -y). G is closed in ℝ², hence locally
compact Hausdorff; π is open (near (0, y) the points (t, ⌊y/t⌋ t) lie over every small t);
the fibers are the discrete groups xℤ for x ≠ 0 and ℝ for x = 0. A continuous local section
through (0, 1) would have the form t ↦ (t, k t) with one integer k for small t > 0 (by
connectedness), so it would tend to (0, 0), not (0, 1).

How every notion is read:
* X and G are topological spaces that are Hausdorff and locally compact; π is continuous,
  open and surjective.
* The group structures on the fibers are given by maps e : X → G (the identity of G_x is
  e x, so e is the unit section ε), mul : G → G → G and inv : G → G, with the group axioms
  required inside each fiber: π (e x) = x, mul g h lies in the fiber of g when g and h lie in
  the same fiber, inv g lies in the fiber of g, associativity for three elements of one fiber,
  e (π g) is a two-sided identity for g, and inv g is a two-sided inverse of g. The values of
  mul on pairs from different fibers are never used, so `mul` carries exactly the data of the
  multiplication M : G^(2) → G.
* Each fiber, with the subspace topology, is locally compact (and Hausdorff, as a subspace of
  G); it is a topological group because its operations are restrictions of the continuous
  maps below.
* Continuity of ε, of M on G^(2) = {(g, h) : π g = π h} with the subspace topology of G × G,
  and of the inversion.
* The conclusion is the explicit form quoted above: every g ∈ G lies in the range of some
  continuous s : U → G, U ⊆ X open, with π (s u) = u for all u ∈ U.
-/

namespace OMA.S_mo_233681

theorem main : ∀ (X G : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
    (π : G → X) (e : X → G) (mul : G → G → G) (inv : G → G),
    Continuous π → IsOpenMap π → Function.Surjective π →
    (∀ x, π (e x) = x) →
    (∀ g h, π g = π h → π (mul g h) = π g) →
    (∀ g, π (inv g) = π g) →
    (∀ g h k, π g = π h → π h = π k → mul (mul g h) k = mul g (mul h k)) →
    (∀ g, mul (e (π g)) g = g ∧ mul g (e (π g)) = g) →
    (∀ g, mul (inv g) g = e (π g) ∧ mul g (inv g) = e (π g)) →
    (∀ x, LocallyCompactSpace (π ⁻¹' {x})) →
    Continuous e →
    Continuous (fun p : {p : G × G // π p.1 = π p.2} => mul p.1.1 p.1.2) →
    Continuous inv →
    ∀ g : G, ∃ U : Set X, IsOpen U ∧ ∃ s : U → G, Continuous s ∧ (∀ u, π (s u) = u) ∧
      g ∈ Set.range s := by
  sorry

end OMA.S_mo_233681
