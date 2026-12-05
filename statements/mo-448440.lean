import Mathlib

/-!
# proper retract of a limit group

Source: https://mathoverflow.net/questions/448440 (Mahtab, 8 June 2023).
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question:

> A finitely generated group `G` is called limit group if, for any finite subset `S ⊂ G`,
> there exists a homomorphism `f : G → F` (where `F` is a free group of finite rank) so that
> the restriction of `f` to `S` is injective.
>
> Let `H` be a proper retract of `G`, i.e., a subgroup `H ⪇ G` for which there exists a
> homomorphism `r : G → H` such that `r(h) = h` for all `h ∈ H`.
>
> By Louder's theorem, there is a function `D(n)` such that if `F_n → L_1 → ⋯ → L_k` is a
> sequence of proper epimorphisms of limit groups, where `F_n` is a free group with `n`
> generators, then `k ≤ D(n)`. Let `G` be a limit group. In particular, take `L_1` equal to
> `G` [...]; then there exists an integer `k_G` such that for every sequence with proper
> retractions `G = L_1 → G_2 → ⋯ → G_k`, we have `k ≤ k_G`. If `H` is a proper retract of a
> limit group `G`, then is `k_H ⪇ k_G`?

How every notion is read:

* *Limit group* (`IsLimitGroup`): `G` is finitely generated and for every finite subset `S`
  there are `n` and a homomorphism `G →* FreeGroup (Fin n)` that is injective on `S`.
* *Proper retract* (`IsProperRetract K L`): for subgroups `K, L` of the ambient group, `K` is
  a proper subgroup of `L` and there is a homomorphism `r : L →* K` with `r k = k` for all
  `k ∈ K`.
* *Sequence of proper retractions* of length `k` starting at `L_1`: subgroups
  `L_1 > L_2 > ⋯ > L_k`, each a proper retract of the previous one. Every group in such a
  sequence embeds in `L_1` (by composing the inclusions), so all of them are written as
  subgroups of the ambient group `G`; a sequence starting at the subgroup `H` is then exactly a
  sequence for `H` as a group in its own right. The sequence is recorded by `L : ℕ → Subgroup G`
  with `L 0 = L_1`; only the entries `L 0, …, L (k - 1)` matter. The trivial sequence `L_1`
  alone has length `k = 1`.
* *`k_G`*: as the source states it, `k_G` is only *some* upper bound on these lengths, which
  does not determine it (any larger integer also works, as the MathOverflow comments point
  out). Following the comments (YCor, HJRW), `k_G` is read as the *largest* length of such a
  sequence: `retractChainLength ⊤ = sSup (retractChainLengths ⊤)`, and `k_H` is the same
  quantity for the subgroup `H`.
* Finiteness of `k_G`: this is what the source derives from Louder's theorem (finite length of
  chains of proper epimorphisms of limit groups starting at a given finitely generated free
  group). Louder's theorem is not available in Mathlib, so it enters as the hypothesis
  `BddAbove (retractChainLengths (⊤ : Subgroup G))`. Finiteness of `k_H` is not assumed.

The statement: for a limit group `G` whose retraction chain lengths are bounded (Louder) and a
proper retract `H` of `G` (a proper subgroup `H` with a homomorphism `r : G →* H` fixing `H`
pointwise), `k_H < k_G`.
-/

namespace OMA.S_mo_448440

/-- A limit group: finitely generated, and for every finite subset `S` there is a homomorphism
to a free group of finite rank that is injective on `S`. -/
def IsLimitGroup (G : Type) [Group G] : Prop :=
  Group.FG G ∧ ∀ S : Finset G, ∃ n : ℕ, ∃ f : G →* FreeGroup (Fin n), Set.InjOn f (S : Set G)

/-- `K` is a proper retract of `L` (both subgroups of the ambient group `G`): `K < L` and there
is a homomorphism `r : L →* K` fixing every element of `K`. -/
def IsProperRetract {G : Type} [Group G] (K L : Subgroup G) : Prop :=
  ∃ h : K < L, ∃ r : L →* K, ∀ x : K, r (Subgroup.inclusion h.le x) = x

/-- The lengths `k ≥ 1` of sequences `start = L_1 > L_2 > ⋯ > L_k` of subgroups in which each
`L_{i+1}` is a proper retract of `L_i` (here `L_{i+1}` is `L i`, indices from `0`). -/
def retractChainLengths {G : Type} [Group G] (start : Subgroup G) : Set ℕ :=
  {k | 1 ≤ k ∧ ∃ L : ℕ → Subgroup G, L 0 = start ∧
    ∀ i, i + 1 < k → IsProperRetract (L (i + 1)) (L i)}

/-- `k_start`: the largest length of a sequence of proper retractions starting at `start`. -/
noncomputable def retractChainLength {G : Type} [Group G] (start : Subgroup G) : ℕ :=
  sSup (retractChainLengths start)

/-- If `H` is a proper retract of a limit group `G` (whose retraction chain lengths are bounded,
by Louder's theorem), then `k_H < k_G`. -/
theorem main : ∀ (G : Type) [Group G], IsLimitGroup G →
    BddAbove (retractChainLengths (⊤ : Subgroup G)) →
    ∀ (H : Subgroup G), H < ⊤ → ∀ (r : G →* H), (∀ h : H, r h = h) →
      retractChainLength H < retractChainLength (⊤ : Subgroup G) := by
  sorry

end OMA.S_mo_448440
