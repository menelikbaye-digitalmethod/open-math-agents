import Mathlib

/-!
# Normal subgroups of prosupersolvable groups

Source: https://mathoverflow.net/questions/393598
Credit: @lucataco

The question recalls that a finite supersolvable group has normal subgroups of every
order p^t (p^t dividing the order), where p is the biggest prime dividing the group order,
and asks for the profinite analogue: let G be a prosupersolvable group such that only
finitely many primes divide |G|, and let p be the biggest among them. Write |G| = s p^m,
where s is a supernatural number and p does not divide s. Does G have normal closed
subgroups of index s p^k for 0 ≤ k ≤ m?

Status on the page: no answer and no comments.

Conventions used in `main`.
* A profinite group is a compact, Hausdorff, totally disconnected topological group.
* A finite group is supersolvable when it has a chain of subgroups 1 = S_0 ≤ ... ≤ S_n = H,
  each normal in H, with every factor S_(i+1)/S_i cyclic (written elementwise: there is a
  g in S_(i+1) whose powers meet every coset of S_i in S_(i+1)). `IsProsupersolvable G`
  says that every quotient of G by an open normal subgroup is supersolvable, i.e. G is an
  inverse limit of finite supersolvable groups.
* Supernatural orders and indices are recorded prime by prime. For a subgroup H and a
  prime q, `indexExp H q` is the supremum, in ℕ∞, over open normal subgroups U of the
  exponent of q in the finite index [G : H U]; this is the q-exponent of the supernatural
  index [G : H] = lcm over U of [G : H U]. For H = 1 it is the q-exponent of |G|. So m is
  `indexExp ⊥ p` (possibly ⊤ = infinity), and s is recorded by the values `indexExp ⊥ q`
  for primes q different from p.
* `main` assumes that only finitely many primes have nonzero exponent in |G|, that p is
  one of them, and that every such prime is at most p. For every k in ℕ∞ with k ≤ m it
  asks for a closed normal subgroup N whose index has p-exponent k and q-exponent equal
  to that of |G| for every prime q different from p, i.e. index s p^k.

The last line of the question (whether this extends to arbitrary prosupersolvable groups,
without the finiteness assumption on the primes) is not stated here.
-/

universe u

namespace OMA.S_mo_393598

/-- A group `H` is supersolvable if it has a chain of subgroups from `⊥` to `⊤`, each normal
in `H`, with cyclic successive factors. -/
def IsSupersolvable (H : Type u) [Group H] : Prop :=
  ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup H),
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧ (∀ i, (S i).Normal) ∧
    ∀ i : Fin n, S i.castSucc ≤ S i.succ ∧
      ∃ g ∈ S i.succ, ∀ x ∈ S i.succ, ∃ k : ℤ, x * (g ^ k)⁻¹ ∈ S i.castSucc

/-- Every finite continuous quotient (by an open normal subgroup) is supersolvable. -/
def IsProsupersolvable (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : OpenNormalSubgroup G, IsSupersolvable (G ⧸ (U : Subgroup G))

/-- The exponent of the prime `q` in the supernatural index `[G : H]`, namely the supremum
over open normal subgroups `U` of the exponent of `q` in the finite index `[G : H U]`. -/
noncomputable def indexExp {G : Type u} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (q : ℕ) : ℕ∞ :=
  ⨆ U : OpenNormalSubgroup G, (((H ⊔ (U : Subgroup G)).index.factorization q : ℕ) : ℕ∞)

theorem main :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
      IsProsupersolvable G →
      {q : ℕ | q.Prime ∧ indexExp (⊥ : Subgroup G) q ≠ 0}.Finite →
      ∀ p : ℕ, p.Prime → indexExp (⊥ : Subgroup G) p ≠ 0 →
      (∀ q : ℕ, q.Prime → indexExp (⊥ : Subgroup G) q ≠ 0 → q ≤ p) →
      ∀ k : ℕ∞, k ≤ indexExp (⊥ : Subgroup G) p →
      ∃ N : Subgroup G, IsClosed (N : Set G) ∧ N.Normal ∧
        indexExp N p = k ∧
        ∀ q : ℕ, q.Prime → q ≠ p → indexExp N q = indexExp (⊥ : Subgroup G) q := by
  sorry

end OMA.S_mo_393598
