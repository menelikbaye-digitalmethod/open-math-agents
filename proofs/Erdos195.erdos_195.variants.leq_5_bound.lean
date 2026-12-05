import FormalConjectures.ErdosProblems.«195»

/-! Geneson's theorem (arXiv:1803.06334): order the integers by shells of growing size, and by
bit-reversal inside each shell. Reused from the earlier proof in this repository: this construction
(Geneson's), an injective key `K : ℤ → ℕ` made of a power of two above the recursive bit reversal `r`
(with its bounds and parity comparison), the enumeration of `ℤ` through `Nat.Subtype.orderIsoOfNat` on
the range of the key, the monotonicity of the shell in the key, and the fact that no three-term
progression inside one shell is key-increasing.
Changed here: the sentinel bit sits inside `r` (`B`); one induction `A` covers both injectivity
(`c = a`) and progressions (`c = 2b - a`); shells `N` are bit lengths rounded up to a multiple of 5,
so the last term `5 t₁ - 4 t₀` lies at most one shell above `t₁`, contradicting
`N t₁ < N t₃ < N t₅` directly, with no case split on where the shell jumps (`C`). -/

open Nat

def r : ℕ → ℤ → ℕ
  | 0, _ => 1
  | k + 1, z => r k (z / 2) + if 2 ∣ z then 2 ^ k else 2 * 2 ^ k

lemma B (k) : ∀ z, 2 ^ k ≤ r k z ∧ r k z < 2 ^ (k + 1) := by
  induction k <;> grind [r]

lemma A : ∀ k a b c, r k a ≤ r k b → r k b ≤ r k c → (c = a ∨ c = 2 * b - a) →
    (a - b).natAbs < 2 ^ k → a = b
  | 0, _, _, _ => by omega
  | k + 1, a, b, c => by
    have := A k (a / 2) (b / 2) (c / 2)
    rintro _ _ (rfl | rfl) <;> grind [B, r]

def N (z : ℤ) := (2 * z).natAbs.size / 5 * 5 + 5

def K (z) := r (N z) z

lemma M {x y} (h : K x ≤ K y) : N x ≤ N y ∧ (2 * x).natAbs < 2 ^ N y := by
  have : N x < _ := (lt_size.2 ((B _ _).1.trans h)).trans_le (size_le.2 (B _ _).2)
  rw [← size_le]
  grind [N]

lemma L {x y z} (h : K x ≤ K y) (i : K y ≤ K z) : z = x ∨ z = 2 * y - x → N x < N z ∨ x = y := by
  grind [A, M h, M i, K]

lemma C (t : ℕ → ℤ) (h : ∀ i < 4, t (i + 2) = 2 * t (i + 1) - t i)
    (p : ∀ i < 5, K (t i) < K (t (i + 1))) : False := by
  have := @L (t 1) (t 2) (t 3)
  have := @L (t 3) (t 4) (t 5)
  have := @M (t 0) (t 1)
  have := @M (t 1) (t 1)
  have : _ ≤ N (t 1) + 4 := size_le.2 (by grind : (2 * t 5).natAbs < _)
  grind [N]

theorem OMA.solution : type_of% @Erdos195.erdos_195.variants.leq_5_bound :=
    csSup_le' fun k i => not_lt.1 fun _ => by
  let g := Equiv.ofInjective K fun x y h => by have := @L x y x; grind
  have := g.infinite_iff.1 inferInstance
  let f := (Subtype.orderIsoOfNat (.range K)).toEquiv.trans g.symm
  have ⟨l, ⟨a, d, h⟩, p⟩ := i f
  have := List.pairwise_iff_getElem.1 (p.map (S := (g · < g ·)) f (by simp [f]))
  exact C ((l.map f)[·]!) (fun i _ => by
    rcases h with h | h <;> rw [h] <;> (repeat rw [getElem!_pos]) <;> simp <;> grind)
    fun i _ => show g _ < g _ by grind [h.length]
