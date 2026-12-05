import OMAStatements.S_oeis_a266121

-- Reduction oeis-a266121.R1 of A266121: Lexicographically first injection of natural numbers beginning with a(1)=1 such that 1+(a(n)*a(n+1)) is a fibbinary number (A00371
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A266121: well-definedness of the greedy sequence, and surjectivity

Each new term is the least unused `k > 0` with `1 + k * (previous term)` fibbinary, taken as an
`sInf`. That `sInf` could return the junk value `0` if no admissible `k` existed.

* `H1` (provable): for every `r ≥ 1` there are arbitrarily large `k` with `1 + k r` fibbinary.
  Write `r = 2 ^ s u` with `u` odd, and take
  `1 + k r = 1 + ∑_{j < u} 2 ^ (M + 2 j φ(u))` with `M ≥ max s 2` large. The bits are spaced by at
  least `2`. The sum is `2 ^ M` times `u` terms each `≡ 1 (mod u)`, so it is divisible by both
  `u` and `2 ^ s`.
* `H2` (open core, the OEIS conjecture): every `m ≥ 1` occurs.

`main`: by induction every prefix `terms k` is duplicate-free with positive entries. `H1` gives an
admissible `k` above the sum of the prefix, so the candidate set is nonempty and `Nat.sInf_mem`
applies. Positivity and injectivity of `a` follow, and surjectivity is `H2`.
-/

namespace OMA.R_oeis_a266121_R1

open OMA.S_oeis_a266121

/-- Provable: arbitrarily large admissible multipliers exist for every positive term. -/
def H1 : Prop := ∀ r : ℕ, 0 < r → ∀ N : ℕ, ∃ k : ℕ, N < k ∧ Fibbinary (1 + k * r)

/-- Open: every positive integer occurs. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

/-- Every prefix is duplicate-free with positive entries. -/
theorem terms_inv (h1 : H1) (k : ℕ) : (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨hnd, hpos⟩ := ih
    have hhead : 0 < (terms k).headD 0 := by
      cases h : terms k with
      | nil =>
        have := terms_length k
        rw [h] at this
        simp at this
      | cons x xs =>
        simp only [List.headD_cons]
        exact hpos x (by rw [h]; exact List.mem_cons_self)
    obtain ⟨m, hm, hfib⟩ := h1 _ hhead (terms k).sum
    have hne : ({j : ℕ | 0 < j ∧ j ∉ terms k ∧ Fibbinary (1 + j * (terms k).headD 0)} : Set ℕ).Nonempty := by
      refine ⟨m, by omega, fun hmem => ?_, hfib⟩
      have := List.le_sum_of_mem hmem
      omega
    have hmem : next (terms k) ∈
        ({j : ℕ | 0 < j ∧ j ∉ terms k ∧ Fibbinary (1 + j * (terms k).headD 0)} : Set ℕ) :=
      Nat.sInf_mem hne
    show (next (terms k) :: terms k).Nodup ∧ ∀ x ∈ next (terms k) :: terms k, 0 < x
    refine ⟨List.nodup_cons.mpr ⟨hmem.2.1, hnd⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hmem.1
    · exact hpos x hx

/-- Later prefixes extend earlier ones. -/
theorem terms_rev_getD {k m : ℕ} (hkm : k ≤ m) {i : ℕ} (hi : i < k + 1) :
    (terms m).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hlen : i < (terms m).reverse.length := by rw [List.length_reverse, terms_length]; omega
    show (next (terms m) :: terms m).reverse.getD i 0 = _
    rw [List.reverse_cons, List.getD_append _ _ _ _ hlen, ih]

theorem a_eq {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    a n = (terms N).reverse.getD (n - 1) 0 :=
  (terms_rev_getD hnN (by omega)).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266121.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    have hlen : n - 1 < (terms n).reverse.length := by
      rw [List.length_reverse, terms_length]; omega
    rw [a_eq hn le_rfl, List.getD_eq_getElem _ _ hlen]
    exact (terms_inv h1 n).2 _ (List.mem_reverse.mp (List.getElem_mem hlen))
  · intro i hi j hj hij
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    have hlen : ∀ t, t ≤ i + j → t - 1 < (terms (i + j)).reverse.length := by
      intro t ht
      rw [List.length_reverse, terms_length]; omega
    rw [a_eq hi (by omega : i ≤ i + j), a_eq hj (by omega : j ≤ i + j),
      List.getD_eq_getElem _ _ (hlen i (by omega)),
      List.getD_eq_getElem _ _ (hlen j (by omega))] at hij
    have hnd : (terms (i + j)).reverse.Nodup := List.nodup_reverse.mpr (terms_inv h1 _).1
    have := (hnd.getElem_inj_iff).mp hij
    omega
  · intro m hm
    obtain ⟨n, hn, h⟩ := h2 m hm
    exact ⟨n, hn, h⟩

end OMA.R_oeis_a266121_R1
