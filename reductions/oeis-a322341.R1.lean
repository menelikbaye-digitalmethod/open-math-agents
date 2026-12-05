import OMAStatements.S_oeis_a322341

-- Reduction oeis-a322341.R1 of A322341: The number of digits used in the sequence up to a(n) [a(n) included] is a multiple of a(n). The sequence starts with a(1) = 1 and
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A322341: the permutation property from residue hitting

Write `S n = ((pre n).map ndig).sum` for the number of digits used by `a(1), ..., a(n)`. The
greedy rule takes the least unused `m > 0` with `m ∣ S n + ndig m`.

Proved below (`next_eq`, greedy capture): if every `x` with `0 < x < m` is already a term, `m` is
not, and `m ∣ S n + ndig m`, then `a(n + 1) = m`. So the least missing number is taken at the first
time the digit total reaches the class `-ndig m` modulo `m`. With `H1` this gives, by induction on
`m`, that every positive integer is a term (`covers`). That is the surjectivity part of the
permutation claim.

* `H1` (residue hitting, the dynamical core): for every `m ≥ 1`, `S n ≡ -ndig m (mod m)` for
  infinitely many `n`.
* `H2` (well-definedness): every term is a positive integer not used before, that is `a` maps
  `{n ≥ 1}` into `{m ≥ 1}` injectively. A valid candidate always exists:
  `m = S + ndig (S + ndig S)` satisfies `m = S + ndig m`. It is new because every earlier term `x`
  divides `S' + ndig x` for an earlier total `S' < S`, so `x - ndig x ≤ S' < S`.

Numerically (2·10^6 terms) the five numbers missing after 20000 terms (2550, 2625, 3365, 3385,
3399) all appear by `n = 25374`. The least missing number stalls at 13392 for `10^5 ≲ n < 391998`
and is 253799 at `n = 2·10^6`. The residues of `S n` are far from uniform; for example
`S n` is odd for only 1.4% of `n ∈ [2·10^5, 4·10^5]`. This is why `H1` is the open part.
-/

namespace OMA.R_oeis_a322341_R1

open OMA.S_oeis_a322341

/-- Residue hitting: for every `m ≥ 1` and every `N` there is `n ≥ N` such that `m` divides the
number of digits of `a(1), ..., a(n)` plus the number of digits of `m`. -/
def H1 : Prop :=
  ∀ m N : ℕ, 0 < m → ∃ n, N ≤ n ∧ m ∣ ((pre n).map ndig).sum + ndig m

/-- Well-definedness: every term `a(n)` (`n ≥ 1`) is positive, and the terms are pairwise
distinct. -/
def H2 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

/-- `a(n + 1)` is the greedy choice after `a(1), ..., a(n)`. -/
lemma a_succ (n : ℕ) : a (n + 1) = next (pre n) := by
  simp only [a, pre]
  exact List.getLastD_concat

lemma mem_pre_succ {x n : ℕ} : x ∈ pre (n + 1) ↔ x ∈ pre n ∨ x = next (pre n) := by
  simp [pre]

lemma mem_pre_mono {x t t' : ℕ} (h : t ≤ t') (hx : x ∈ pre t) : x ∈ pre t' := by
  induction h with
  | refl => exact hx
  | step _ ih => exact mem_pre_succ.2 (Or.inl ih)

/-- Every element of `pre n` is a term `a(t)` with `1 ≤ t ≤ n`. -/
lemma exists_index_of_mem {x : ℕ} : ∀ {n : ℕ}, x ∈ pre n → ∃ t, 1 ≤ t ∧ t ≤ n ∧ a t = x
  | 0, hx => by simp [pre] at hx
  | n + 1, hx => by
    rcases mem_pre_succ.1 hx with h | h
    · obtain ⟨t, ht1, htn, hat⟩ := exists_index_of_mem h
      exact ⟨t, ht1, by omega, hat⟩
    · exact ⟨n + 1, by omega, le_rfl, by rw [a_succ, h]⟩

/-- Greedy capture: once every `x` with `0 < x < m` has been used, `m` is taken as soon as it is
a valid choice. -/
lemma next_eq {n m : ℕ} (hm : 0 < m) (hnot : m ∉ pre n)
    (hdiv : m ∣ ((pre n).map ndig).sum + ndig m)
    (hsmall : ∀ x, 0 < x → x < m → x ∈ pre n) : next (pre n) = m := by
  unfold next
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨hm, hnot, hdiv⟩
  · apply le_csInf
    · exact ⟨m, hm, hnot, hdiv⟩
    · rintro x ⟨hx0, hxn, -⟩
      by_contra hlt
      exact hxn (hsmall x hx0 (Nat.lt_of_not_le hlt))

/-- With `H1`, for every `m` some prefix `pre N` contains all of `1, ..., m - 1`. -/
lemma covers (h1 : H1) : ∀ m : ℕ, ∃ N, ∀ x, 0 < x → x < m → x ∈ pre N := by
  intro m
  induction m with
  | zero => exact ⟨0, fun x _ hlt => absurd hlt (Nat.not_lt_zero x)⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · exact ⟨0, fun x hx hlt => by omega⟩
    · obtain ⟨n, hNn, hdiv⟩ := h1 m N hm0
      have hsmall : ∀ x, 0 < x → x < m → x ∈ pre n :=
        fun x hx hlt => mem_pre_mono hNn (hN x hx hlt)
      by_cases hmem : m ∈ pre n
      · refine ⟨n, fun x hx hlt => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
        · exact hsmall x hx h
        · rw [h]
          exact hmem
      · have hnext : next (pre n) = m := next_eq hm0 hmem hdiv hsmall
        refine ⟨n + 1, fun x hx hlt => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
        · exact mem_pre_succ.2 (Or.inl (hsmall x hx h))
        · exact mem_pre_succ.2 (Or.inr (h.trans hnext.symm))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322341.main := by
  intro h1 h2
  refine Set.BijOn.mk h2.1 h2.2 ?_
  intro m hm
  have hm0 : 0 < m := hm
  obtain ⟨N, hN⟩ := covers h1 (m + 1)
  obtain ⟨t, ht1, -, hat⟩ := exists_index_of_mem (hN m hm0 (Nat.lt_succ_self m))
  exact ⟨t, ht1, hat⟩

end OMA.R_oeis_a322341_R1
