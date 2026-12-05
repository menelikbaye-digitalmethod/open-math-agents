import OMAReductions.R_oeis_a000009_R3

/-!
# Reduction oeis-a000009.R3.H1.R1 of step `oeis-a000009.R3.H1`

Credit: @cappuch

Step `oeis-a000009.R3.H1` is the exact missing object of conjunct (a) of
`OMA.S_oeis_a000009.main`: an infinite strictly increasing chain of strict-partition
values, at most doubling, pairwise non-dividing, and incomparable with the 44-term seed
antichain of R3.

Every *finite* piece of conjunct (a) is already proved inside R3 (`H1_le`, `seed_exists`,
`testBit_of_mask`, `testBit_foldr`, `chain_width`, `chain_cover`, `extend_cover`,
`tail_from_coverage`), so this split isolates only the infinite object.  The split works
with one notion:

  a strict-partition value `a` (i.e. `a = q m`, `q = strictPartitionCount`) is *clean* if
  no strict-partition value `s ≥ 18` with `2 * s ≤ a` divides `a`.

Two elementary observations carry the whole glue:

* **clean values are automatically a divisibility antichain.**  If `a, b` are clean,
  `a ≥ 18` and `a ∣ b` with `b > a`, then `2 * a ≤ b`, so `a` is a forbidden divisor of
  `b` and `b` is not clean.  So no computation is needed for the pairwise non-dividing
  clause: it follows from cleanliness with `s = a` itself.
* **clean values are incomparable with R3's 44-term seed.**  Every seed entry `x` is a
  strict-partition value with `18 ≤ x ≤ 189586`, and every chain element is `≥ 379172 =
  2 * 189586`, so `¬ a ∣ x` (size) and `¬ x ∣ a` (cleanliness, with `s = x`).

So the two hypotheses are exactly

* `H1` — a *finite*, kernel-checkable seed: one clean strict-partition value in
  `[379172, 997200]` (e.g. `q 102 = 525016`), so that the chain starts below R3's bound;
* `H2` — the *infinite* supply: above `379172` every `x` has a clean strict-partition
  value in `(x, 2x]`.

`H2` is the genuine mathematical content (values above `379172` are `q n` for `n ≥ 103`,
where `q n` grows; it is verified exhaustively for all `n ≤ 1600`, i.e. all values up to
`2.4 * 10 ^ 28`, and holds there with room to spare).  `H1` is a single kernel
computation.  Given them, `main` builds the chain by recursion and proves every field of
`R3.H1` — no further input.
-/

namespace OMA.R_oeis_a000009_R3_H1_R1

open OMA.S_oeis_a000009

/-- A clean strict-partition value exists in `[379172, 997200]` (witness: `q 102 = 525016`,
which is divisible by no `q`-value `s ≥ 18` with `2 * s ≤ 525016`). -/
def H1 : Prop :=
  ∃ a : ℕ,
    (∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m) ∧
      (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s → 2 * s ≤ a → ¬ s ∣ a) ∧
      379172 ≤ a ∧ a ≤ 997200

/-- Supply of clean strict-partition values: every `x ≥ 379172` has one in `(x, 2 * x]`. -/
def H2 : Prop :=
  ∀ x : ℕ, 379172 ≤ x →
    ∃ a : ℕ,
      (∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m) ∧
        (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s → 2 * s ≤ a → ¬ s ∣ a) ∧
        x < a ∧ a ≤ 2 * x

/-! ## Glue

The chain is `a 0` = the `H1` seed and `a (i + 1)` = the `H2` successor of `a i`.  Since
every `a i ≥ 379172 > 0`, the strict increase gives injectivity, and cleanliness gives
both the pairing non-divisibility and the incomparability with R3's seed. -/

theorem main : H1 → H2 → OMA.R_oeis_a000009_R3.H1 := by
  intro h1 h2
  classical
  obtain ⟨a₀, hq₀, hcl₀, hge₀, hle₀⟩ := h1
  -- the successor operation
  let nxt : ℕ → ℕ := fun x => if h : 379172 ≤ x then (h2 x h).choose else a₀
  -- specification of the successor for every admissible `x`
  have hspec : ∀ x : ℕ, 379172 ≤ x →
      (∃ m : ℕ, 0 < m ∧ nxt x = strictPartitionCount m) ∧
      (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s →
        2 * s ≤ nxt x → ¬ s ∣ nxt x) ∧
      x < nxt x ∧ nxt x ≤ 2 * x := by
    intro x hx
    have h := (h2 x hx).choose_spec
    have hnxt : nxt x = (h2 x hx).choose := by
      simp only [nxt, dif_pos hx]
    rw [hnxt]
    exact h
  let a : ℕ → ℕ := fun i => Nat.rec (motive := fun _ => ℕ) a₀ (fun _ x => nxt x) i
  have ha₀ : a 0 = a₀ := rfl
  have ha : ∀ i, a (i + 1) = nxt (a i) := fun i => rfl
  have hge : ∀ i, 379172 ≤ a i := by
    intro i
    induction i with
    | zero => rw [ha₀]; exact hge₀
    | succ i ih =>
      rw [ha]
      exact le_trans ih (le_of_lt (hspec (a i) ih).2.2.1)
  have hq : ∀ i, ∃ m : ℕ, 0 < m ∧ a i = strictPartitionCount m := by
    intro i
    induction i with
    | zero => rw [ha₀]; exact hq₀
    | succ i ih => rw [ha]; exact (hspec (a i) (hge i)).1
  have hcl : ∀ i, ∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s →
      2 * s ≤ a i → ¬ s ∣ a i := by
    intro i
    induction i with
    | zero => rw [ha₀]; exact hcl₀
    | succ i ih => rw [ha]; exact (hspec (a i) (hge i)).2.1
  have hlt : ∀ i, a i < a (i + 1) := by
    intro i
    rw [ha]
    exact (hspec (a i) (hge i)).2.2.1
  have hmono : StrictMono a := strictMono_nat_of_lt_succ hlt
  have hdbl : ∀ i, a (i + 1) ≤ 2 * a i := by
    intro i
    rw [ha]
    exact (hspec (a i) (hge i)).2.2.2
  -- pairwise non-dividing: cleanliness of `a j` applied to the divisor `s = a i`
  have hanti : ∀ i j, i ≠ j → ¬ a i ∣ a j := by
    intro i j hij hdvd
    rcases Nat.lt_or_gt_of_ne hij with hlt' | hgt'
    · have h2i : 2 * a i ≤ a j := by
        obtain ⟨k, hk⟩ := hdvd
        have hk2 : 2 ≤ k := by
          rcases k with _ | _ | k
          · have := hge j
            rw [hk, Nat.mul_zero] at this
            omega
          · have := hmono hlt'
            rw [hk, Nat.mul_one] at this
            omega
          · omega
        have hmul : 2 * a i ≤ k * a i := Nat.mul_le_mul_right (a i) hk2
        calc 2 * a i ≤ k * a i := hmul
          _ = a i * k := Nat.mul_comm k (a i)
          _ = a j := hk.symm
      exact hcl j (a i) (hq i) (by have := hge i; omega) h2i hdvd
    · have haj : 379172 ≤ a j := hge j
      have hle := Nat.le_of_dvd (by omega) hdvd
      have := hmono hgt'
      omega
  -- incomparability with R3's 44-term seed
  obtain ⟨seed, hseedeq, _hnd, hqmem, _hanmod, _hmask⟩ := OMA.R_oeis_a000009_R3.seed_exists
  have hbnd : ∀ x ∈ seed, 18 ≤ x ∧ x ≤ 189586 := by
    rw [hseedeq]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  have hqseed : ∀ x ∈ seed, ∃ m : ℕ, 0 < m ∧ x = strictPartitionCount m := by
    intro x hx
    exact OMA.R_oeis_a000009_R3.mem_qList (N := 90) (hqmem x hx)
  refine ⟨a, hq, hmono, ?_, hdbl, hanti, ?_⟩
  · rw [ha₀]; exact hle₀
  intro x hx i
  have hx' : x ∈ seed := by rw [hseedeq]; exact hx
  obtain ⟨h18, h189⟩ := hbnd x hx'
  refine ⟨?_, ?_⟩
  · intro hdvd
    exact hcl i x (hqseed x hx') h18 (by have := hge i; omega) hdvd
  · intro hdvd
    have hai : 379172 ≤ a i := hge i
    have := Nat.le_of_dvd (by omega) hdvd
    omega

end OMA.R_oeis_a000009_R3_H1_R1
