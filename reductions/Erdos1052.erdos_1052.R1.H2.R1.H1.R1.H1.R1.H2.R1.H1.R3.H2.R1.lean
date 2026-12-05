import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3

/-!
# Three or more roots: close ten residue classes of the exponent

Let `F = {7,17,67,83,331,661}`. Suppose a prime `r > 3` divides `2^a+1`. Then `r`
is a root, so `r ∈ Q`. The closure runs `a+1 ≥ 1` rounds, so every prime greater
than three that divides `r+1` is also in `Q`. Each of the two cases below therefore
contradicts `Disjoint Q F`:

* `r ∈ F` itself;
* some prime of `F` divides `r+1`.

When `2` has order `2t` modulo `r`, the prime `r` divides `2^a+1` exactly when
`a ≡ t (mod 2t)`. This closes the following whole arithmetic progressions:

| class of `a` | prime `r ∣ 2^a+1` | contradiction |
|---|---|---|
| `4 mod 8` | `17` | `17 ∈ F` |
| `33 mod 66` | `67` | `67 ∈ F` |
| `41 mod 82` | `83` | `83 ∈ F` |
| `15 mod 30` | `331` | `331 ∈ F` |
| `6 mod 12` | `13` | `7 ∣ 14` |
| `10 mod 20` | `41` | `7 ∣ 42` |
| `24 mod 48` | `97` | `7 ∣ 98` |
| `25 mod 50` | `251` | `7 ∣ 252` |
| `36 mod 72` | `433` | `7 ∣ 434` |
| `50 mod 100` | `101` | `17 ∣ 102` |

Modulo their lcm `1623600` these ten classes cover `539115` residues, about a third
of all exponents. The split is not empty: `a = 30, 36, 42` lie in closed classes and
have at least three roots. For example, `2^36+1 = 17·241·433·38737`.

* `H1`, `H2`: the order facts, each a finite computation of `2^n mod r`.
* `H3`: the step itself, required only for `a` outside the ten classes.

The bound `A` passes through unchanged.

The balance-equation API is by adammcarter and Dugongue. The root closure comes
from the parent reduction by drdedge.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1

open Finset Function

/-- Orders of 2 at the forbidden primes 17, 67, 83 and 331. -/
def H1 : Prop :=
  ∀ a : ℕ,
    (a % 8 = 4 → 17 ∣ 2^a+1) ∧ (a % 66 = 33 → 67 ∣ 2^a+1) ∧
    (a % 82 = 41 → 83 ∣ 2^a+1) ∧ (a % 30 = 15 → 331 ∣ 2^a+1)

/-- Orders of 2 at six primes `r` for which `r+1` has a factor 7 or 17. -/
def H2 : Prop :=
  ∀ a : ℕ,
    (a % 12 = 6 → 13 ∣ 2^a+1) ∧ (a % 20 = 10 → 41 ∣ 2^a+1) ∧
    (a % 48 = 24 → 97 ∣ 2^a+1) ∧ (a % 50 = 25 → 251 ∣ 2^a+1) ∧
    (a % 72 = 36 → 433 ∣ 2^a+1) ∧ (a % 100 = 50 → 101 ∣ 2^a+1)

/-- The step, required only outside the ten closed residue classes. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ,
    ¬ (a % 8 = 4 ∨ a % 12 = 6 ∨ a % 20 = 10 ∨ a % 30 = 15 ∨ a % 48 = 24 ∨
       a % 50 = 25 ∨ a % 66 = 33 ∨ a % 72 = 36 ∨ a % 82 = 41 ∨ a % 100 = 50) →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    3 ≤ roots.card →
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion
      (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    a ≤ A

lemma sub_iterate (f : Finset ℕ → Finset ℕ) (hf : ∀ s, s ⊆ f s) :
    ∀ n s, s ⊆ f^[n] s := by
  intro n
  induction n with
  | zero => intro s; exact le_rfl
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply']
    exact (ih s).trans (hf _)

/-- A root divides `2^a+1`, and its large prime factors of `r+1` lie in the closure. -/
lemma mem_closure {a r q : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ 2^a+1)
    (hq : q = r ∨ (q.Prime ∧ 3 < q ∧ q ∣ r+1)) :
    q ∈ (fun s : Finset ℕ => s ∪ s.biUnion
      (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1]
      ((2^a+1).primeFactors.filter (3 < ·)) := by
  set step := fun s : Finset ℕ => s ∪ s.biUnion
      (fun p => (p+1).primeFactors.filter (3 < ·)) with hstep
  have hsub := sub_iterate step (fun s => Finset.subset_union_left)
  have hroot : r ∈ (2^a+1).primeFactors.filter (3 < ·) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hd, by positivity⟩, hr3⟩
  rcases hq with rfl | ⟨hqp, hq3, hqd⟩
  · exact hsub (a+1) _ hroot
  · rw [Function.iterate_succ_apply']
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨r, hsub a _ hroot, ?_⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩, hq3⟩

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  rintro h1 h2 ⟨A, h3⟩
  refine ⟨A, ?_⟩
  intro a roots hcard Q hdisj hbal
  by_cases hc : (a % 8 = 4 ∨ a % 12 = 6 ∨ a % 20 = 10 ∨ a % 30 = 15 ∨ a % 48 = 24 ∨
       a % 50 = 25 ∨ a % 66 = 33 ∨ a % 72 = 36 ∨ a % 82 = 41 ∨ a % 100 = 50)
  · exfalso
    have bad : ∀ r q : ℕ, r.Prime → 3 < r → r ∣ 2^a+1 →
        (q = r ∨ (q.Prime ∧ 3 < q ∧ q ∣ r+1)) →
        q ∈ ({7,17,67,83,331,661} : Finset ℕ) → False := by
      intro r q hr hr3 hd hq hF
      exact Finset.disjoint_left.mp hdisj (mem_closure hr hr3 hd hq) hF
    obtain ⟨c17, c67, c83, c331⟩ := h1 a
    obtain ⟨c13, c41, c97, c251, c433, c101⟩ := h2 a
    rcases hc with h | h | h | h | h | h | h | h | h | h
    · exact bad 17 17 (by norm_num) (by norm_num) (c17 h) (Or.inl rfl) (by simp)
    · exact bad 13 7 (by norm_num) (by norm_num) (c13 h)
        (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by simp)
    · exact bad 41 7 (by norm_num) (by norm_num) (c41 h)
        (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by simp)
    · exact bad 331 331 (by norm_num) (by norm_num) (c331 h) (Or.inl rfl) (by simp)
    · exact bad 97 7 (by norm_num) (by norm_num) (c97 h)
        (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by simp)
    · exact bad 251 7 (by norm_num) (by norm_num) (c251 h)
        (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by simp)
    · exact bad 67 67 (by norm_num) (by norm_num) (c67 h) (Or.inl rfl) (by simp)
    · exact bad 433 7 (by norm_num) (by norm_num) (c433 h)
        (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by simp)
    · exact bad 83 83 (by norm_num) (by norm_num) (c83 h) (Or.inl rfl) (by simp)
    · exact bad 101 17 (by norm_num) (by norm_num) (c101 h)
        (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by simp)
  · exact h3 a hc hcard hdisj hbal

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1
