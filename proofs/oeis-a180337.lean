import OMAStatements.S_oeis_a180337
import Mathlib

/-!
# A180337: the numbers that are not `1 + p₁ + p₁p₂ + ⋯` are exactly the 16 listed ones

Write `E` for the listed set. Its structure: `P = {2, 5, 11, 23, 47}` is a Cunningham chain
(`p ↦ 2p + 1`), and `E = {2} ∪ {q * r + 1 : q ≤ r in P}`.

Proof.
* `n` is a value of `f` on a list of primes (`Rep n`) iff `n = 1`, or `n ≥ 2` and some prime
  `p ∣ n - 1` has `Rep ((n - 1) / p)` (`rep_iff`).
* By strong induction, `¬ Rep n ↔ n ∈ E` for `n ≥ 1` reduces to the statement `Q` about
  `m = n - 1 ≥ 1`: every quotient `m / p` (`p` a prime factor of `m`) lies in `E` iff `m + 1 ∈ E`.
* For `Q`, take `p = minFac m`. Then `m = p * e` with `e = m / p ∈ E`, and `p ≤ minFac e`,
  since every prime factor of `e` divides `m`. This leaves 46 candidates `m`, each settled by
  a kernel computation of its prime factors. Conversely, each `m` with `m + 1 ∈ E` is `1` or a
  product of two primes from `P`, again checked by the kernel.
-/

namespace OMA.P180337

open OMA.S_oeis_a180337

/-- The listed exceptional set, as a `Finset`. -/
def E : Finset ℕ := {2, 5, 11, 23, 26, 47, 56, 95, 116, 122, 236, 254, 518, 530, 1082, 2210}

/-- `n` is `1 + p₁ + p₁p₂ + ⋯` for some list of primes. -/
def Rep (n : ℕ) : Prop := ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ f l = n

lemma rep_one : Rep 1 := ⟨[], by simp, rfl⟩

lemma rep_iff {n : ℕ} (hn : 2 ≤ n) :
    Rep n ↔ ∃ p, p.Prime ∧ p ∣ n - 1 ∧ Rep ((n - 1) / p) := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    cases l with
    | nil => simp [f] at hn
    | cons p l =>
      have hp : p.Prime := hl p (by simp)
      have h1 : f (p :: l) - 1 = p * f l := by simp [f]
      refine ⟨p, hp, ⟨f l, h1⟩, l, fun q hq => hl q (by simp [hq]), ?_⟩
      rw [h1, Nat.mul_div_cancel_left _ hp.pos]
  · rintro ⟨p, hp, ⟨k, hk⟩, l, hl, hfl⟩
    refine ⟨p :: l, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hp
      · exact hl q hq
    · rw [hk, Nat.mul_div_cancel_left _ hp.pos] at hfl
      simp only [f, hfl]
      omega

/-- The hypothesis of `Q`, bounded so that the kernel can decide it for a given `m`. -/
lemma bounded {m : ℕ} (h : ∀ p, p.Prime → p ∣ m → m / p ∈ E) :
    ∀ p < m + 1, p ∣ m → p.Prime → m / p ∈ E :=
  fun p _ hd hp => h p hp hd

lemma unbounded {m : ℕ} (hm : 0 < m) (H : ∀ p < m + 1, p ∣ m → p.Prime → m / p ∈ E) :
    ∀ p, p.Prime → p ∣ m → m / p ∈ E :=
  fun p hp hd => H p (Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)) hd hp

set_option maxRecDepth 100000 in
lemma Q {m : ℕ} (hm : 1 ≤ m) : (∀ p, p.Prime → p ∣ m → m / p ∈ E) ↔ m + 1 ∈ E := by
  constructor
  · intro h
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
    · decide
    obtain ⟨p, hpdef⟩ : ∃ p, p = m.minFac := ⟨_, rfl⟩
    have hp : p.Prime := hpdef ▸ Nat.minFac_prime (by omega)
    have hpm : p ∣ m := hpdef ▸ Nat.minFac_dvd m
    have he : m / p ∈ E := h p hp hpm
    have hme : m = p * (m / p) := (Nat.mul_div_cancel' hpm).symm
    have he2 : 2 ≤ m / p := by
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
      omega
    have hle : p ≤ (m / p).minFac := by
      have := Nat.minFac_le_of_dvd (Nat.minFac_prime (show m / p ≠ 1 by omega)).two_le
        ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hpm))
      rwa [← hpdef] at this
    have hb := bounded h
    clear hpdef h h2 hpm
    generalize m / p = e at he hme hle he2
    subst hme
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    norm_num at hle <;>
    interval_cases p <;>
    first
    | (norm_num at hp; done)
    | (revert hb; decide +kernel)
  · intro h
    apply unbounded (by omega)
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    obtain rfl : m = _ := Nat.add_right_cancel h <;>
    decide +kernel

lemma key : ∀ n, 0 < n → (¬ Rep n ↔ n ∈ E) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · simp only [rep_one, not_true_eq_false, false_iff]
      decide
    rw [rep_iff h2]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← Q (by omega)]
    push Not
    have hlt : ∀ p, p.Prime → p ∣ m → m / p < m + 1 ∧ 0 < m / p := fun p hp hd =>
      ⟨Nat.lt_succ_of_le (Nat.div_le_self m p),
        Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos⟩
    constructor
    · intro H p hp hd
      exact (ih (m / p) (hlt p hp hd).1 (hlt p hp hd).2).1 (H p hp hd)
    · intro H p hp hd
      exact (ih (m / p) (hlt p hp hd).1 (hlt p hp hd).2).2 (H p hp hd)

theorem main' :
    {n : ℕ | 0 < n ∧ ¬ ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ f l = n} =
      ({2, 5, 11, 23, 26, 47, 56, 95, 116, 122, 236, 254, 518, 530, 1082, 2210} : Set ℕ) := by
  ext n
  have hE : n ∈ ({2, 5, 11, 23, 26, 47, 56, 95, 116, 122, 236, 254, 518, 530, 1082, 2210} :
      Set ℕ) ↔ n ∈ E := by
    simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hE]
  show (0 < n ∧ _) ↔ _
  constructor
  · rintro ⟨hn, h⟩
    exact (key n hn).1 h
  · intro h
    have hn : 0 < n := by
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at h
      omega
    exact ⟨hn, (key n hn).2 h⟩

end OMA.P180337

theorem OMA.solution : type_of% @OMA.S_oeis_a180337.main := OMA.P180337.main'
