import OMAStatements.S_oeis_a193142
import Mathlib

/-!
# OEIS A193142: a(n) = prime(n+32) for n > 13

`S5 p` says that `p` is a prime which is a sum of five distinct positive squares.
We show that every odd `n ≥ 246` is a sum of five distinct positive squares, and that among the
primes below `199` exactly thirteen are. Counting then gives the claim.

## Every odd `n ≥ 246` is a sum of five distinct positive squares

* For `n < 480300` this is a verified computation: a subset-sum table kept as bit sets
  (`run B m` holds, for `k = 1..5`, the set of sums of `k` distinct squares from `1..m`,
  truncated below `B`), evaluated by the kernel with `decide +kernel`.
* For `n ≥ 480300` we use Lagrange's four-square theorem. If `N % 8 = 7` and
  `N = a² + b² + c² + d²`, then exactly one of the four is `2 mod 4` (call it `e`) and the other
  three are odd (lemma `s7`). We write `n = m² + c² N` for a suitable `m` and `c ∈ {1, 2, 4}`:
  - `n % 8 = 7`: `n = 132² + N`;
  - `n % 8 = 3`: `n = (66 t)² + N` with `t` odd and `N < (66 t)²`;
  - `n % 8 = 5`: `n = (99 t)² + 4 N` with `t ∈ {1, 3, 5, 7}`;
  - `n % 8 = 1`: `n = (3 t)² + 16 N` with `t` odd, `t < 32`.
  If the three odd numbers are distinct we are done by parity. If two of them coincide
  (`N = e² + 2 x² + y²`), we use the identity
  `m² + 2 X² = m'² + (X + s)² + (X - s)²` whenever `m² = m'² + 2 s²`; `m` was chosen so that
  `m²` has several such decompositions, and a pigeonhole argument (done by `omega`) finds one
  for which the five resulting numbers are distinct.
-/

namespace OMA.A193142

/-- `n` is a sum of five distinct positive squares. -/
def R5 (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card = 5 ∧ (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x ^ 2 = n

/-! ### The verified subset-sum table -/

/-- `n` is a sum of the squares of `k` distinct elements of `1..m`. -/
def Rep (k m n : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 m ∧ s.card = k ∧ ∑ x ∈ s, x ^ 2 = n

lemma Rep.mono {k m n : ℕ} (h : Rep k m n) : Rep k (m + 1) n := by
  obtain ⟨s, hs, hc, hsum⟩ := h
  exact ⟨s, hs.trans (Finset.Icc_subset_Icc_right (Nat.le_succ m)), hc, hsum⟩

lemma Rep.add {k m n : ℕ} (h : Rep k m n) : Rep (k + 1) (m + 1) (n + (m + 1) ^ 2) := by
  obtain ⟨s, hs, hc, hsum⟩ := h
  have hm : m + 1 ∉ s := fun hmem => by
    have := Finset.mem_Icc.1 (hs hmem)
    omega
  refine ⟨insert (m + 1) s, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    · have := Finset.mem_Icc.1 (hs hx)
      exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
  · rw [Finset.card_insert_of_notMem hm, hc]
  · rw [Finset.sum_insert hm, hsum]
    ring

lemma Rep.split {k m n : ℕ} (h : Rep (k + 1) (m + 1) n) :
    Rep (k + 1) m n ∨ ∃ j, n = j + (m + 1) ^ 2 ∧ Rep k m j := by
  obtain ⟨s, hs, hc, hsum⟩ := h
  by_cases hm : m + 1 ∈ s
  · right
    refine ⟨∑ x ∈ s.erase (m + 1), x ^ 2, ?_, s.erase (m + 1), ?_, ?_, rfl⟩
    · rw [← hsum, Finset.sum_erase_add _ _ hm]
    · intro x hx
      have h1 := Finset.mem_erase.1 hx
      have h2 := Finset.mem_Icc.1 (hs h1.2)
      have h3 := h1.1
      exact Finset.mem_Icc.2 ⟨h2.1, by omega⟩
    · rw [Finset.card_erase_of_mem hm, hc]
      rfl
  · left
    refine ⟨s, ?_, hc, hsum⟩
    intro x hx
    have h2 := Finset.mem_Icc.1 (hs hx)
    have h3 : x ≠ m + 1 := fun h => hm (h ▸ hx)
    exact Finset.mem_Icc.2 ⟨h2.1, by omega⟩

lemma Rep.zero_right {k n : ℕ} : ¬ Rep (k + 1) 0 n := by
  rintro ⟨s, hs, hc, -⟩
  have : s = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have := Finset.mem_Icc.1 (hs hx)
    omega
  rw [this] at hc
  simp at hc

lemma Rep.zero_left {m n : ℕ} : Rep 0 m n ↔ n = 0 := by
  constructor
  · rintro ⟨s, -, hc, hsum⟩
    rw [Finset.card_eq_zero.1 hc] at hsum
    simpa using hsum.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

/-- One update of a bit set: `A ∪ ((C + m²) ∩ [0, B))`. -/
def cmb (B m A C : ℕ) : ℕ := A ||| ((C <<< (m ^ 2)) &&& (2 ^ B - 1))

lemma cmb_bit (B m A C j : ℕ) :
    (cmb B m A C).testBit j
      = (A.testBit j || (decide (j < B) && (decide (m ^ 2 ≤ j) && C.testBit (j - m ^ 2)))) := by
  simp [cmb, Nat.testBit_shiftLeft]

lemma cmb_sound {k m B A C : ℕ} (hA : ∀ j, A.testBit j = true → Rep (k + 1) m j)
    (hC : ∀ j, C.testBit j = true → Rep k m j) (j : ℕ)
    (h : (cmb B (m + 1) A C).testBit j = true) : Rep (k + 1) (m + 1) j := by
  rw [cmb_bit] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨-, h1, h2⟩
  · exact (hA j h).mono
  · have := (hC _ h2).add
    rwa [Nat.sub_add_cancel h1] at this

lemma cmb_complete {k m B A C : ℕ} (hA : ∀ j, j < B → Rep (k + 1) m j → A.testBit j = true)
    (hC : ∀ j, j < B → Rep k m j → C.testBit j = true) (j : ℕ) (hj : j < B)
    (h : Rep (k + 1) (m + 1) j) : (cmb B (m + 1) A C).testBit j = true := by
  rw [cmb_bit]
  rcases h.split with h' | ⟨i, rfl, h'⟩
  · simp [hA j hj h']
  · simp [hC i (by omega) h', hj]

/-- The five bit sets: sums of `1, ..., 5` distinct squares. -/
structure St where
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r5 : ℕ

def stp (B m : ℕ) (s : St) : St :=
  ⟨cmb B m s.r1 1, cmb B m s.r2 s.r1, cmb B m s.r3 s.r2, cmb B m s.r4 s.r3, cmb B m s.r5 s.r4⟩

def run (B : ℕ) : ℕ → St
  | 0 => ⟨0, 0, 0, 0, 0⟩
  | m + 1 => stp B (m + 1) (run B m)

lemma one_sound (m j : ℕ) (h : (1 : ℕ).testBit j = true) : Rep 0 m j := by
  rw [Rep.zero_left]
  by_contra hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  simp [Nat.testBit_succ] at h

lemma one_complete (B m j : ℕ) (_ : j < B) (h : Rep 0 m j) : (1 : ℕ).testBit j = true := by
  rw [Rep.zero_left] at h
  subst h
  rfl

lemma run_sound (B m : ℕ) :
    (∀ j, (run B m).r1.testBit j = true → Rep 1 m j) ∧
    (∀ j, (run B m).r2.testBit j = true → Rep 2 m j) ∧
    (∀ j, (run B m).r3.testBit j = true → Rep 3 m j) ∧
    (∀ j, (run B m).r4.testBit j = true → Rep 4 m j) ∧
    (∀ j, (run B m).r5.testBit j = true → Rep 5 m j) := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    exact ⟨cmb_sound h1 (one_sound m), cmb_sound h2 h1, cmb_sound h3 h2, cmb_sound h4 h3,
      cmb_sound h5 h4⟩

lemma run_complete (B m : ℕ) :
    (∀ j, j < B → Rep 1 m j → (run B m).r1.testBit j = true) ∧
    (∀ j, j < B → Rep 2 m j → (run B m).r2.testBit j = true) ∧
    (∀ j, j < B → Rep 3 m j → (run B m).r3.testBit j = true) ∧
    (∀ j, j < B → Rep 4 m j → (run B m).r4.testBit j = true) ∧
    (∀ j, j < B → Rep 5 m j → (run B m).r5.testBit j = true) := by
  induction m with
  | zero =>
    exact ⟨fun j _ h => (Rep.zero_right h).elim, fun j _ h => (Rep.zero_right h).elim,
      fun j _ h => (Rep.zero_right h).elim, fun j _ h => (Rep.zero_right h).elim,
      fun j _ h => (Rep.zero_right h).elim⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    exact ⟨cmb_complete h1 (one_complete B m), cmb_complete h2 h1, cmb_complete h3 h2,
      cmb_complete h4 h3, cmb_complete h5 h4⟩

lemma Rep.r5 {m n : ℕ} (h : Rep 5 m n) : R5 n := by
  obtain ⟨s, hs, hc, hsum⟩ := h
  exact ⟨s, hc, fun x hx => (Finset.mem_Icc.1 (hs hx)).1, hsum⟩

lemma R5.rep {m n : ℕ} (h : R5 n) (hn : n < (m + 1) ^ 2) : Rep 5 m n := by
  obtain ⟨s, hc, hpos, hsum⟩ := h
  refine ⟨s, ?_, hc, hsum⟩
  intro x hx
  have h1 : x ^ 2 ≤ ∑ y ∈ s, y ^ 2 :=
    Finset.single_le_sum (f := fun y => y ^ 2) (fun _ _ => Nat.zero_le _) hx
  have h2 : x ≤ m := by
    by_contra hcon
    have h3 : m + 1 ≤ x := by omega
    have h4 := Nat.pow_le_pow_left h3 2
    omega
  exact Finset.mem_Icc.2 ⟨hpos x hx, h2⟩

/-- The large table: every `n` with `246 ≤ n < 480300` is a sum of five distinct squares. -/
theorem big :
    ((run 480300 693).r5 >>> 246) &&& (2 ^ (480300 - 246) - 1) = 2 ^ (480300 - 246) - 1 := by
  decide +kernel

theorem smallP :
    ∀ p ∈ [199, 211, 223, 227, 229, 233, 239, 241], (run 480300 693).r5.testBit p = true := by
  decide +kernel

lemma r5_mid (n : ℕ) (h1 : 246 ≤ n) (h2 : n < 480300) : R5 n := by
  apply ((run_sound 480300 693).2.2.2.2 n ?_).r5
  have h := congrArg (fun z => Nat.testBit z (n - 246)) big
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at h
  have h3 : 246 + (n - 246) = n := by omega
  have h4 : n - 246 < 480300 - 246 := by omega
  rw [h3] at h
  simpa [h4] using h

/-! ### Five distinct numbers -/

lemma five (v w x y z n : ℕ) (hv : 0 < v) (hw : 0 < w) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h1 : v ≠ w) (h2 : v ≠ x) (h3 : v ≠ y) (h4 : v ≠ z) (h5 : w ≠ x) (h6 : w ≠ y) (h7 : w ≠ z)
    (h8 : x ≠ y) (h9 : x ≠ z) (h10 : y ≠ z)
    (hn : n = v ^ 2 + w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) : R5 n := by
  have e1 : v ∉ ({w, x, y, z} : Finset ℕ) := by simp [*]
  have e2 : w ∉ ({x, y, z} : Finset ℕ) := by simp [*]
  have e3 : x ∉ ({y, z} : Finset ℕ) := by simp [*]
  have e4 : y ∉ ({z} : Finset ℕ) := by simp [*]
  refine ⟨{v, w, x, y, z}, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
      Finset.card_insert_of_notMem e3, Finset.card_insert_of_notMem e4, Finset.card_singleton]
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.sum_insert e1, Finset.sum_insert e2, Finset.sum_insert e3, Finset.sum_insert e4,
      Finset.sum_singleton, hn]
    ring

/-- The repair step: `p, q, y, x + s, |x - s|` are five distinct positive numbers whose squares
sum to `p² + q² + y² + 2 x² + 2 s²`. -/
lemma fix (p q x s y n : ℕ) (hp : 0 < p) (hq : 0 < q) (hy : 0 < y) (hs : 0 < s) (hx : 0 < x)
    (hxs : x ≠ s) (hpq : p ≠ q) (hpy : p ≠ y) (hqy : q ≠ y)
    (a1 : p ≠ x + s) (a2 : q ≠ x + s) (a3 : y ≠ x + s)
    (b1 : p + s ≠ x) (b2 : q + s ≠ x) (b3 : y + s ≠ x)
    (c1 : p + x ≠ s) (c2 : q + x ≠ s) (c3 : y + x ≠ s)
    (hn : n = p ^ 2 + q ^ 2 + y ^ 2 + 2 * x ^ 2 + 2 * s ^ 2) : R5 n := by
  rcases le_total s x with h | h
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
    refine five p q y (s + w + s) w n hp hq hy (by omega) (by omega) hpq hpy (by omega) (by omega)
      hqy (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [hn]
    ring
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
    refine five p q y (x + (x + w)) w n hp hq hy (by omega) (by omega) hpq hpy (by omega) (by omega)
      hqy (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [hn]
    ring

/-! ### Four squares with sum `7 mod 8` -/

lemma par7 : ∀ a b c d : Fin 8,
    (a.val ^ 2 + b.val ^ 2 + c.val ^ 2 + d.val ^ 2) % 8 = 7 →
      (a.val % 4 = 2 ∧ b.val % 2 = 1 ∧ c.val % 2 = 1 ∧ d.val % 2 = 1) ∨
      (b.val % 4 = 2 ∧ a.val % 2 = 1 ∧ c.val % 2 = 1 ∧ d.val % 2 = 1) ∨
      (c.val % 4 = 2 ∧ a.val % 2 = 1 ∧ b.val % 2 = 1 ∧ d.val % 2 = 1) ∨
      (d.val % 4 = 2 ∧ a.val % 2 = 1 ∧ b.val % 2 = 1 ∧ c.val % 2 = 1) := by
  decide

lemma s7aux (N e p q r : ℕ) (he : e % 4 = 2) (hp : p % 2 = 1) (hq : q % 2 = 1) (hr : r % 2 = 1)
    (hN : N = e ^ 2 + p ^ 2 + q ^ 2 + r ^ 2) :
    ∃ e, e % 4 = 2 ∧ e ^ 2 ≤ N ∧
      ((∃ p q r, p % 2 = 1 ∧ q % 2 = 1 ∧ r % 2 = 1 ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
          N = e ^ 2 + p ^ 2 + q ^ 2 + r ^ 2) ∨
        (∃ x y, x % 2 = 1 ∧ y % 2 = 1 ∧ N = e ^ 2 + 2 * x ^ 2 + y ^ 2)) := by
  refine ⟨e, he, by omega, ?_⟩
  by_cases h1 : p = q
  · subst h1
    exact Or.inr ⟨p, r, hp, hr, by omega⟩
  by_cases h2 : p = r
  · subst h2
    exact Or.inr ⟨p, q, hp, hq, by omega⟩
  by_cases h3 : q = r
  · subst h3
    exact Or.inr ⟨q, p, hq, hp, by omega⟩
  exact Or.inl ⟨p, q, r, hp, hq, hr, h1, h2, h3, hN⟩

lemma s7 (N : ℕ) (h : N % 8 = 7) :
    ∃ e, e % 4 = 2 ∧ e ^ 2 ≤ N ∧
      ((∃ p q r, p % 2 = 1 ∧ q % 2 = 1 ∧ r % 2 = 1 ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
          N = e ^ 2 + p ^ 2 + q ^ 2 + r ^ 2) ∨
        (∃ x y, x % 2 = 1 ∧ y % 2 = 1 ∧ N = e ^ 2 + 2 * x ^ 2 + y ^ 2)) := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares N
  have hmod : ((a % 8) ^ 2 + (b % 8) ^ 2 + (c % 8) ^ 2 + (d % 8) ^ 2) % 8 = 7 := by
    rw [← h, ← habcd]
    simp [Nat.add_mod, Nat.pow_mod]
  have key := par7 ⟨a % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 8, Nat.mod_lt _ (by norm_num)⟩
    ⟨c % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨d % 8, Nat.mod_lt _ (by norm_num)⟩ hmod
  simp only at key
  rcases key with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact s7aux N a b c d (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact s7aux N b a c d (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact s7aux N c a b d (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact s7aux N d a b c (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### The four residue classes -/

lemma case7 (n N : ℕ) (hn : n = 132 ^ 2 + N) (hN : N % 8 = 7) : R5 n := by
  obtain ⟨e, he, -, h | h⟩ := s7 N hN
  · obtain ⟨p, q, r, hp, hq, hr, h1, h2, h3, hs⟩ := h
    exact five 132 e p q r n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      (by rw [hn, hs]; ring)
  · obtain ⟨x, y, hx, hy, hs⟩ := h
    have hopt : (y ≠ x + 88 ∧ y + 88 ≠ x ∧ y + x ≠ 88) ∨ (y ≠ x + 72 ∧ y + 72 ≠ x ∧ y + x ≠ 72) ∨
        (y ≠ x + 32 ∧ y + 32 ≠ x ∧ y + x ≠ 32) := by omega
    rcases hopt with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · exact fix 44 e x 88 y n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) g1 (by omega) (by omega) g2
        (by omega) (by omega) g3 (by rw [hn, hs]; ring)
    · exact fix 84 e x 72 y n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) g1 (by omega) (by omega) g2
        (by omega) (by omega) g3 (by rw [hn, hs]; ring)
    · exact fix 124 e x 32 y n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) g1 (by omega) (by omega) g2
        (by omega) (by omega) g3 (by rw [hn, hs]; ring)

lemma case3 (t n N : ℕ) (ht : t % 2 = 1) (hn : n = (66 * t) ^ 2 + N) (hN : N % 8 = 7)
    (hlt : N < (66 * t) ^ 2) : R5 n := by
  obtain ⟨e, he, hle, h | h⟩ := s7 N hN
  · have hem : e < 66 * t := by
      by_contra hc
      have h1 : 66 * t ≤ e := by omega
      have h2 := Nat.pow_le_pow_left h1 2
      omega
    obtain ⟨p, q, r, hp, hq, hr, h1, h2, h3, hs⟩ := h
    exact five (66 * t) e p q r n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      (by rw [hn, hs]; ring)
  · obtain ⟨x, y, hx, hy, hs⟩ := h
    have hopt :
        (e ≠ 22 * t ∧ y ≠ x + 44 * t ∧ y + 44 * t ≠ x ∧ y + x ≠ 44 * t) ∨
        (e ≠ 42 * t ∧ y ≠ x + 36 * t ∧ y + 36 * t ≠ x ∧ y + x ≠ 36 * t) ∨
        (e ≠ 62 * t ∧ y ≠ x + 16 * t ∧ y + 16 * t ≠ x ∧ y + x ≠ 16 * t) ∨
        (e ≠ 34 * t ∧ y ≠ x + 40 * t ∧ y + 40 * t ≠ x ∧ y + x ≠ 40 * t) := by omega
    rcases hopt with ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩
    · exact fix (22 * t) e x (44 * t) y n (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g1 (by omega) (by omega)
        g2 (by omega) (by omega) g3 (by rw [hn, hs]; ring)
    · exact fix (42 * t) e x (36 * t) y n (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g1 (by omega) (by omega)
        g2 (by omega) (by omega) g3 (by rw [hn, hs]; ring)
    · exact fix (62 * t) e x (16 * t) y n (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g1 (by omega) (by omega)
        g2 (by omega) (by omega) g3 (by rw [hn, hs]; ring)
    · exact fix (34 * t) e x (40 * t) y n (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g1 (by omega) (by omega)
        g2 (by omega) (by omega) g3 (by rw [hn, hs]; ring)

lemma case5 (t n N : ℕ) (ht : t % 2 = 1) (hn : n = (99 * t) ^ 2 + 4 * N) (hN : N % 8 = 7) :
    R5 n := by
  obtain ⟨e, he, -, h | h⟩ := s7 N hN
  · obtain ⟨p, q, r, hp, hq, hr, h1, h2, h3, hs⟩ := h
    exact five (99 * t) (2 * e) (2 * p) (2 * q) (2 * r) n (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by rw [hn, hs]; ring)
  · obtain ⟨x, y, hx, hy, hs⟩ := h
    have hopt :
        (2 * x ≠ 66 * t ∧ 2 * e ≠ 2 * x + 66 * t ∧ 2 * e + 66 * t ≠ 2 * x ∧
          2 * e + 2 * x ≠ 66 * t) ∨
        (2 * x ≠ 54 * t ∧ 2 * e ≠ 2 * x + 54 * t ∧ 2 * e + 54 * t ≠ 2 * x ∧
          2 * e + 2 * x ≠ 54 * t) ∨
        (2 * x ≠ 70 * t ∧ 2 * e ≠ 2 * x + 70 * t ∧ 2 * e + 70 * t ≠ 2 * x ∧
          2 * e + 2 * x ≠ 70 * t) ∨
        (2 * x ≠ 14 * t ∧ 2 * e ≠ 2 * x + 14 * t ∧ 2 * e + 14 * t ≠ 2 * x ∧
          2 * e + 2 * x ≠ 14 * t) := by omega
    rcases hopt with ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩
    · exact fix (33 * t) (2 * e) (2 * x) (66 * t) (2 * y) n (by omega) (by omega) (by omega)
        (by omega) (by omega) g0 (by omega) (by omega) (by omega) (by omega) g1 (by omega)
        (by omega) g2 (by omega) (by omega) g3 (by omega) (by rw [hn, hs]; ring)
    · exact fix (63 * t) (2 * e) (2 * x) (54 * t) (2 * y) n (by omega) (by omega) (by omega)
        (by omega) (by omega) g0 (by omega) (by omega) (by omega) (by omega) g1 (by omega)
        (by omega) g2 (by omega) (by omega) g3 (by omega) (by rw [hn, hs]; ring)
    · exact fix t (2 * e) (2 * x) (70 * t) (2 * y) n (by omega) (by omega) (by omega)
        (by omega) (by omega) g0 (by omega) (by omega) (by omega) (by omega) g1 (by omega)
        (by omega) g2 (by omega) (by omega) g3 (by omega) (by rw [hn, hs]; ring)
    · exact fix (97 * t) (2 * e) (2 * x) (14 * t) (2 * y) n (by omega) (by omega) (by omega)
        (by omega) (by omega) g0 (by omega) (by omega) (by omega) (by omega) g1 (by omega)
        (by omega) g2 (by omega) (by omega) g3 (by omega) (by rw [hn, hs]; ring)

lemma case1 (t n N : ℕ) (ht : t % 2 = 1) (hn : n = (3 * t) ^ 2 + 16 * N) (hN : N % 8 = 7) :
    R5 n := by
  obtain ⟨e, he, -, h | h⟩ := s7 N hN
  · obtain ⟨p, q, r, hp, hq, hr, h1, h2, h3, hs⟩ := h
    exact five (3 * t) (4 * e) (4 * p) (4 * q) (4 * r) n (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by rw [hn, hs]; ring)
  · obtain ⟨x, y, hx, hy, hs⟩ := h
    exact fix t (4 * e) (4 * x) (2 * t) (4 * y) n (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hn, hs]; ring)

lemma sel1 : ∀ r : Fin 128, r.val % 8 = 1 →
    ∃ t : Fin 32, t.val % 2 = 1 ∧ (r.val + 16) % 128 = (9 * t.val * t.val) % 128 := by
  decide +kernel

lemma sel5 : ∀ r : Fin 32, r.val % 8 = 5 →
    ∃ t : Fin 8, t.val % 2 = 1 ∧ (r.val + 4) % 32 = (9801 * t.val * t.val) % 32 := by
  decide

lemma r5_large (n : ℕ) (hodd : n % 2 = 1) (hn : 480300 ≤ n) : R5 n := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h8 with h8 | h8 | h8 | h8
  · -- n % 8 = 1
    obtain ⟨t, ht, hsel⟩ := sel1 ⟨n % 128, Nat.mod_lt _ (by norm_num)⟩ (by simp only; omega)
    simp only at hsel
    have htl : t.val ≤ 31 := by omega
    have hM : (3 * t.val) ^ 2 = 9 * t.val * t.val := by ring
    have hMle : 9 * t.val * t.val ≤ 8649 := by nlinarith
    generalize 9 * t.val * t.val = M at hM hsel hMle
    refine case1 t.val n ((n - M) / 16) ht ?_ ?_
    · rw [hM]; omega
    · omega
  · -- n % 8 = 3
    set r := Nat.sqrt n with hr
    have hr1 : r ^ 2 ≤ n := Nat.sqrt_le' n
    have hr2 : n < (r + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have hr450 : 450 ≤ r := by
      by_contra hc
      have h1 : r + 1 ≤ 450 := by omega
      have h2 := Nat.pow_le_pow_left h1 2
      omega
    obtain ⟨j, hj⟩ : ∃ j, j = (r - 66) / 132 := ⟨_, rfl⟩
    have hm1 : 132 * j + 66 ≤ r := by omega
    have hm2 : r ≤ 132 * j + 66 + 131 := by omega
    obtain ⟨m, hm⟩ : ∃ m, m = 66 * (2 * j + 1) := ⟨_, rfl⟩
    have hmsq : m ^ 2 = 8 * (2178 * j ^ 2 + 2178 * j + 544) + 4 := by rw [hm]; ring
    have hmle : m ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hm319 : 319 ≤ m := by omega
    have h3 : (r + 1) ^ 2 ≤ (m + 132) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : (m + 132) ^ 2 ≤ 2 * m ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm319
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2)]
    refine case3 (2 * j + 1) n (n - m ^ 2) (by omega) ?_ ?_ ?_
    · rw [← hm]; omega
    · omega
    · rw [← hm]; omega
  · -- n % 8 = 5
    obtain ⟨t, ht, hsel⟩ := sel5 ⟨n % 32, Nat.mod_lt _ (by norm_num)⟩ (by simp only; omega)
    simp only at hsel
    have htl : t.val ≤ 7 := by omega
    have hM : (99 * t.val) ^ 2 = 9801 * t.val * t.val := by ring
    have hMle : 9801 * t.val * t.val ≤ 480249 := by nlinarith
    generalize 9801 * t.val * t.val = M at hM hsel hMle
    refine case5 t.val n ((n - M) / 4) ht ?_ ?_
    · rw [hM]; omega
    · omega
  · -- n % 8 = 7
    exact case7 n (n - 132 ^ 2) (by omega) (by omega)

/-- Every odd `n ≥ 246` is a sum of five distinct positive squares. -/
theorem r5_odd (n : ℕ) (hodd : n % 2 = 1) (hn : 246 ≤ n) : R5 n := by
  rcases lt_or_ge n 480300 with h | h
  · exact r5_mid n hn h
  · exact r5_large n hodd h

/-! ### Primes -/

lemma s5_iff (p : ℕ) : OMA.S_oeis_a193142.S5 p ↔ p.Prime ∧ R5 p := Iff.rfl

lemma s5_large (p : ℕ) (hp : 199 ≤ p) : OMA.S_oeis_a193142.S5 p ↔ p.Prime := by
  rw [s5_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases lt_or_ge p 246 with h246 | h246
  · have hmem : p ∈ [199, 211, 223, 227, 229, 233, 239, 241] := by
      interval_cases p <;> first | (simp; done) | (exfalso; revert h; norm_num)
    exact ((run_sound 480300 693).2.2.2.2 p (smallP p hmem)).r5
  · have h2 : p ≠ 2 := by omega
    have := h.eq_one_or_self_of_dvd 2
    have hodd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · rcases this (Nat.dvd_of_mod_eq_zero h0) with h3 | h3 <;> omega
      · exact h1
    exact r5_odd p hodd h246

lemma s5_small (p : ℕ) (hp : p < 199) :
    OMA.S_oeis_a193142.S5 p ↔ (p.Prime ∧ (run 200 14).r5.testBit p = true) := by
  rw [s5_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact (run_complete 200 14).2.2.2.2 p (by omega) (h.rep (by omega))
  · exact ((run_sound 200 14).2.2.2.2 p h).r5

theorem cntP : Nat.count Nat.Prime 199 = 45 := by decide +kernel

theorem cntS :
    Nat.count (fun n => Nat.Prime n ∧ (run 200 14).r5.testBit n = true) 199 = 13 := by
  decide +kernel

end OMA.A193142

open OMA.A193142 in
theorem OMA.solution : type_of% @OMA.S_oeis_a193142.main := by
  classical
  intro n hn
  have hsmall : ∀ m, m ≤ 199 → Nat.count OMA.S_oeis_a193142.S5 m
      = Nat.count (fun n => Nat.Prime n ∧ (run 200 14).r5.testBit n = true) m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Nat.count_succ, Nat.count_succ, ih (by omega)]
      simp only [s5_small m (by omega)]
  have key : ∀ q, 199 ≤ q → Nat.count OMA.S_oeis_a193142.S5 q + 32 = Nat.count Nat.Prime q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => rw [hsmall 199 le_rfl, cntS, cntP]
    | succ q hq ih =>
      rw [Nat.count_succ, Nat.count_succ, ← ih]
      simp only [s5_large q hq]
      omega
  have h199 : Nat.nth Nat.Prime 45 = 199 := by
    have := Nat.nth_count (p := Nat.Prime) (n := 199) (by norm_num)
    rwa [cntP] at this
  set q := Nat.nth Nat.Prime (n + 31) with hq
  have hqp : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hq199 : 199 ≤ q := by
    rw [← h199]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  have hcq : Nat.count Nat.Prime q = n + 31 := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have hcs : Nat.count OMA.S_oeis_a193142.S5 q = n - 1 := by
    have := key q hq199
    omega
  have hS : OMA.S_oeis_a193142.S5 q := (s5_large q hq199).2 hqp
  have := Nat.nth_count hS
  rw [hcs] at this
  exact this
