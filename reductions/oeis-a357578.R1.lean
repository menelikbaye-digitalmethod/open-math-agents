import OMAStatements.S_oeis_a357578

/-!
# Reduction oeis-a357578.R1 of A357578

Credit: @survexman

A357578: `a(1) = 1`, `a(2) = 2`, and each later term is the least unused positive integer whose
binary weight equals the weight of the XOR of the two preceding terms. Conjecture: the sequence
is a permutation of the positive integers.

Proved here (`main`):
* existence of a sequence obeying `FollowsRule` (built by list recursion with `Nat.find`; the
  requested weight is never `0` because consecutive terms differ, and every weight `w ≥ 1` has
  infinitely many representatives `2^K * (2^w - 1)`);
* injectivity and positivity, built into the rule;
* surjectivity from `H1` and `H2`: when weight `w` is requested the chosen term is the least
  unused number of weight `w`, so the numbers of each weight are consumed in increasing order.
  If weight `w` is requested infinitely often, injectivity makes the chosen terms unbounded,
  and every positive `m` of weight `w` is used before a larger one is chosen.

Open steps:
* `H1`: weight `1` is requested infinitely often (infinitely many consecutive pairs at Hamming
  distance `1`). Numerically this is the delicate part: in the first 200000 steps weight `1` is
  requested only 20 times, the last at step 27206 (giving `2^21`).
* `H2`: every weight `w ≥ 2` is requested infinitely often. The weights follow the parity
  pattern odd, odd, even (Fibonacci mod 2), and the even weights come from pairs of odd-weight
  terms; even weights `≥ 20` had not yet been requested after 200000 steps.
-/

namespace OMA.R_oeis_a357578_R1

open OMA.S_oeis_a357578

/-- Weight `1` is requested infinitely often: infinitely many consecutive pairs of terms are at
Hamming distance `1`. -/
def H1 : Prop := ∀ a : ℕ → ℕ, FollowsRule a →
  {n : ℕ | (Nat.xor (a n) (a (n + 1))).bitIndices.length = 1}.Infinite

/-- Every weight `w ≥ 2` is requested infinitely often. -/
def H2 : Prop := ∀ a : ℕ → ℕ, FollowsRule a → ∀ w : ℕ, 2 ≤ w →
  {n : ℕ | (Nat.xor (a n) (a (n + 1))).bitIndices.length = w}.Infinite

/-! ### Construction of the sequence

The construction is carried out inside `exists_follows`; the lemmas below are stated for any
functions satisfying the defining equations. `lst n` is the reversed list
`[a (n+1), a n, ..., a 0]` and `nextT l` is the least admissible next term after `l`. -/

theorem length_bitIndices_two_pow_sub_one (w : ℕ) : (2 ^ w - 1).bitIndices.length = w := by
  induction w with
  | zero => simp
  | succ w ih =>
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have : 2 ^ (w + 1) - 1 = 2 * (2 ^ w - 1) + 1 := by rw [pow_succ]; omega
    rw [this, Nat.bitIndices_two_mul_add_one]
    simp [ih]

theorem exists_fresh (l : List ℕ) (w : ℕ) (hw : 1 ≤ w) :
    ∃ m : ℕ, 0 < m ∧ m ∉ l ∧ m.bitIndices.length = w := by
  have h3 : 1 ≤ 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  refine ⟨2 ^ (l.sum + 1) * (2 ^ w - 1), by positivity, ?_, ?_⟩
  · intro hm
    have h1 := List.le_sum_of_mem hm
    have h2 : l.sum + 1 < 2 ^ (l.sum + 1) := Nat.lt_two_pow_self
    have h4 : 2 ^ (l.sum + 1) ≤ 2 ^ (l.sum + 1) * (2 ^ w - 1) := Nat.le_mul_of_pos_right _ h3
    omega
  · rw [Nat.bitIndices_two_pow_mul, List.length_map, length_bitIndices_two_pow_sub_one]

theorem one_le_length_bitIndices {x : ℕ} (hx : x ≠ 0) : 1 ≤ x.bitIndices.length := by
  rcases Nat.eq_zero_or_pos x.bitIndices.length with h | h
  · exfalso
    have hnil : x.bitIndices = [] := List.eq_nil_of_length_eq_zero h
    have := Nat.sum_map_two_pow_bitIndices x
    rw [hnil] at this
    simp at this
    exact hx this.symm
  · exact h

theorem xor_ne_zero {x y : ℕ} (h : x ≠ y) : Nat.xor x y ≠ 0 := by
  intro h0
  apply h
  have : x ^^^ y = 0 := h0
  exact Nat.xor_eq_zero_iff.mp this

section construction

variable (nextT : List ℕ → ℕ)
  (hnext : ∀ l : List ℕ, (∃ m : ℕ, 0 < m ∧ m ∉ l ∧
      m.bitIndices.length = (Nat.xor (l.getD 1 0) (l.getD 0 0)).bitIndices.length) →
    IsLeast {m : ℕ | 0 < m ∧ m ∉ l ∧
      m.bitIndices.length = (Nat.xor (l.getD 1 0) (l.getD 0 0)).bitIndices.length} (nextT l))
  (lst : ℕ → List ℕ) (hl0 : lst 0 = [2, 1]) (hls : ∀ k, lst (k + 1) = nextT (lst k) :: lst k)
  (seq : ℕ → ℕ) (hs0 : seq 0 = 1) (hs1 : seq 1 = 2) (hss : ∀ n, seq (n + 2) = nextT (lst n))

include hl0 hls hs0 hs1 hss in
theorem lst_eq (n : ℕ) : lst n = ((List.range (n + 2)).reverse).map seq := by
  induction n with
  | zero => rw [hl0]; simp [List.range_succ, hs0, hs1]
  | succ k ih =>
    rw [List.range_succ (n := k + 2)]
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    rw [← ih, hls, hss]

include hl0 hls hs0 hs1 hss in
theorem mem_lst (n m : ℕ) : m ∈ lst n ↔ ∃ i < n + 2, seq i = m := by
  rw [lst_eq nextT lst hl0 hls seq hs0 hs1 hss]; simp

include hl0 hls hs0 hs1 hss in
theorem getD_lst (n : ℕ) : (lst n).getD 0 0 = seq (n + 1) ∧ (lst n).getD 1 0 = seq n := by
  induction n with
  | zero => rw [hl0]; simp [hs0, hs1]
  | succ k ih =>
    rw [hls]
    refine ⟨?_, ?_⟩
    · simp [hss]
    · simp only [List.getD_cons_succ]; exact ih.1

include hnext hl0 hls hs0 hs1 hss in
theorem seq_ne_succ_and_exists (n : ℕ) : seq n ≠ seq (n + 1) ∧
    ∃ m : ℕ, 0 < m ∧ m ∉ lst n ∧
      m.bitIndices.length = (Nat.xor ((lst n).getD 1 0) ((lst n).getD 0 0)).bitIndices.length := by
  have key : ∀ n, seq n ≠ seq (n + 1) → ∃ m : ℕ, 0 < m ∧ m ∉ lst n ∧
      m.bitIndices.length = (Nat.xor ((lst n).getD 1 0) ((lst n).getD 0 0)).bitIndices.length := by
    intro n hn
    rw [(getD_lst nextT lst hl0 hls seq hs0 hs1 hss n).1,
      (getD_lst nextT lst hl0 hls seq hs0 hs1 hss n).2]
    exact exists_fresh _ _ (one_le_length_bitIndices (xor_ne_zero hn))
  induction n with
  | zero => exact ⟨by rw [hs0, hs1]; norm_num, key 0 (by rw [hs0, hs1]; norm_num)⟩
  | succ k ih =>
    have hne : seq (k + 1) ≠ seq (k + 2) := by
      intro heq
      have hspec := ((hnext (lst k) ih.2).1).2.1
      rw [← hss k, ← heq] at hspec
      exact hspec ((mem_lst nextT lst hl0 hls seq hs0 hs1 hss k _).2 ⟨k + 1, by omega, rfl⟩)
    exact ⟨hne, key (k + 1) hne⟩

include hnext hl0 hls hs0 hs1 hss in
theorem seq_follows : FollowsRule seq := by
  refine ⟨hs0, hs1, fun n => ?_⟩
  have h := (seq_ne_succ_and_exists nextT hnext lst hl0 hls seq hs0 hs1 hss n).2
  have hIL := hnext (lst n) h
  have hmem : ∀ m, (∀ i < n + 2, seq i ≠ m) ↔ m ∉ lst n := by
    intro m
    rw [mem_lst nextT lst hl0 hls seq hs0 hs1 hss]
    constructor
    · rintro hall ⟨i, hi, rfl⟩; exact hall i hi rfl
    · intro hn i hi heq; exact hn ⟨i, hi, heq⟩
  have htarget : (Nat.xor ((lst n).getD 1 0) ((lst n).getD 0 0)) =
      Nat.xor (seq n) (seq (n + 1)) := by
    rw [(getD_lst nextT lst hl0 hls seq hs0 hs1 hss n).1,
      (getD_lst nextT lst hl0 hls seq hs0 hs1 hss n).2]
  have hset : {m : ℕ | 0 < m ∧ (∀ i < n + 2, seq i ≠ m) ∧
      m.bitIndices.length = (Nat.xor (seq n) (seq (n + 1))).bitIndices.length} =
      {m : ℕ | 0 < m ∧ m ∉ lst n ∧
        m.bitIndices.length = (Nat.xor ((lst n).getD 1 0) ((lst n).getD 0 0)).bitIndices.length} := by
    ext m
    simp only [Set.mem_setOf_eq, hmem m, htarget]
  rw [hset, hss n]
  exact hIL

end construction

theorem exists_follows : ∃ a : ℕ → ℕ, FollowsRule a := by
  classical
  obtain ⟨nextT, hnext⟩ : ∃ f : List ℕ → ℕ, ∀ l : List ℕ, (∃ m : ℕ, 0 < m ∧ m ∉ l ∧
      m.bitIndices.length = (Nat.xor (l.getD 1 0) (l.getD 0 0)).bitIndices.length) →
      IsLeast {m : ℕ | 0 < m ∧ m ∉ l ∧
        m.bitIndices.length = (Nat.xor (l.getD 1 0) (l.getD 0 0)).bitIndices.length} (f l) := by
    refine ⟨fun l => if h : (∃ m : ℕ, 0 < m ∧ m ∉ l ∧
      m.bitIndices.length = (Nat.xor (l.getD 1 0) (l.getD 0 0)).bitIndices.length)
      then Nat.find h else 0, fun l h => ?_⟩
    dsimp only
    rw [dif_pos h]
    exact ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩
  obtain ⟨lst, hl0, hls⟩ : ∃ L : ℕ → List ℕ, L 0 = [2, 1] ∧ ∀ k, L (k + 1) = nextT (L k) :: L k :=
    ⟨fun n => Nat.rec (motive := fun _ => List ℕ) [2, 1] (fun _ l => nextT l :: l) n,
      rfl, fun _ => rfl⟩
  obtain ⟨seq, hs0, hs1, hss⟩ : ∃ s : ℕ → ℕ, s 0 = 1 ∧ s 1 = 2 ∧
      ∀ n, s (n + 2) = nextT (lst n) :=
    ⟨fun n => match n with
      | 0 => 1
      | 1 => 2
      | n + 2 => nextT (lst n), rfl, rfl, fun _ => rfl⟩
  exact ⟨seq, seq_follows nextT hnext lst hl0 hls seq hs0 hs1 hss⟩

/-! ### Consequences of the rule -/

section rule

variable {a : ℕ → ℕ} (ha : FollowsRule a)
include ha

theorem pos (n : ℕ) : 0 < a n := by
  obtain ⟨h0, h1, h⟩ := ha
  match n with
  | 0 => rw [h0]; norm_num
  | 1 => rw [h1]; norm_num
  | n + 2 => exact (h n).1.1

theorem injective : Function.Injective a := by
  obtain ⟨h0, h1, h⟩ := ha
  have key : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij
    match j with
    | 0 => omega
    | 1 =>
      obtain rfl : i = 0 := by omega
      rw [h0, h1]; norm_num
    | n + 2 => exact (h n).1.2.1 i hij
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (key i j hlt)
  · exact heq
  · exact absurd hij.symm (key j i hgt)

theorem consumed (n m : ℕ) (hm : 0 < m)
    (hw : m.bitIndices.length = (Nat.xor (a n) (a (n + 1))).bitIndices.length)
    (hlt : m < a (n + 2)) : ∃ i < n + 2, a i = m := by
  obtain ⟨_, _, h⟩ := ha
  by_contra hne
  push_neg at hne
  have := (h n).2 ⟨hm, hne, hw⟩
  omega

theorem surj_of_infinite
    (hinf : ∀ w : ℕ, 1 ≤ w → {n : ℕ | (Nat.xor (a n) (a (n + 1))).bitIndices.length = w}.Infinite)
    (m : ℕ) (hm : 0 < m) : ∃ i, a i = m := by
  set w := m.bitIndices.length with hwdef
  have hw : 1 ≤ w := one_le_length_bitIndices (by omega)
  set S := {n : ℕ | (Nat.xor (a n) (a (n + 1))).bitIndices.length = w} with hS
  have hSinf : S.Infinite := hinf w hw
  have hex : ∃ n ∈ S, m < a (n + 2) := by
    by_contra hcon
    push_neg at hcon
    apply hSinf
    have hfin : ((fun n => a (n + 2)) '' S).Finite :=
      (Set.finite_Iic m).subset (by rintro _ ⟨n, hn, rfl⟩; exact hcon n hn)
    refine Set.Finite.of_finite_image hfin ?_
    intro x _ y _ hxy
    have := injective ha hxy
    omega
  obtain ⟨n, hn, hlt⟩ := hex
  obtain ⟨i, _, hi⟩ := consumed ha n m hm (by rw [hn]) hlt
  exact ⟨i, hi⟩

end rule

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357578.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := exists_follows
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · intro n _
    exact pos ha n
  · exact (injective ha).injOn
  · intro m hm
    have hinf : ∀ w : ℕ, 1 ≤ w →
        {n : ℕ | (Nat.xor (a n) (a (n + 1))).bitIndices.length = w}.Infinite := by
      intro w hw
      rcases Nat.lt_or_ge w 2 with hlt | hge
      · obtain rfl : w = 1 := by omega
        exact h1 a ha
      · exact h2 a ha w hge
    obtain ⟨i, hi⟩ := surj_of_infinite ha hinf m hm
    exact ⟨i, trivial, hi⟩

end OMA.R_oeis_a357578_R1
