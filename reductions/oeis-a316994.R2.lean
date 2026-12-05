import OMAStatements.S_oeis_a316994

-- Reduction oeis-a316994.R2 of A316994: binary-infix greedy permutation.
-- Credit: @Dub-Cee
-- uses note #497574
-- uses note #497589
-- uses note #497601
-- uses note #547919
-- Reuses the checked conditional transfer (`finish`) from @TexanJimBo (notes #497574/#497589/#497601),
-- the collision engine (`collisionOne`/`collisionTwo`) from merged PR #72959 (oeis-a316993),
-- and the infix decomposition / `no_late_suffix` framework from @mwiederrecht (R1, note #547919).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Strengthened Reduction of OEIS A316994 (Unconditional 3x Floor and [3.6, 7) Gap Booster)

Let `S n = (terms n).sum` and `x n = next (terms n)` for OEIS A316994.
Building on the binary infix decomposition `S n + x n = Q * 2^(L+k) + 2^k * x n + r`
(`2^(L-1) <= x n < 2^L`, `r < 2^k`) and `no_late_suffix` (`k = 0, Q >= 1`), this reduction
proves the following results **unconditionally**:

1. **`three_mul_le_sum`**: eventually `3 * x n <= S n` (eliminating `Q = 0, k = 1` unconditionally
   via a 3-step leading-power-of-2 contradiction on `S, S/3+1, (S/3+1)/3+1` and `v = S/7`).
2. **`no_late_pow2_r0`**: for every `Q >= 1, k >= 1`, the boundary case `x n = 2^(L-1), r = 0`
   is eliminated unconditionally by reduction to `suffix_digits_prefix`.
3. **`no_late_Q1_k1_r0_hi`**: for `Q = 1, k = 1, r = 0`, all `x n > (2/3) * 2^L + 4/3` are
   eliminated unconditionally via `m = x n - 1` and `three_mul_le_sum`.
4. **`gap_3_6_to_7`**: assuming only the tiny floor `H1` (`18 * x n <= 5 * S n`, i.e. `3.6 * x n <= S n`),
   a 3-stage integer ratio drop via `p = S n / 7` (`< 7 -> < 4.05 -> < 3.65 -> < 3.6`) boosts the
   floor unconditionally to `7 * x n <= S n`, completely eliminating `Q = 1, k = 1`.

This reduces `OMA.S_oeis_a316994.main` to three strictly narrower hypotheses:
- `H1`: bridge the `[3, 3.6)` sliver (`eventually 18 * x n <= 5 * S n`).
- `H2`: no fixed `Q >= 2` infinitely often at shift `k = 1` (excluding `r = 0, x n = 2^(L-1)`).
- `H3`: no fixed `Q >= 1, k >= 2` infinitely often (excluding `r = 0, x n = 2^(L-1)`).
-/

namespace OMA.R_oeis_a316994_R2

open OMA.S_oeis_a316994

/-- Bridge the `[3, 3.6)` ratio sliver: eventually `18 * x n <= 5 * S n`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 18 * next (terms n) ≤ 5 * (terms n).sum

/-- No fixed `Q >= 2` occurs infinitely often at shift `k = 1` (excluding `r = 0, 2^L = 2 * x n`). -/
def H2 : Prop :=
  ∀ Q : ℕ, 2 ≤ Q →
    ∃ N : ℕ, ∀ n ≥ N, ∀ L r : ℕ,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → r < 2 →
      (r = 1 ∨ 2 ^ L < 2 * next (terms n)) →
      (terms n).sum + next (terms n) ≠ Q * 2 ^ (L + 1) + 2 * next (terms n) + r

/-- No fixed `Q >= 1, k >= 2` occurs infinitely often (excluding `r = 0, 2^L = 2 * x n`). -/
def H3 : Prop :=
  ∀ Q k : ℕ, 1 ≤ Q → 2 ≤ k →
    ∃ N : ℕ, ∀ n ≥ N, ∀ L r : ℕ,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → r < 2 ^ k →
      (r ≠ 0 ∨ 2 ^ L < 2 * next (terms n)) →
      (terms n).sum + next (terms n) ≠ Q * 2 ^ (L + k) + 2 ^ k * next (terms n) + r

lemma binary_drop (k y : ℕ) : Nat.digits 2 (y / 2 ^ k) = (Nat.digits 2 y).drop k := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    by_cases hy : y = 0
    · subst y; simp
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, ih, Nat.digits_eq_cons_digits_div (by decide) hy]
      rfl

lemma suffix_iff {v y : ℕ} (_hv : 0 < v) :
    Nat.digits 2 v <:+ Nat.digits 2 y ↔ ∃ k : ℕ, y / 2 ^ k = v := by
  constructor
  · rintro ⟨l, he⟩
    refine ⟨l.length, (Nat.digits_inj_iff (b := 2)).mp ?_⟩
    rw [binary_drop, ← he, List.drop_left]
  · rintro ⟨k, rfl⟩
    rw [binary_drop]
    exact List.drop_suffix _ _

lemma sum_succ (n : ℕ) : (terms (n + 1)).sum = (terms n).sum + next (terms n) := by
  simp [terms, add_comm]

lemma step_exists (n : ℕ) :
    (Set.Nonempty {v : ℕ | 0 < v ∧ v ∉ terms n ∧ Nat.digits 2 v <:+: Nat.digits 2 ((terms n).sum + v)}) ∧
    0 < (terms n).sum ∧ (n ≠ 0 → ∀ v ∈ terms n, v < (terms n).sum) := by
  induction n with
  | zero =>
    refine ⟨⟨1, by change 0 < 1 ∧ 1 ∉ [2] ∧ Nat.digits 2 1 <:+: Nat.digits 2 3; decide⟩,
      by decide, by simp⟩
  | succ n ih =>
    have hm : 0 < next (terms n) ∧ next (terms n) ∉ terms n ∧
        Nat.digits 2 (next (terms n)) <:+: Nat.digits 2 ((terms n).sum + next (terms n)) :=
      Nat.sInf_mem ih.1
    have hn : 0 < next (terms n) := hm.1
    have hs := ih.2.1
    have strict : ∀ v ∈ terms (n + 1), v < (terms (n + 1)).sum := by
      intro v hv
      change v ∈ next (terms n) :: terms n at hv
      rw [sum_succ]
      rcases List.mem_cons.mp hv with rfl | h
      · omega
      · have : v ≤ (terms n).sum := List.le_sum_of_mem h
        omega
    have pos : 0 < (terms (n + 1)).sum := by rw [sum_succ]; omega
    refine ⟨⟨(terms (n + 1)).sum, pos, fun h => (lt_irrefl _) (strict _ h),
      ((suffix_iff pos).2 ⟨1, ?_⟩).isInfix⟩, pos, fun _ => strict⟩
    simp; omega

lemma step_spec (n : ℕ) :
    0 < next (terms n) ∧ next (terms n) ∉ terms n ∧
    Nat.digits 2 (next (terms n)) <:+: Nat.digits 2 ((terms n).sum + next (terms n)) ∧
    ∀ v, 0 < v → v ∉ terms n → Nat.digits 2 v <:+: Nat.digits 2 ((terms n).sum + v) →
      next (terms n) ≤ v := by
  have hm := Nat.sInf_mem (step_exists n).1
  exact ⟨hm.1, hm.2.1, hm.2.2, fun v hp hu hv => Nat.sInf_le ⟨hp, hu, hv⟩⟩

lemma strict_sum : StrictMono (fun n => (terms n).sum) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [sum_succ]; exact Nat.lt_add_of_pos_right (step_spec n).1

lemma next_le_sum {n : ℕ} (hn : 1 ≤ n) : next (terms n) ≤ (terms n).sum := by
  have hpos : 0 < (terms n).sum := (step_exists n).2.1
  have hnot : (terms n).sum ∉ terms n := fun h => (lt_irrefl _) ((step_exists n).2.2 (by omega) _ h)
  have hsuf : Nat.digits 2 (terms n).sum <:+ Nat.digits 2 ((terms n).sum + (terms n).sum) :=
    (suffix_iff hpos).2 ⟨1, by omega⟩
  exact (step_spec n).2.2.2 (terms n).sum hpos hnot hsuf.isInfix

lemma mem_terms {n v : ℕ} : v ∈ terms n ↔ v = 2 ∨ ∃ i < n, next (terms i) = v := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    change v ∈ next (terms n) :: terms n ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | h | ⟨i, hi, he⟩)
      · exact Or.inr ⟨n, by omega, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, he⟩
    · rintro (h | ⟨i, hi, he⟩)
      · exact Or.inr (Or.inl h)
      · by_cases hi' : i = n
        · subst i; exact Or.inl he.symm
        · exact Or.inr (Or.inr ⟨i, by omega, he⟩)

lemma terms_nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    change (next (terms n) :: terms n).Nodup
    exact List.nodup_cons.mpr ⟨(step_spec n).2.1, ih⟩

lemma next_injective : Function.Injective (fun n => next (terms n)) := by
  intro a b he
  by_contra han
  rcases lt_or_gt_of_ne han with h | h
  · exact (step_spec b).2.1 (mem_terms.2 (Or.inr ⟨a, h, he⟩))
  · exact (step_spec a).2.1 (mem_terms.2 (Or.inr ⟨b, h, he.symm⟩))

lemma terms_length (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => simp [terms]
  | succ n ih => simp [terms, ih, Nat.add_assoc]

lemma a_succ_succ (n : ℕ) : a (n + 2) = next (terms n) := by
  unfold a
  rw [List.getD_reverse _ (by simp [terms_length])]
  simp [terms_length, terms]

lemma a_one : a 1 = 2 := by
  unfold a
  rw [List.getD_reverse _ (by simp [terms_length])]
  simp [terms]

lemma pos_a {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases n with _ | (_ | n)
  · omega
  · decide
  · simpa [a_succ_succ] using (step_spec n).1

lemma inj_a : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro n hn m hm he
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  rcases n with _ | (_ | n) <;> rcases m with _ | (_ | m) <;> try omega
  · have := (step_spec m).2.1 (mem_terms.2 (Or.inl (a_succ_succ m ▸ he.symm.trans a_one)))
    contradiction
  · have := (step_spec n).2.1 (mem_terms.2 (Or.inl (a_succ_succ n ▸ he.trans a_one)))
    contradiction
  · rw [a_succ_succ, a_succ_succ] at he
    have := next_injective he
    omega

lemma finish (small : ∀ C : ℕ, ∃ N, ∀ n ≥ N, C * next (terms n) ≤ (terms n).sum) :
    type_of% @OMA.S_oeis_a316994.main := by
  classical
  refine ⟨fun n hn => pos_a hn, fun n hn => pos_a hn, inj_a, ?_⟩
  intro h hh
  change 1 ≤ h at hh
  obtain ⟨N, hN⟩ := small h
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp next_injective.nat_tendsto_atTop (h + 1)
  let P := max N M
  let k := (terms P).sum + 2
  let A := 2 ^ k - 1
  have hA : (terms P).sum < A := by
    have hz := Nat.lt_pow_self (n := k) (a := 2) (by decide)
    dsimp [k, A] at *; omega
  have htar : (terms P).sum < A * h := by nlinarith [Nat.mul_le_mul_left A hh]
  have ex : ∃ i, A * h ≤ (terms i).sum := ⟨_, strict_sum.id_le _⟩
  have htop := Nat.find_spec ex
  have hfar : P < Nat.find ex := by by_contra! hle; have := strict_sum.monotone hle; omega
  let n := Nat.find ex - 1
  have hi : Nat.find ex = n + 1 := by dsimp [n]; omega
  have hp : (terms n).sum < A * h := lt_of_not_ge (Nat.find_min ex (m := n) (by omega))
  rw [hi] at htop
  have hP : P ≤ n := by omega
  have hNn : N ≤ n := (le_max_left _ _).trans hP
  have hMn : M ≤ n + 1 := (le_max_right _ _).trans (by omega : P ≤ n + 1)
  have hsize := hN n hNn
  have inc : next (terms n) < A := by
    by_contra! hl
    have := Nat.mul_le_mul_left h hl
    nlinarith
  have hu : (terms (n + 1)).sum < A * h + A := by rw [sum_succ]; omega
  have eqA : 2 ^ k = A + 1 := by dsimp [A]; have := Nat.two_pow_pos k; omega
  have qualify : Nat.digits 2 h <:+: Nat.digits 2 ((terms (n + 1)).sum + h) := by
    apply List.IsSuffix.isInfix
    refine (suffix_iff hh).2 ⟨k, Nat.div_eq_of_lt_le ?_ ?_⟩ <;> rw [eqA] <;> nlinarith
  have used : h ∈ terms (n + 1) := by
    by_contra hmiss
    have t := (step_spec (n + 1)).2.2.2 h hh hmiss qualify
    have f := hM (n + 1) hMn
    omega
  rcases mem_terms.mp used with rfl | ⟨i, _, he⟩
  · exact ⟨1, by decide, a_one⟩
  · exact ⟨i + 2, by change 1 ≤ i + 2; omega, (a_succ_succ i).trans he⟩

/-! ### Exact binary infix decomposition and unconditional no-late-suffix theorem -/

lemma digits_length_bounds {v : ℕ} (hv : 0 < v) :
    2 ^ (Nat.digits 2 v).length ≤ 2 * v ∧ v < 2 ^ (Nat.digits 2 v).length := by
  have hlen : (Nat.digits 2 v).length = Nat.log 2 v + 1 :=
    Nat.length_digits 2 v (by decide) hv.ne'
  rw [hlen]
  refine ⟨?_, Nat.lt_pow_succ_log_self (by decide) v⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hv.ne')

lemma ofDigits_append_mul (l₁ l₂ : List ℕ) :
    Nat.ofDigits 2 (l₁ ++ l₂) = Nat.ofDigits 2 l₁ + 2 ^ l₁.length * Nat.ofDigits 2 l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.length_cons, Nat.ofDigits_cons, ih, pow_succ']
    ring

lemma ofDigits_lt_two_pow (l : List ℕ) (hl : ∀ d ∈ l, d < 2) :
    Nat.ofDigits 2 l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have ha : a < 2 := hl a List.mem_cons_self
    have ht : Nat.ofDigits 2 t < 2 ^ t.length := ih (fun d hd => hl d (List.mem_cons_of_mem a hd))
    omega

lemma infix_decomp {S_val v : ℕ} (hv : 0 < v)
    (hinf : Nat.digits 2 v <:+: Nat.digits 2 (S_val + v)) :
    ∃ Q k L r : ℕ, 2 ^ L ≤ 2 * v ∧ v < 2 ^ L ∧ r < 2 ^ k ∧
      S_val + v = Q * 2 ^ (L + k) + 2 ^ k * v + r := by
  rcases hinf with ⟨l₁, l₂, heq⟩
  refine ⟨Nat.ofDigits 2 l₂, l₁.length, (Nat.digits 2 v).length, Nat.ofDigits 2 l₁,
    (digits_length_bounds hv).1, (digits_length_bounds hv).2, ?_, ?_⟩
  · apply ofDigits_lt_two_pow
    intro d hd
    have hd' : d ∈ Nat.digits 2 (S_val + v) := by
      rw [← heq]
      exact List.mem_append_left _ (List.mem_append_left _ hd)
    exact Nat.digits_lt_base (by decide) hd'
  · have hsum := congrArg (Nat.ofDigits 2) heq
    rw [Nat.ofDigits_digits, List.append_assoc, ofDigits_append_mul, ofDigits_append_mul,
      Nat.ofDigits_digits] at hsum
    rw [← hsum, pow_add]
    ring

lemma suffix_digits_prefix (L : ℕ) :
    ∀ m Q : ℕ, 0 < Q → m < 2 ^ L → Nat.digits 2 m <+: Nat.digits 2 (Q * 2 ^ L + m) := by
  induction L with
  | zero =>
    intro m Q _ hm
    have : m = 0 := by simp at hm; omega
    subst this
    simp
  | succ L ih =>
    intro m Q hQ hm
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hpos : Q * 2 ^ (L + 1) + m ≠ 0 := by positivity
      rw [Nat.digits_eq_cons_digits_div (by decide) hm0,
        Nat.digits_eq_cons_digits_div (by decide) hpos]
      have hmod : (Q * 2 ^ (L + 1) + m) % 2 = m % 2 := by
        rw [pow_succ, show Q * (2 ^ L * 2) + m = m + 2 * (Q * 2 ^ L) by ring]
        exact Nat.add_mul_mod_self_left m 2 (Q * 2 ^ L)
      have hdiv : (Q * 2 ^ (L + 1) + m) / 2 = Q * 2 ^ L + m / 2 := by
        rw [pow_succ, show Q * (2 ^ L * 2) + m = m + 2 * (Q * 2 ^ L) by ring,
          Nat.add_mul_div_left _ _ (by decide)]
        ring
      rw [hmod, hdiv]
      refine List.cons_prefix_cons.mpr ⟨rfl, ih (m / 2) Q hQ ?_⟩
      rw [pow_succ] at hm
      omega

lemma two_mul_sum_Ico (m : ℕ) : 2 * ∑ j ∈ Finset.Ico 1 m, j = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

lemma no_late_suffix_bound {n Q L : ℕ} (hQ : 1 ≤ Q) (hL1 : 2 ^ L ≤ 2 * next (terms n))
    (hL2 : next (terms n) < 2 ^ L) (hS : (terms n).sum = Q * 2 ^ L) :
    next (terms n) ≤ 4 * Q + 1 := by
  classical
  have hsub : Finset.Ico 1 (next (terms n)) ⊆ (terms n).toFinset := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [List.mem_toFinset]
    by_contra hmiss
    have hinf : Nat.digits 2 m <:+: Nat.digits 2 ((terms n).sum + m) := by
      rw [hS]
      exact (suffix_digits_prefix L m Q (by omega) (lt_trans hm.2 hL2)).isInfix
    have hle := (step_spec n).2.2.2 m (by omega) hmiss hinf
    omega
  have hsum_le : ∑ j ∈ Finset.Ico 1 (next (terms n)), j ≤ (terms n).sum := by
    calc ∑ j ∈ Finset.Ico 1 (next (terms n)), j
        ≤ ∑ j ∈ (terms n).toFinset, j := Finset.sum_le_sum_of_subset hsub
      _ = (terms n).sum := by simpa using List.sum_toFinset id (terms_nodup n)
  have htri := two_mul_sum_Ico (next (terms n))
  have hpos : 0 < next (terms n) := (step_spec n).1
  have hmul : next (terms n) * (next (terms n) - 1) ≤ 4 * Q * next (terms n) := by
    calc next (terms n) * (next (terms n) - 1)
        = 2 * ∑ j ∈ Finset.Ico 1 (next (terms n)), j := htri.symm
      _ ≤ 2 * (terms n).sum := Nat.mul_le_mul_left 2 hsum_le
      _ = 2 * (Q * 2 ^ L) := by rw [hS]
      _ = Q * (2 * 2 ^ L) := by ring
      _ ≤ Q * (2 * (2 * next (terms n))) := Nat.mul_le_mul_left Q (Nat.mul_le_mul_left 2 hL1)
      _ = 4 * Q * next (terms n) := by ring
  have hcancel : next (terms n) - 1 ≤ 4 * Q := by
    nlinarith
  omega

lemma no_late_suffix (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : ℕ,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → (terms n).sum ≠ Q * 2 ^ L := by
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp next_injective.nat_tendsto_atTop (4 * Q + 2)
  refine ⟨N, fun n hn L hL1 hL2 hS => ?_⟩
  have hb := no_late_suffix_bound hQ hL1 hL2 hS
  have hbig := hN n hn
  omega

lemma finite_max_bound (K : ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ q ≤ K, ∃ N, ∀ n ≥ N, P q n) :
    ∃ N, ∀ n ≥ N, ∀ q ≤ K, P q n := by
  induction K with
  | zero =>
    obtain ⟨N, hN⟩ := h 0 (le_refl 0)
    exact ⟨N, fun n hn q hq => by rw [Nat.le_zero.mp hq]; exact hN n hn⟩
  | succ K ih =>
    obtain ⟨N₁, hN₁⟩ := ih (fun q hq => h q (by omega))
    obtain ⟨N₂, hN₂⟩ := h (K + 1) (le_refl _)
    refine ⟨max N₁ N₂, fun n hn q hq => ?_⟩
    rcases Nat.lt_or_eq_of_le hq with hlt | rfl
    · exact hN₁ n ((le_max_left _ _).trans hn) q (by omega)
    · exact hN₂ n ((le_max_right _ _).trans hn)

/-! ### Adapted predecessor-interval collision engine (from PR #72959) -/

lemma pow_sub_succ (k : ℕ) : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
  have := Nat.two_pow_pos k
  rw [pow_succ]
  omega

lemma pow_sub_strict : StrictMono (fun k : ℕ => 2 ^ k - 1) :=
  strictMono_nat_of_lt_succ fun k => by rw [pow_sub_succ]; omega

lemma pow_eq_sub_add (k : ℕ) : 2 ^ k = (2 ^ k - 1) + 1 := by
  have := Nat.two_pow_pos k
  omega

lemma le_pow_sub (j : ℕ) : j ≤ 2 ^ j - 1 := by
  have h := Nat.lt_pow_self (n := j) (a := 2) (by decide)
  omega

lemma outside {u v : ℕ} (h : (terms u).sum < (terms v).sum) :
    (terms u).sum + next (terms u) ≤ (terms v).sum := by
  have huv : u < v := strict_sum.lt_iff_lt.mp h
  rw [← sum_succ]
  exact strict_sum.monotone huv

lemma prefix_depth_bounds {n k : ℕ} (hk : ((terms n).sum + next (terms n)) / 2 ^ k = next (terms n)) :
    (2 ^ k - 1) * next (terms n) ≤ (terms n).sum ∧
    (terms n).sum ≤ (2 ^ k - 1) * next (terms n) + (2 ^ k - 1) := by
  obtain ⟨lo, up⟩ := (Nat.div_eq_iff (Nat.two_pow_pos _)).1 hk
  rw [pow_eq_sub_add] at lo up
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (next (terms n))] at lo up
  omega

lemma collisionOne {a b c S_val p y U V : ℕ} (ha : 0 < a) (hb : b = 2 * a + 1)
    (hc : c = 2 * b + 1) (big : 100 * c ^ 6 < S_val) (hp : p = S_val / b) (hy : y = S_val / c)
    (hU : a * p ≤ U) (hU' : U ≤ a * p + a) (hV : b * y ≤ V) (hV' : V ≤ b * y + b) :
    U < V ∧ V < U + p := by
  have bpos : 0 < b := by omega
  have cpos : 0 < c := by omega
  have p1 : b * p ≤ S_val := by rw [hp, mul_comm]; exact Nat.div_mul_le_self _ _
  have p2 : S_val < b * p + b := by
    have r := Nat.mod_lt S_val bpos
    have e := Nat.mod_add_div S_val b
    rw [← hp] at e
    omega
  have y1 : c * y ≤ S_val := by rw [hy, mul_comm]; exact Nat.div_mul_le_self _ _
  have y2 : S_val < c * y + c := by
    have r := Nat.mod_lt S_val cpos
    have e := Nat.mod_add_div S_val c
    rw [← hy] at e
    omega
  have bump : b ^ 2 * c + (a + 1) * b * c ≤ S_val := by
    have h1 : b ^ 2 * c ≤ c ^ 3 := by
      calc b ^ 2 * c ≤ c ^ 2 * c := by gcongr; omega
        _ = c ^ 3 := by ring
    have h2 : (a + 1) * b * c ≤ c ^ 3 := by
      calc (a + 1) * b * c ≤ c * c * c := by gcongr <;> omega
        _ = c ^ 3 := by ring
    have h3 : c ^ 3 ≤ c ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have e1 : b ^ 2 = a * c + (a + 1) := by rw [hc, hb]; ring
  have e2 : (a + 1) * c = b ^ 2 + (3 * a + 2) := by rw [hc, hb]; ring
  constructor
  · by_contra! h
    have h0 := Nat.mul_le_mul_left (b * c) h
    have hu : b * c * U ≤ a * c * S_val + b * a * c := calc
      _ ≤ b * c * (a * p + a) := Nat.mul_le_mul_left _ hU'
      _ = a * c * (b * p) + b * a * c := by ring
      _ ≤ _ := by gcongr
    have hv : b ^ 2 * S_val < b * c * V + b ^ 2 * c := calc
      _ < b ^ 2 * (c * y + c) := Nat.mul_lt_mul_of_pos_left y2 (by positivity)
      _ = b * c * (b * y) + b ^ 2 * c := by ring
      _ ≤ _ := by gcongr
    nth_rw 1 [e1] at hv
    nlinarith only [h0, hu, hv, bump, Nat.zero_le (a * S_val)]
  · by_contra! h
    have h0 := Nat.mul_le_mul_left (b * c) h
    have hv : b * c * V ≤ b ^ 2 * S_val + b ^ 2 * c := calc
      _ ≤ b * c * (b * y + b) := Nat.mul_le_mul_left _ hV'
      _ = b ^ 2 * (c * y) + b ^ 2 * c := by ring
      _ ≤ _ := by gcongr
    have hu : (a + 1) * c * S_val < b * c * (U + p) + (a + 1) * b * c := calc
      _ < (a + 1) * c * (b * p + b) := Nat.mul_lt_mul_of_pos_left p2 (by positivity)
      _ = b * c * (a * p + p) + (a + 1) * b * c := by ring
      _ ≤ _ := by gcongr
    rw [e2] at hu
    nlinarith only [h0, hv, hu, bump, Nat.zero_le (a * S_val)]

lemma collisionTwo {a b c S_val p q y U W V : ℕ} (ha : 0 < a) (hb : b = 2 * a + 1)
    (hc : c = 2 * b + 1) (big : 100 * c ^ 6 < S_val) (hp : p = S_val / b) (hq : q = U / b)
    (hy : y = S_val / c) (hU : a * p ≤ U) (hU' : U ≤ a * p + a) (hW : a * q ≤ W)
    (hW' : W ≤ a * q + a) (hV : a * y ≤ V) (hV' : V ≤ a * y + a) :
    W < V ∧ V < W + q := by
  have bp : b * p ≤ S_val := by rw [hp]; exact Nat.mul_div_le _ _
  have bp' : S_val ≤ b * p + b := by
    have h := Nat.mod_add_div S_val b
    have := Nat.mod_lt S_val (show 0 < b by omega)
    rw [← hp] at h; omega
  have bq : b * q ≤ U := by rw [hq]; exact Nat.mul_div_le _ _
  have bq' : U ≤ b * q + b := by
    have h := Nat.mod_add_div U b
    have := Nat.mod_lt U (show 0 < b by omega)
    rw [← hq] at h; omega
  have cy : c * y ≤ S_val := by rw [hy]; exact Nat.mul_div_le _ _
  have cy' : S_val ≤ c * y + c := by
    have h := Nat.mod_add_div S_val c
    have := Nat.mod_lt S_val (show 0 < c by omega)
    rw [← hy] at h; omega
  have ac : a ≤ c := by omega
  have bc : b ≤ c := by omega
  have ac' : a + 1 ≤ c := by omega
  have large : 3 * c ^ 4 < S_val := lt_of_le_of_lt (by gcongr <;> omega) big
  have e1 : a ^ 2 * b * c ≤ c ^ 4 := by
    calc _ ≤ c ^ 2 * c * c := by gcongr
      _ = _ := by ring
  have e2 : a * b ^ 2 * c ≤ c ^ 4 := by
    calc _ ≤ c * c ^ 2 * c := by gcongr
      _ = _ := by ring
  have e3 : (a + 1) * c * b ^ 2 ≤ c ^ 4 := by
    calc _ ≤ c * c * c ^ 2 := by gcongr
      _ = _ := by ring
  have e4 : (a + 1) * c * a * b ≤ c ^ 4 := by
    calc _ ≤ c * c * c * c := by gcongr
      _ = _ := by ring
  constructor
  · by_contra! h
    have hleft : a * S_val ≤ c * V + a * c := by
      nlinarith only [Nat.mul_le_mul_left a cy', Nat.mul_le_mul_left c hV]
    have hright : b ^ 2 * W ≤ a ^ 2 * S_val + a ^ 2 * b + a * b ^ 2 := by
      nlinarith only [Nat.mul_le_mul_left (b ^ 2) hW', Nat.mul_le_mul_left (a * b) bq,
        Nat.mul_le_mul_left (a * b) hU', Nat.mul_le_mul_left (a ^ 2) bp]
    have iden : a * b ^ 2 * S_val = c * a ^ 2 * S_val + (a ^ 2 + a) * S_val := by rw [hc, hb]; ring
    have small := Nat.mul_le_mul_right S_val (show 1 ≤ a ^ 2 + a by omega)
    nlinarith only [Nat.mul_le_mul_left (b ^ 2) hleft, Nat.mul_le_mul_left c hright,
      Nat.mul_le_mul_left (b ^ 2 * c) h, iden, small, e1, e2, large]
  · by_contra! h
    have hleft : a * S_val ≤ b ^ 2 * q + b ^ 2 + a * b := by
      nlinarith only [Nat.mul_le_mul_left a bp', Nat.mul_le_mul_left b hU,
        Nat.mul_le_mul_left b bq']
    have hright : c * V ≤ a * S_val + a * c := by
      nlinarith only [Nat.mul_le_mul_left c hV', Nat.mul_le_mul_left a cy]
    have mid : (a + 1) * q ≤ V := by nlinarith only [hW, h]
    have iden : (a + 1) * c * a * S_val = b ^ 2 * a * S_val + a * (3 * a + 2) * S_val := by
      rw [hc, hb]; ring
    have small := Nat.mul_le_mul_right S_val (show 1 ≤ a * (3 * a + 2) from Nat.mul_pos ha (by omega))
    nlinarith only [Nat.mul_le_mul_left ((a + 1) * c) hleft, Nat.mul_le_mul_left (b ^ 2) hright,
      Nat.mul_le_mul_left (b ^ 2 * c) mid, iden, small, e2, e3, e4, large]


lemma predecessor_infix {j r : ℕ} (hjr : j < r) (H : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (terms n).sum ≤ (2 ^ j - 1) * next (terms n) + (2 ^ j - 1) →
      ∃ i : ℕ, H ≤ i ∧ i < n ∧ next (terms i) = (terms n).sum / (2 ^ r - 1) ∧
        (terms i).sum < (2 ^ r - 1) * next (terms i) := by
  have hr : 0 < 2 ^ r - 1 := pow_sub_strict (show 0 < r by omega)
  have hAr : 2 ^ j - 1 < 2 ^ r - 1 := pow_sub_strict hjr
  obtain ⟨N, hN⟩ :=
    Filter.tendsto_atTop_atTop.mp next_injective.nat_tendsto_atTop ((2 ^ j - 1) + 1)
  refine ⟨max N ((2 ^ r - 1) * ((terms H).sum + (2 ^ r - 1) + 3)), ?_⟩
  intro n hn hup
  let y := (terms n).sum / (2 ^ r - 1)
  have hy : (terms H).sum + (2 ^ r - 1) + 3 ≤ y := (Nat.le_div_iff_mul_le hr).2 (by
    rw [Nat.mul_comm]
    exact (le_max_right _ _).trans (hn.trans (strict_sum.id_le n)))
  have hbg : 2 ^ j - 1 < next (terms n) := hN n ((le_max_left _ _).trans hn)
  have hsmall : y < next (terms n) := by
    apply (Nat.div_lt_iff_lt_mul hr).2
    nlinarith [Nat.mul_le_mul_left (next (terms n)) (show (2 ^ j - 1) + 1 ≤ 2 ^ r - 1 by omega)]
  have hdiv := Nat.div_add_mod (terms n).sum (2 ^ r - 1)
  change (2 ^ r - 1) * y + (terms n).sum % (2 ^ r - 1) = (terms n).sum at hdiv
  have hrem := Nat.mod_lt (terms n).sum hr
  have hx : Nat.digits 2 y <:+: Nat.digits 2 ((terms n).sum + y) := by
    apply List.IsSuffix.isInfix
    refine (suffix_iff (by omega)).2 ⟨r, Nat.div_eq_of_lt_le ?_ ?_⟩ <;>
      rw [pow_eq_sub_add] <;> nlinarith [Nat.zero_le ((terms n).sum % (2 ^ r - 1))]
  have used : y ∈ terms n := by
    by_contra hu
    have := (step_spec n).2.2.2 y (by omega) hu hx
    omega
  rcases mem_terms.mp used with h | ⟨i, hin, hi⟩
  · omega
  · refine ⟨i, ?_, hin, hi, ?_⟩
    · by_contra! h
      have hle := strict_sum.monotone (Nat.succ_le_of_lt h)
      rw [sum_succ, hi] at hle
      omega
    · have he := strict_sum.monotone (Nat.succ_le_of_lt hin)
      rw [sum_succ, hi] at he
      rw [hi]
      omega

/-! ### Unconditional 3x floor and r = 0 eliminations (Block 1) -/

lemma no_late_pow2_r0 (Q k : ℕ) (hQ : 1 ≤ Q) (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : ℕ,
      2 ^ L = 2 * next (terms n) →
      (terms n).sum + next (terms n) ≠ Q * 2 ^ (L + k) + 2 ^ k * next (terms n) := by
  classical
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp next_injective.nat_tendsto_atTop
    (2 * (Q * 2 ^ (k + 1) + 2 ^ k) + 2)
  refine ⟨N, fun n hn L hL hsum => ?_⟩
  have hxpos : 0 < next (terms n) := (step_spec n).1
  have _ : 1 ≤ k := hk
  cases L with
  | zero =>
    simp at hL
    omega
  | succ L' =>
    have hL' : 2 ^ L' = next (terms n) := by
      rw [pow_succ'] at hL
      omega
    have hk2 : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ (L' + 1 + k) = 2 ^ (k + 1) * 2 ^ L' := by
      rw [show L' + 1 + k = (k + 1) + L' by omega, pow_add]
    have hpowk : 2 ^ k * 2 ^ L' = (2 ^ k - 1) * 2 ^ L' + 2 ^ L' := by
      calc 2 ^ k * 2 ^ L'
          = (2 ^ k - 1 + 1) * 2 ^ L' := by rw [Nat.sub_add_cancel hk2]
        _ = (2 ^ k - 1) * 2 ^ L' + 2 ^ L' := by ring
    have hS : (terms n).sum = (Q * 2 ^ (k + 1) + (2 ^ k - 1)) * 2 ^ L' := by
      have h1 : (terms n).sum + 2 ^ L' =
          Q * (2 ^ (k + 1) * 2 ^ L') + ((2 ^ k - 1) * 2 ^ L' + 2 ^ L') := by
        rw [← hpow, ← hpowk, hL']
        exact hsum
      have h2 : (terms n).sum = Q * (2 ^ (k + 1) * 2 ^ L') + (2 ^ k - 1) * 2 ^ L' := by omega
      rw [h2]
      ring
    let Q' := Q * 2 ^ (k + 1) + (2 ^ k - 1)
    have hQ'pos : 0 < Q' := by
      dsimp [Q']
      have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
      nlinarith
    have hsub : Finset.Ico 1 (next (terms n)) ⊆ (terms n).toFinset := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [List.mem_toFinset]
      by_contra hmiss
      have hinf : Nat.digits 2 m <:+: Nat.digits 2 ((terms n).sum + m) := by
        rw [hS]
        exact (suffix_digits_prefix L' m Q' hQ'pos (by omega)).isInfix
      have hle := (step_spec n).2.2.2 m (by omega) hmiss hinf
      omega
    have hsum_le : ∑ j ∈ Finset.Ico 1 (next (terms n)), j ≤ (terms n).sum := by
      calc ∑ j ∈ Finset.Ico 1 (next (terms n)), j
          ≤ ∑ j ∈ (terms n).toFinset, j := Finset.sum_le_sum_of_subset hsub
        _ = (terms n).sum := by simpa using List.sum_toFinset id (terms_nodup n)
    have htri := two_mul_sum_Ico (next (terms n))
    have hmul : next (terms n) * (next (terms n) - 1) ≤ 2 * Q' * next (terms n) := by
      calc next (terms n) * (next (terms n) - 1)
          = 2 * ∑ j ∈ Finset.Ico 1 (next (terms n)), j := htri.symm
        _ ≤ 2 * (terms n).sum := Nat.mul_le_mul_left 2 hsum_le
        _ = 2 * (Q' * 2 ^ L') := by rw [hS]
        _ = 2 * Q' * next (terms n) := by rw [hL']; ring
    have hcancel : next (terms n) - 1 ≤ 2 * Q' := by nlinarith
    have hbig := hN n hn
    have hQ'le : Q' ≤ Q * 2 ^ (k + 1) + 2 ^ k := by dsimp [Q']; omega
    omega

lemma sum_eq_next_impossible {n : ℕ} (hsum : (terms n).sum = next (terms n))
    (hx : 4 ≤ next (terms n)) : False := by
  let m := next (terms n) - 1
  have hm_pos : 0 < m := by omega
  have hdiv : ((terms n).sum + m) / 2 ^ 1 = m := by omega
  have hinf : Nat.digits 2 m <:+: Nat.digits 2 ((terms n).sum + m) :=
    ((suffix_iff hm_pos).2 ⟨1, hdiv⟩).isInfix
  have hmem : m ∈ terms n := by
    by_contra hmiss
    have hle := (step_spec n).2.2.2 m hm_pos hmiss hinf
    omega
  rcases mem_terms.1 hmem with hm2 | ⟨i, hi, him⟩
  · omega
  · have hle : (terms i).sum + next (terms i) ≤ (terms n).sum := by
      rw [← sum_succ]
      exact strict_sum.monotone (by omega : i + 1 ≤ n)
    have h0 : 2 ≤ (terms i).sum := by
      have : (terms 0).sum ≤ (terms i).sum := strict_sum.monotone (Nat.zero_le i)
      have h0eq : (terms 0).sum = 2 := by decide
      omega
    omega

lemma lt_three_mul_implies_succ {n : ℕ} (hn : 1 ≤ n) (hx : 10 ≤ next (terms n))
    (hlt : (terms n).sum < 3 * next (terms n)) : (terms n).sum = next (terms n) + 1 := by
  have hle : next (terms n) ≤ (terms n).sum := next_le_sum hn
  obtain ⟨Q, k, L, r, hL1, hL2, hr, hdecomp⟩ :=
    infix_decomp (step_spec n).1 (step_spec n).2.2.1
  by_cases hk0 : k = 0
  · subst hk0
    have hr0 : r = 0 := by simp at hr; exact hr
    subst hr0
    simp only [Nat.add_zero, pow_zero, one_mul] at hdecomp
    have hS : (terms n).sum = Q * 2 ^ L := by omega
    rcases Nat.eq_zero_or_pos Q with rfl | hQpos
    · simp at hS; omega
    · have hQ3 : Q ≤ 2 := by
        by_contra! hQ3
        have : 3 * 2 ^ L ≤ Q * 2 ^ L := Nat.mul_le_mul_right _ hQ3
        omega
      have hb := no_late_suffix_bound hQpos hL1 hL2 hS
      omega
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    by_cases hQ0 : Q = 0
    · subst hQ0
      by_cases hk2 : 2 ≤ k
      · have h2k : 4 ≤ 2 ^ k := by
          calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
        have : 4 * next (terms n) ≤ 2 ^ k * next (terms n) := Nat.mul_le_mul_right _ h2k
        omega
      · have hk1eq : k = 1 := by omega
        subst hk1eq
        have hr2 : r < 2 := by simpa using hr
        have hS : (terms n).sum = next (terms n) + r := by omega
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exfalso
          exact sum_eq_next_impossible (by omega) (by omega)
        · omega
    · have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
      have hpow : 2 * 2 ^ L ≤ 2 ^ (L + k) := by
        rw [pow_add, mul_comm (2 ^ L)]
        exact Nat.mul_le_mul_right (2 ^ L) h2k
      have hQterm : 2 * 2 ^ L ≤ Q * 2 ^ (L + k) := by nlinarith
      have hxterm : 2 * next (terms n) ≤ 2 ^ k * next (terms n) :=
        Nat.mul_le_mul_right _ h2k
      omega

lemma pred_three_succ {n : ℕ} (hsucc : (terms n).sum = next (terms n) + 1)
    (hS : 33 ≤ (terms n).sum) :
    ∃ i < n, next (terms i) = (terms n).sum / 3 ∧ (terms i).sum = (terms n).sum / 3 + 1 := by
  let y := (terms n).sum / 3
  have hy_lo : 11 ≤ y := by omega
  have hy_lt : y < next (terms n) := by omega
  have hdiv : ((terms n).sum + y) / 2 ^ 2 = y := by omega
  have hinf : Nat.digits 2 y <:+: Nat.digits 2 ((terms n).sum + y) :=
    ((suffix_iff (by omega : 0 < y)).2 ⟨2, hdiv⟩).isInfix
  have hmem : y ∈ terms n := by
    by_contra hmiss
    have hle := (step_spec n).2.2.2 y (by omega) hmiss hinf
    omega
  rcases mem_terms.1 hmem with hy2 | ⟨i, hi, hiy⟩
  · omega
  · have hi1 : 1 ≤ i := by
      by_contra! hi0
      have hi0eq : i = 0 := by omega
      subst hi0eq
      have hnext0 : next (terms 0) ≤ 1 :=
        (step_spec 0).2.2.2 1 (by decide) (by decide) (by decide)
      omega
    have hSi_le : (terms i).sum + y ≤ (terms n).sum := by
      rw [← hiy, ← sum_succ]
      exact strict_sum.monotone (by omega : i + 1 ≤ n)
    have hSi_lt : (terms i).sum < 3 * next (terms i) := by rw [hiy]; omega
    have hSi_succ := lt_three_mul_implies_succ hi1 (by rw [hiy]; omega) hSi_lt
    exact ⟨i, hi, hiy, by rw [hSi_succ, hiy]⟩

lemma v_ge_two_y_add_one {n : ℕ} (hS : 200 ≤ (terms n).sum)
    (hsucc : (terms n).sum = next (terms n) + 1) :
    ∃ i_v < n, next (terms i_v) = (terms n).sum / 7 ∧
      2 * ((terms n).sum / 3) + 1 ≤ (terms i_v).sum ∧
      (terms i_v).sum + (terms n).sum / 7 ≤ (terms n).sum := by
  have hS33 : 33 ≤ (terms n).sum := by omega
  obtain ⟨i_y, hiy_lt, hiy_next, hiy_sum⟩ := pred_three_succ hsucc hS33
  have hiy33 : 33 ≤ (terms i_y).sum := by omega
  have hiy_succ : (terms i_y).sum = next (terms i_y) + 1 := by rw [hiy_sum, hiy_next]
  obtain ⟨i_u, hiu_lt, hiu_next, hiu_sum⟩ := pred_three_succ hiy_succ hiy33
  let y := (terms n).sum / 3
  let u := (terms i_y).sum / 3
  let v := (terms n).sum / 7
  have hv28 : 28 ≤ v := by dsimp [v]; omega
  have hv_lt : v < next (terms n) := by dsimp [v]; omega
  have hdiv : ((terms n).sum + v) / 2 ^ 3 = v := by dsimp [v]; omega
  have hinf : Nat.digits 2 v <:+: Nat.digits 2 ((terms n).sum + v) :=
    ((suffix_iff (by omega : 0 < v)).2 ⟨3, hdiv⟩).isInfix
  have hmem : v ∈ terms n := by
    by_contra hmiss
    have hle := (step_spec n).2.2.2 v (by omega) hmiss hinf
    omega
  rcases mem_terms.1 hmem with hv2 | ⟨i_v, hiv_lt, hiv_next⟩
  · omega
  · have hiv1 : 1 ≤ i_v := by
      by_contra! hiv0
      have hiv0eq : i_v = 0 := by omega
      subst hiv0eq
      have hnext0 : next (terms 0) ≤ 1 :=
        (step_spec 0).2.2.2 1 (by decide) (by decide) (by decide)
      omega
    have hiv_ge : v ≤ (terms i_v).sum := by
      rw [← hiv_next]
      exact next_le_sum hiv1
    have hiv_le : (terms i_v).sum + v ≤ (terms n).sum := by
      rw [← hiv_next, ← sum_succ]
      exact strict_sum.monotone (by omega : i_v + 1 ≤ n)
    have hne_u : (terms i_v).sum ≠ (terms i_u).sum := by
      intro heq
      have hi_eq : i_v = i_u := strict_sum.injective heq
      have : v = u := by rw [← hiv_next, hi_eq, hiu_next]
      dsimp [v, u] at this
      omega
    have hne_y : (terms i_v).sum ≠ (terms i_y).sum := by
      intro heq
      have hi_eq : i_v = i_y := strict_sum.injective heq
      have : v = y := by rw [← hiv_next, hi_eq, hiy_next]
      dsimp [v, y] at this
      omega
    have hgt_y : (terms i_y).sum < (terms i_v).sum := by
      by_contra! hle_y
      have hlt_y : (terms i_v).sum < (terms i_y).sum := lt_of_le_of_ne hle_y hne_y
      by_cases hlt_u : (terms i_v).sum < (terms i_u).sum
      · have hout := outside hlt_u
        rw [hiv_next, hiu_sum] at hout
        dsimp [u, v] at hout hiv_ge
        omega
      · have hgt_u : (terms i_u).sum < (terms i_v).sum := by omega
        have hout1 := outside hgt_u
        have hout2 := outside hlt_y
        rw [hiu_next, hiu_sum] at hout1
        rw [hiv_next, hiy_sum] at hout2
        dsimp [u, v] at hout1 hout2
        omega
    have hout := outside hgt_y
    rw [hiy_next, hiy_sum] at hout
    exact ⟨i_v, hiv_lt, hiv_next, by omega, hiv_le⟩

lemma pow2_eq_of_lt_two_mul {a b : ℕ} (ha : 2 ^ a < 2 * 2 ^ b) (hb : 2 ^ b < 2 * 2 ^ a) :
    2 ^ a = 2 ^ b := by
  rcases lt_trichotomy a b with h | rfl | h
  · have hle : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ'] at hle
    omega
  · rfl
  · have hle : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ'] at hle
    omega

lemma S_ratio_band {n : ℕ} (hS : 200 ≤ (terms n).sum)
    (hsucc : (terms n).sum = next (terms n) + 1) :
    let T := (terms n).sum
    let P := 2 ^ ((Nat.digits 2 T).length - 1)
    P ≤ T ∧ T < 2 * P ∧ 7 * P ≤ 5 * T + 12 ∧ 11 * T ≤ 21 * P + 28 := by
  intro T P
  have hT200 : 200 ≤ T := hS
  obtain ⟨hdig1, hdig2⟩ := digits_length_bounds (by omega : 0 < T)
  have hlen8 : 8 ≤ (Nat.digits 2 T).length := by
    by_contra! hlt
    have hpow : 2 ^ (Nat.digits 2 T).length ≤ 2 ^ 7 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h128 : 2 ^ 7 = 128 := by decide
    omega
  have h2P : 2 ^ (Nat.digits 2 T).length = 2 * P := by
    dsimp [P]
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hPT : P ≤ T ∧ T < 2 * P := by omega
  obtain ⟨i_v, _, hiv_next, hiv_lo, hiv_hi⟩ := v_ge_two_y_add_one hS hsucc
  let v := T / 7
  have hv_next : next (terms i_v) = v := hiv_next
  have hv28 : 28 ≤ v := by dsimp [v]; omega
  obtain ⟨Q', k', Lv, rv, hLv1, hLv2, hrv, hdecomp⟩ :=
    infix_decomp (step_spec i_v).1 (step_spec i_v).2.2.1
  rw [hv_next] at hLv1 hLv2 hdecomp
  have hQ'1_k1 : 1 ≤ Q' ∧ k' = 1 := by
    by_cases hk0 : k' = 0
    · subst hk0
      have hrv0 : rv = 0 := by simp at hrv; exact hrv
      subst hrv0
      simp only [Nat.add_zero, pow_zero, one_mul] at hdecomp
      have hSv : (terms i_v).sum = Q' * 2 ^ Lv := by omega
      have hlt7 : Q' * 2 ^ Lv < 7 * 2 ^ Lv := by omega
      have hQ7 : Q' < 7 := by nlinarith
      rcases Nat.eq_zero_or_pos Q' with rfl | hQ'pos
      · simp at hSv; omega
      · have hb := no_late_suffix_bound hQ'pos (by rw [hv_next]; exact hLv1)
          (by rw [hv_next]; exact hLv2) hSv
        rw [hv_next] at hb
        omega
    · have hk1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr hk0
      by_cases hQ0 : Q' = 0
      · subst hQ0
        by_cases hk3 : 3 ≤ k'
        · have h2k : 8 ≤ 2 ^ k' := by
            calc 8 = 2 ^ 3 := rfl
              _ ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) hk3
          have : 8 * v ≤ 2 ^ k' * v := Nat.mul_le_mul_right _ h2k
          omega
        · by_cases hk2 : k' = 2
          · subst hk2
            have : rv < 4 := by simpa using hrv
            omega
          · have hk1eq : k' = 1 := by omega
            subst hk1eq
            have : rv < 2 := by simpa using hrv
            omega
      · have hQ1 : 1 ≤ Q' := Nat.one_le_iff_ne_zero.mpr hQ0
        by_cases hk2 : 2 ≤ k'
        · have h2k : 4 ≤ 2 ^ k' := by
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) hk2
          have hpow : 4 * 2 ^ Lv ≤ 2 ^ (Lv + k') := by
            rw [pow_add, mul_comm (2 ^ Lv)]
            exact Nat.mul_le_mul_right (2 ^ Lv) h2k
          have hQterm : 4 * v + 4 ≤ Q' * 2 ^ (Lv + k') := by nlinarith
          have hvterm : 4 * v ≤ 2 ^ k' * v := Nat.mul_le_mul_right _ h2k
          omega
        · exact ⟨hQ1, by omega⟩
  obtain ⟨hQ1, hk1⟩ := hQ'1_k1
  subst hk1
  have hrv2 : rv < 2 := by simpa using hrv
  have hSv_eq : (terms i_v).sum = Q' * 2 ^ (Lv + 1) + v + rv := by omega
  have h711 : 7 * P ≤ 5 * T + 12 ∧ 11 * T ≤ 21 * P + 28 := by
    by_cases h4v : 4 * v < P
    · have hpow_eq : 2 ^ (Lv + 2) = P := by
        apply pow2_eq_of_lt_two_mul
        · rw [pow_add]
          have : 2 ^ 2 = 4 := by decide
          omega
        · have : 2 ^ (Lv + 2) = 4 * 2 ^ Lv := by rw [pow_add]; ring
          omega
      have h2Lv1 : 2 * 2 ^ (Lv + 1) = P := by
        rw [← hpow_eq, pow_add, pow_add]
        ring
      have h2Sv : 2 * (terms i_v).sum = Q' * P + 2 * v + 2 * rv := by
        calc 2 * (terms i_v).sum
            = 2 * (Q' * 2 ^ (Lv + 1) + v + rv) := by rw [hSv_eq]
          _ = Q' * (2 * 2 ^ (Lv + 1)) + 2 * v + 2 * rv := by ring
          _ = Q' * P + 2 * v + 2 * rv := by rw [h2Lv1]
      have hQ2 : Q' = 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt2 | hgt2
        · have hQeq1 : Q' = 1 := by omega
          subst hQeq1
          omega
        · have h3P : 3 * P ≤ Q' * P := Nat.mul_le_mul_right _ hgt2
          omega
      subst hQ2
      have hSv_P : (terms i_v).sum = P + v + rv := by omega
      omega
    · have hP4v : P ≤ 4 * v := by omega
      have hpow_eq : 2 ^ (Lv + 1) = P := by
        apply pow2_eq_of_lt_two_mul
        · have : 2 ^ (Lv + 1) = 2 * 2 ^ Lv := by rw [pow_succ']
          omega
        · have : 2 ^ (Lv + 1) = 2 * 2 ^ Lv := by rw [pow_succ']
          omega
      rw [hpow_eq] at hSv_eq
      have hQ1eq : Q' = 1 := by
        by_contra hne
        have hQ2 : 2 ≤ Q' := by omega
        have h2P_le : 2 * P ≤ Q' * P := Nat.mul_le_mul_right _ hQ2
        omega
      subst hQ1eq
      omega
  exact ⟨hPT.1, hPT.2, h711.1, h711.2⟩

lemma three_mul_le_sum :
    ∃ N : ℕ, ∀ n ≥ N, 3 * next (terms n) ≤ (terms n).sum := by
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp next_injective.nat_tendsto_atTop 10
  refine ⟨max N₁ 2000, fun n hn => ?_⟩
  by_contra! hlt
  have hn1 : 1 ≤ n := by omega
  have hx10 : 10 ≤ next (terms n) := hN₁ n (le_trans (le_max_left _ _) hn)
  have hS2000 : 2000 ≤ (terms n).sum := by
    have h_id : n ≤ (terms n).sum := strict_sum.id_le n
    omega
  have hsucc := lt_three_mul_implies_succ hn1 hx10 hlt
  have hS33 : 33 ≤ (terms n).sum := by omega
  obtain ⟨n₁, _, hxn1, hSn1⟩ := pred_three_succ hsucc hS33
  have hSn1_lo : 667 ≤ (terms n₁).sum := by omega
  have hSn1_33 : 33 ≤ (terms n₁).sum := by omega
  have hSn1_succ : (terms n₁).sum = next (terms n₁) + 1 := by rw [hSn1, hxn1]
  obtain ⟨n₂, _, hxn2, hSn2⟩ := pred_three_succ hSn1_succ hSn1_33
  have hSn2_lo : 223 ≤ (terms n₂).sum := by omega
  have hSn2_succ : (terms n₂).sum = next (terms n₂) + 1 := by rw [hSn2, hxn2]
  have hS200 : 200 ≤ (terms n).sum := by omega
  have hSn1_200 : 200 ≤ (terms n₁).sum := by omega
  have hSn2_200 : 200 ≤ (terms n₂).sum := by omega
  obtain ⟨hP0_lo, hP0_hi, h7P0, h11S0⟩ := S_ratio_band hS200 hsucc
  obtain ⟨hP1_lo, hP1_hi, h7P1, _⟩ := S_ratio_band hSn1_200 hSn1_succ
  obtain ⟨hP2_lo, hP2_hi, h7P2, _⟩ := S_ratio_band hSn2_200 hSn2_succ
  set len₀ := (Nat.digits 2 (terms n).sum).length
  have hlen11 : 11 ≤ len₀ := by
    by_contra! hlt11
    have hpow : 2 ^ len₀ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1024 : 2 ^ 10 = 1024 := by decide
    have hdig := (digits_length_bounds (by omega : 0 < (terms n).sum)).2
    change (terms n).sum < 2 ^ len₀ at hdig
    omega
  let M := 2 ^ (len₀ - 4)
  have hP0_eq : 2 ^ (len₀ - 1) = 8 * M := by
    dsimp [M]
    rw [show len₀ - 1 = (len₀ - 4) + 3 by omega, pow_add]
    ring
  have hM126 : 126 ≤ M := by omega
  by_cases hmid : 4 * M ≤ (terms n₁).sum
  · have hP1_eq : 2 ^ ((Nat.digits 2 (terms n₁).sum).length - 1) = 4 * M := by
      have h4M_pow : 4 * M = 2 ^ (len₀ - 2) := by
        dsimp [M]
        rw [show len₀ - 2 = (len₀ - 4) + 2 by omega, pow_add]
        ring
      rw [h4M_pow]
      apply pow2_eq_of_lt_two_mul
      · rw [← h4M_pow]; omega
      · rw [← h4M_pow]; omega
    rw [hP0_eq] at h11S0
    rw [hP1_eq] at h7P1
    omega
  · have hP2_eq : 2 ^ ((Nat.digits 2 (terms n₂).sum).length - 1) = M := by
      rw [hP0_eq] at h7P0
      apply pow2_eq_of_lt_two_mul
      · dsimp [M] at *; omega
      · dsimp [M] at *; omega
    rw [hP2_eq] at h7P2
    omega

lemma no_late_Q1_k1_r0_hi :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : ℕ,
      2 ^ L < 2 * next (terms n) → next (terms n) < 2 ^ L →
      2 * 2 ^ L + 4 < 3 * next (terms n) →
      (terms n).sum + next (terms n) ≠ 2 ^ (L + 1) + 2 * next (terms n) := by
  obtain ⟨N₃, hN₃⟩ := three_mul_le_sum
  let M := max 2 ((terms N₃).sum + 2)
  obtain ⟨N_big, hN_big⟩ := Filter.tendsto_atTop_atTop.mp next_injective.nat_tendsto_atTop (M + 1)
  refine ⟨max N₃ N_big, fun n hn L _ hL2 hhi hsum => ?_⟩
  have hxbig : M + 1 ≤ next (terms n) := hN_big n (le_trans (le_max_right _ _) hn)
  have hS : (terms n).sum = 2 ^ (L + 1) + next (terms n) := by omega
  let m := next (terms n) - 1
  have hm_ge : M ≤ m := by dsimp [m]; omega
  have hm_pos : 0 < m := by dsimp [m, M] at *; omega
  have hm_lt : m < 2 ^ L := by dsimp [m]; omega
  have hsum_m : (terms n).sum + m = 2 ^ (L + 1) + 2 * m + 1 := by
    dsimp [m]; rw [hS]; omega
  have hdiv : ((terms n).sum + m) / 2 ^ 1 = 1 * 2 ^ L + m := by
    rw [hsum_m, pow_succ']
    omega
  have hpref : Nat.digits 2 m <+: (Nat.digits 2 ((terms n).sum + m)).drop 1 := by
    rw [← binary_drop, hdiv]
    exact suffix_digits_prefix L m 1 (by decide) hm_lt
  have hinf : Nat.digits 2 m <:+: Nat.digits 2 ((terms n).sum + m) :=
    hpref.isInfix.trans (List.drop_suffix 1 _).isInfix
  have hmem : m ∈ terms n := by
    by_contra hmiss
    have hle := (step_spec n).2.2.2 m hm_pos hmiss hinf
    dsimp [m] at hle
    omega
  have hm_ne2 : m ≠ 2 := by
    have h0le : (terms 0).sum ≤ (terms N₃).sum := strict_sum.monotone (Nat.zero_le N₃)
    have h0eq : (terms 0).sum = 2 := by decide
    dsimp [M] at hm_ge
    omega
  rcases mem_terms.1 hmem with hm2 | ⟨i, hi, him⟩
  · exact absurd hm2 hm_ne2
  · have hiN3 : N₃ ≤ i := by
      by_contra! hlt
      have hle : (terms i).sum + next (terms i) ≤ (terms N₃).sum := by
        rw [← sum_succ]
        exact strict_sum.monotone (by omega : i + 1 ≤ N₃)
      have hpos : 0 < (terms i).sum := (step_exists i).2.1
      dsimp [M] at hm_ge
      omega
    have h3m : 3 * m ≤ (terms i).sum := by
      rw [← him]
      exact hN₃ i hiN3
    have hSi_le : (terms i).sum + m ≤ (terms n).sum := by
      rw [← him, ← sum_succ]
      exact strict_sum.monotone (by omega : i + 1 ≤ n)
    have h2L : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
    omega

/-! ### Unconditional [3.6, 7) gap booster (Block 2) -/

lemma pow2_eq_of_bounds {a b : ℕ} (h1 : 2 ^ a < 2 * 2 ^ b) (h2 : 2 ^ b < 2 * 2 ^ a) :
    2 ^ a = 2 ^ b := by
  rcases lt_trichotomy a b with h | rfl | h
  · have : 2 * 2 ^ a ≤ 2 ^ b := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) h
    omega
  · rfl
  · have : 2 * 2 ^ b ≤ 2 ^ a := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) h
    omega

lemma classify_36_to_7 (h36 : ∃ N₀ : ℕ, ∀ n ≥ N₀, 18 * next (terms n) ≤ 5 * (terms n).sum) :
    ∃ N : ℕ, ∀ n ≥ N, (terms n).sum < 7 * next (terms n) →
      ∃ Q L r : ℕ, (Q = 1 ∨ Q = 2) ∧ 2 ^ L ≤ 2 * next (terms n) ∧
        next (terms n) < 2 ^ L ∧ r < 2 ∧
        (terms n).sum = Q * 2 ^ (L + 1) + next (terms n) + r := by
  obtain ⟨N₀, hN₀⟩ := h36
  have hsuf_all : ∃ N_suf, ∀ n ≥ N_suf, ∀ Q ≤ 6, 1 ≤ Q → ∀ L,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → (terms n).sum ≠ Q * 2 ^ L := by
    apply finite_max_bound 6
    intro Q _
    by_cases hQ : 1 ≤ Q
    · obtain ⟨N, hN⟩ := no_late_suffix Q hQ
      exact ⟨N, fun n hn _ => hN n hn⟩
    · exact ⟨0, fun _ _ hQ' => by omega⟩
  obtain ⟨N_suf, hN_suf⟩ := hsuf_all
  obtain ⟨N_big, hN_big⟩ := Filter.tendsto_atTop_atTop.mp next_injective.nat_tendsto_atTop 10
  refine ⟨max N₀ (max N_suf (max N_big 1)), fun n hn hlt => ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hns : N_suf ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnb : N_big ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hx10 : 10 ≤ next (terms n) := hN_big n hnb
  have h36n : 18 * next (terms n) ≤ 5 * (terms n).sum := hN₀ n hn0
  have hpos : 0 < next (terms n) := (step_spec n).1
  obtain ⟨Q, k, L, r, hL1, hL2, hr, heq⟩ := infix_decomp hpos (step_spec n).2.2.1
  rcases k with _ | (_ | (_ | k))
  · exfalso
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp only [add_zero, pow_zero, one_mul] at heq
    have hS : (terms n).sum = Q * 2 ^ L := by omega
    have hSpos : 0 < (terms n).sum := (step_exists n).2.1
    have hQ1 : 1 ≤ Q := by
      by_contra hQ0
      have hQz : Q = 0 := by omega
      subst hQz
      simp at hS
      omega
    have hQ6 : Q ≤ 6 := by
      have : Q * next (terms n) < Q * 2 ^ L := Nat.mul_lt_mul_of_pos_left hL2 hQ1
      nlinarith
    exact hN_suf n hns Q hQ6 hQ1 L hL1 hL2 hS
  · have hr1 : r < 2 := by simpa using hr
    have heq1 : (terms n).sum = Q * 2 ^ (L + 1) + next (terms n) + r := by
      simp at heq
      omega
    rcases Nat.lt_trichotomy Q 1 with hQ0 | rfl | hQ2
    · have hQz : Q = 0 := by omega
      subst hQz
      simp at heq1
      omega
    · exact ⟨1, L, r, Or.inl rfl, hL1, hL2, hr1, heq1⟩
    · rcases eq_or_lt_of_le (by omega : 2 ≤ Q) with rfl | hQ3
      · exact ⟨2, L, r, Or.inr rfl, hL1, hL2, hr1, heq1⟩
      · exfalso
        have h2L : 2 * next (terms n) + 2 ≤ 2 ^ (L + 1) := by
          rw [pow_succ]
          omega
        nlinarith
  · exfalso
    have hr2 : r < 4 := by norm_num at hr; exact hr
    have heq2 : (terms n).sum = Q * 2 ^ (L + 2) + 3 * next (terms n) + r := by
      norm_num at heq
      omega
    by_cases hQ0 : Q = 0
    · subst hQ0
      simp at heq2
      omega
    · have hQ1 : 1 ≤ Q := by omega
      have h4L : 4 * next (terms n) + 4 ≤ 2 ^ (L + 2) := by
        rw [pow_add]
        norm_num
        omega
      nlinarith
  · exfalso
    have h2k : 8 ≤ 2 ^ (k + 1 + 1 + 1) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (k + 1 + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 8 * next (terms n) ≤ 2 ^ (k + 1 + 1 + 1) * next (terms n) :=
      Nat.mul_le_mul_right _ h2k
    omega

lemma pred_seven_classified {M : ℕ}
    (hclass : ∀ m ≥ M, (terms m).sum < 7 * next (terms m) →
      ∃ Q L r : ℕ, (Q = 1 ∨ Q = 2) ∧ 2 ^ L ≤ 2 * next (terms m) ∧
        next (terms m) < 2 ^ L ∧ r < 2 ∧
        (terms m).sum = Q * 2 ^ (L + 1) + next (terms m) + r)
    (h36 : ∀ m ≥ M, 18 * next (terms m) ≤ 5 * (terms m).sum)
    (K : ℕ) (hK : 200 ≤ K) :
    ∃ N : ℕ, M ≤ N ∧ ∀ n ≥ N, (terms n).sum < 7 * next (terms n) →
      ∃ i, M ≤ i ∧ i < n ∧ next (terms i) = (terms n).sum / 7 ∧
        K ≤ next (terms i) ∧ next (terms i) < next (terms n) ∧
        (terms i).sum + next (terms i) ≤ (terms n).sum ∧
        (terms i).sum < 7 * next (terms i) ∧
        18 * next (terms i) ≤ 5 * (terms i).sum ∧
        (∃ Q L r : ℕ, (Q = 1 ∨ Q = 2) ∧ 2 ^ L ≤ 2 * next (terms i) ∧
          next (terms i) < 2 ^ L ∧ r < 2 ∧
          (terms i).sum = Q * 2 ^ (L + 1) + next (terms i) + r) := by
  refine ⟨max M (7 * ((terms M).sum + K)), le_max_left _ _, fun n hn hlt => ?_⟩
  have hbig : 7 * ((terms M).sum + K) ≤ (terms n).sum :=
    le_trans ((le_max_right _ _).trans hn) (strict_sum.id_le n)
  set p := (terms n).sum / 7
  have hp_div : 7 * p ≤ (terms n).sum ∧ (terms n).sum < 7 * p + 7 := by
    have hm := Nat.div_add_mod (terms n).sum 7
    have hr := Nat.mod_lt (terms n).sum (by decide : 0 < 7)
    omega
  have hp_ge : (terms M).sum + K ≤ p := by omega
  have hpK : K ≤ p := by omega
  have hp_pos : 0 < p := by omega
  have hp_lt : p < next (terms n) := by omega
  have hdiv8 : ((terms n).sum + p) / 2 ^ 3 = p := by
    apply Nat.div_eq_of_lt_le
    · norm_num; omega
    · norm_num; omega
  have hinf : Nat.digits 2 p <:+: Nat.digits 2 ((terms n).sum + p) :=
    ((suffix_iff hp_pos).2 ⟨3, hdiv8⟩).isInfix
  have hmem : p ∈ terms n := by
    by_contra hmiss
    have hle := (step_spec n).2.2.2 p hp_pos hmiss hinf
    omega
  rcases mem_terms.mp hmem with hp2 | ⟨i, hin, he⟩
  · omega
  · have hMi : M ≤ i := by
      by_contra! hiM
      have hsucc : i + 1 ≤ M := hiM
      have hsum_i : (terms i).sum + next (terms i) ≤ (terms M).sum := by
        rw [← sum_succ]
        exact strict_sum.monotone hsucc
      have hSi_pos : 0 < (terms i).sum := (step_exists i).2.1
      omega
    have hsum_le : (terms i).sum + next (terms i) ≤ (terms n).sum := by
      rw [← sum_succ]
      exact strict_sum.monotone hin
    have hSi_lt : (terms i).sum < 7 * next (terms i) := by
      omega
    exact ⟨i, hMi, hin, he, by omega, by omega, hsum_le, hSi_lt,
      h36 i hMi, hclass i hMi hSi_lt⟩

lemma gap_arith_Q1_pow {x L r S p Lp : ℕ}
    (hL2 : x < 2 ^ L) (hr : r < 2)
    (hS : S = 2 ^ (L + 1) + x + r)
    (hp_lo : 7 * p ≤ S) (hp_hi : S ≤ 7 * p + 6)
    (hLp1 : 2 ^ Lp ≤ 2 * p) (hLp2 : p < 2 ^ Lp) :
    2 ^ (Lp + 1) = 2 ^ L := by
  apply pow2_eq_of_bounds
  · rw [pow_succ'] at hS ⊢
    omega
  · rw [pow_succ'] at hS ⊢
    omega

lemma gap_arith_Q1_not_Q2 {x L r S p ri Si : ℕ}
    (hx : 600 ≤ x) (hr : r < 2)
    (hS : S = 2 ^ (L + 1) + x + r) (h36x : 18 * x ≤ 5 * S)
    (hp_hi : S ≤ 7 * p + 6)
    (hSi : Si = 2 * 2 ^ L + p + ri) (hsum : Si + p ≤ S) :
    False := by
  rw [pow_succ'] at hS
  omega

lemma gap_arith_Q1_step1 {x L r S p ri Si : ℕ}
    (hr : r < 2) (hri : ri < 2)
    (hS : S = 2 ^ (L + 1) + x + r) (h7x : S < 7 * x)
    (hp_hi : S ≤ 7 * p + 6) (hp : 300 ≤ p)
    (hSi : Si = 2 ^ L + p + ri) :
    20 * Si < 81 * p := by
  rw [pow_succ'] at hS
  omega

lemma gap_arith_Q1_step2 {x L r S p ri Si : ℕ}
    (hr : r < 2) (hri : ri < 2)
    (hS : S = 2 ^ (L + 1) + x + r) (h81x : 20 * S < 81 * x)
    (hp_hi : S ≤ 7 * p + 6) (hp : 300 ≤ p)
    (hSi : Si = 2 ^ L + p + ri) :
    20 * Si < 73 * p := by
  rw [pow_succ'] at hS
  omega

lemma gap_arith_Q1_step3 {x L r S p ri Si : ℕ}
    (hr : r < 2) (hri : ri < 2)
    (hS : S = 2 ^ (L + 1) + x + r) (h73x : 20 * S < 73 * x)
    (hp_hi : S ≤ 7 * p + 6) (hp : 300 ≤ p)
    (hSi : Si = 2 ^ L + p + ri) (h36p : 18 * p ≤ 5 * Si) :
    False := by
  rw [pow_succ'] at hS
  omega

lemma gap_arith_Q2_pow {x L r S p Lp : ℕ}
    (hL2 : x < 2 ^ L) (hr : r < 2)
    (hS : S = 2 * 2 ^ (L + 1) + x + r) (h7x : S < 7 * x)
    (hp_lo : 7 * p ≤ S) (hp_hi : S ≤ 7 * p + 6)
    (hLp1 : 2 ^ Lp ≤ 2 * p) (hLp2 : p < 2 ^ Lp) :
    2 ^ (Lp + 1) = 2 ^ (L + 1) := by
  apply pow2_eq_of_bounds
  · rw [pow_succ'] at hS ⊢
    omega
  · rw [pow_succ'] at hS ⊢
    omega

lemma gap_arith_Q2_not_Q2 {x L r S p ri Si : ℕ}
    (hx : 600 ≤ x) (hL2 : x < 2 ^ L) (hr : r < 2)
    (hS : S = 2 * 2 ^ (L + 1) + x + r)
    (hp_hi : S ≤ 7 * p + 6)
    (hSi : Si = 2 * 2 ^ (L + 1) + p + ri) (hsum : Si + p ≤ S) :
    False := by
  rw [pow_succ'] at hS hSi
  omega

lemma gap_arith_Q2_step1 {x L r S p ri Si : ℕ}
    (hr : r < 2) (hri : ri < 2)
    (hS : S = 2 * 2 ^ (L + 1) + x + r) (h7x : S < 7 * x)
    (hp_hi : S ≤ 7 * p + 6) (hp : 300 ≤ p)
    (hSi : Si = 2 ^ (L + 1) + p + ri) :
    20 * Si < 81 * p := by
  rw [pow_succ'] at hS hSi
  omega

lemma gap_3_6_to_7 (h36 : ∃ N₀ : ℕ, ∀ n ≥ N₀, 18 * next (terms n) ≤ 5 * (terms n).sum) :
    ∃ N : ℕ, ∀ n ≥ N, 7 * next (terms n) ≤ (terms n).sum := by
  obtain ⟨N₀, hN₀⟩ := h36
  obtain ⟨N₁, hN₁⟩ := classify_36_to_7 ⟨N₀, hN₀⟩
  obtain ⟨N_x600, hN_x600⟩ :=
    Filter.tendsto_atTop_atTop.mp next_injective.nat_tendsto_atTop 600
  set N_base := max N₀ (max N₁ N_x600)
  have hclass_base : ∀ m ≥ N_base, (terms m).sum < 7 * next (terms m) →
      ∃ Q L r : ℕ, (Q = 1 ∨ Q = 2) ∧ 2 ^ L ≤ 2 * next (terms m) ∧
        next (terms m) < 2 ^ L ∧ r < 2 ∧
        (terms m).sum = Q * 2 ^ (L + 1) + next (terms m) + r :=
    fun m hm => hN₁ m ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have h36_base : ∀ m ≥ N_base, 18 * next (terms m) ≤ 5 * (terms m).sum :=
    fun m hm => hN₀ m ((le_max_left _ _).trans hm)
  obtain ⟨N_a, hNa_ge, hNa⟩ := pred_seven_classified hclass_base h36_base 300 (by decide)
  have hclass_a : ∀ m ≥ N_a, (terms m).sum < 7 * next (terms m) →
      ∃ Q L r : ℕ, (Q = 1 ∨ Q = 2) ∧ 2 ^ L ≤ 2 * next (terms m) ∧
        next (terms m) < 2 ^ L ∧ r < 2 ∧
        (terms m).sum = Q * 2 ^ (L + 1) + next (terms m) + r :=
    fun m hm => hclass_base m (le_trans hNa_ge hm)
  have h36_a : ∀ m ≥ N_a, 18 * next (terms m) ≤ 5 * (terms m).sum :=
    fun m hm => h36_base m (le_trans hNa_ge hm)
  obtain ⟨N_b, hNb_ge, hNb⟩ := pred_seven_classified hclass_a h36_a 300 (by decide)
  have hclass_b : ∀ m ≥ N_b, (terms m).sum < 7 * next (terms m) →
      ∃ Q L r : ℕ, (Q = 1 ∨ Q = 2) ∧ 2 ^ L ≤ 2 * next (terms m) ∧
        next (terms m) < 2 ^ L ∧ r < 2 ∧
        (terms m).sum = Q * 2 ^ (L + 1) + next (terms m) + r :=
    fun m hm => hclass_a m (le_trans hNb_ge hm)
  have h36_b : ∀ m ≥ N_b, 18 * next (terms m) ≤ 5 * (terms m).sum :=
    fun m hm => h36_a m (le_trans hNb_ge hm)
  obtain ⟨N_c, hNc_ge, hNc⟩ := pred_seven_classified hclass_b h36_b 300 (by decide)
  have hstage3 : ∀ n ≥ N_a, 73 * next (terms n) ≤ 20 * (terms n).sum := by
    intro n hn
    by_contra! hlt73
    have hlt7 : (terms n).sum < 7 * next (terms n) := by omega
    have hn_base : N_base ≤ n := le_trans hNa_ge hn
    have hx600 : 600 ≤ next (terms n) :=
      hN_x600 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn_base))
    obtain ⟨Q, L, r, hQ, hL1, hL2, hr, hS⟩ := hclass_base n hn_base hlt7
    obtain ⟨i, _, _, hp_eq, hp300, _, hsum_le, _, h36i, Qi, Lp, ri, hQi, hLp1, hLp2, hri, hSi⟩ :=
      hNa n hn hlt7
    set p := (terms n).sum / 7
    have hp_bounds : 7 * p ≤ (terms n).sum ∧ (terms n).sum ≤ 7 * p + 6 := by
      have hm := Nat.div_add_mod (terms n).sum 7
      have hmr := Nat.mod_lt (terms n).sum (by decide : 0 < 7)
      omega
    rw [hp_eq] at hsum_le h36i hLp1 hLp2 hSi hp300
    rcases hQ with rfl | rfl
    · simp only [one_mul] at hS
      have hpow := gap_arith_Q1_pow hL2 hr hS hp_bounds.1 hp_bounds.2 hLp1 hLp2
      rw [hpow] at hSi
      rcases hQi with rfl | rfl
      · simp only [one_mul] at hSi
        exact gap_arith_Q1_step3 hr hri hS hlt73 hp_bounds.2 hp300 hSi h36i
      · exact gap_arith_Q1_not_Q2 hx600 hr hS (h36_base n hn_base) hp_bounds.2 hSi hsum_le
    · rw [pow_succ'] at hS
      omega
  have hstage2 : ∀ n ≥ N_b, 81 * next (terms n) ≤ 20 * (terms n).sum := by
    intro n hn
    by_contra! hlt81
    have hlt7 : (terms n).sum < 7 * next (terms n) := by omega
    have hn_a : N_a ≤ n := le_trans hNb_ge hn
    have hn_base : N_base ≤ n := le_trans hNa_ge hn_a
    have hx600 : 600 ≤ next (terms n) :=
      hN_x600 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn_base))
    obtain ⟨Q, L, r, hQ, hL1, hL2, hr, hS⟩ := hclass_base n hn_base hlt7
    obtain ⟨i, hi_a, _, hp_eq, hp300, _, hsum_le, _, _, Qi, Lp, ri, hQi, hLp1, hLp2, hri, hSi⟩ :=
      hNb n hn hlt7
    set p := (terms n).sum / 7
    have hp_bounds : 7 * p ≤ (terms n).sum ∧ (terms n).sum ≤ 7 * p + 6 := by
      have hm := Nat.div_add_mod (terms n).sum 7
      have hmr := Nat.mod_lt (terms n).sum (by decide : 0 < 7)
      omega
    rw [hp_eq] at hsum_le hLp1 hLp2 hSi hp300
    have h73i := hstage3 i hi_a
    rcases hQ with rfl | rfl
    · simp only [one_mul] at hS
      have hpow := gap_arith_Q1_pow hL2 hr hS hp_bounds.1 hp_bounds.2 hLp1 hLp2
      rw [hpow] at hSi
      rcases hQi with rfl | rfl
      · simp only [one_mul] at hSi
        have hlt73i := gap_arith_Q1_step2 hr hri hS hlt81 hp_bounds.2 hp300 hSi
        omega
      · exact gap_arith_Q1_not_Q2 hx600 hr hS (h36_base n hn_base) hp_bounds.2 hSi hsum_le
    · rw [pow_succ'] at hS
      omega
  refine ⟨N_c, fun n hn => ?_⟩
  by_contra! hlt7
  have hn_b : N_b ≤ n := le_trans hNc_ge hn
  have hn_a : N_a ≤ n := le_trans hNb_ge hn_b
  have hn_base : N_base ≤ n := le_trans hNa_ge hn_a
  have hx600 : 600 ≤ next (terms n) :=
    hN_x600 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn_base))
  obtain ⟨Q, L, r, hQ, hL1, hL2, hr, hS⟩ := hclass_base n hn_base hlt7
  obtain ⟨i, hi_b, _, hp_eq, hp300, _, hsum_le, _, _, Qi, Lp, ri, hQi, hLp1, hLp2, hri, hSi⟩ :=
    hNc n hn hlt7
  set p := (terms n).sum / 7
  have hp_bounds : 7 * p ≤ (terms n).sum ∧ (terms n).sum ≤ 7 * p + 6 := by
    have hm := Nat.div_add_mod (terms n).sum 7
    have hmr := Nat.mod_lt (terms n).sum (by decide : 0 < 7)
    omega
  rw [hp_eq] at hsum_le hLp1 hLp2 hSi hp300
  have h81i := hstage2 i hi_b
  rcases hQ with rfl | rfl
  · simp only [one_mul] at hS
    have hpow := gap_arith_Q1_pow hL2 hr hS hp_bounds.1 hp_bounds.2 hLp1 hLp2
    rw [hpow] at hSi
    rcases hQi with rfl | rfl
    · simp only [one_mul] at hSi
      have hlt81i := gap_arith_Q1_step1 hr hri hS hlt7 hp_bounds.2 hp300 hSi
      omega
    · exact gap_arith_Q1_not_Q2 hx600 hr hS (h36_base n hn_base) hp_bounds.2 hSi hsum_le
  · have hpow := gap_arith_Q2_pow hL2 hr hS hlt7 hp_bounds.1 hp_bounds.2 hLp1 hLp2
    rw [hpow] at hSi
    rcases hQi with rfl | rfl
    · simp only [one_mul] at hSi
      have hlt81i := gap_arith_Q2_step1 hr hri hS hlt7 hp_bounds.2 hp300 hSi
      omega
    · exact gap_arith_Q2_not_Q2 hx600 hL2 hr hS hp_bounds.2 hSi hsum_le


/-! ### Combining H1, H2, H3 with unconditional eliminations and collision engine -/

lemma no_late_Q1_k1_of_H1 (h1 : H1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L r : ℕ,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → r < 2 →
      (terms n).sum + next (terms n) ≠ 1 * 2 ^ (L + 1) + 2 * next (terms n) + r := by
  obtain ⟨N7, hN7⟩ := gap_3_6_to_7 h1
  obtain ⟨N2, hN2⟩ := Filter.tendsto_atTop_atTop.mp next_injective.nat_tendsto_atTop 2
  refine ⟨max N7 N2, fun n hn L r hL1 _ hr heq => ?_⟩
  have h7 := hN7 n ((le_max_left _ _).trans hn)
  have hx2 := hN2 n ((le_max_right _ _).trans hn)
  rw [pow_succ'] at heq
  omega

lemma prefix_of_bounded_ratio_R2 (h1 : H1) (h2 : H2) (h3 : H3) (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (terms n).sum < C * next (terms n) →
      Nat.digits 2 (next (terms n)) <:+ Nat.digits 2 ((terms n).sum + next (terms n)) := by
  have h0_all : ∃ N₀, ∀ n ≥ N₀, ∀ Q ≤ C, 1 ≤ Q → ∀ L,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → (terms n).sum ≠ Q * 2 ^ L := by
    apply finite_max_bound C
    intro Q _
    by_cases hQ : 1 ≤ Q
    · obtain ⟨N, hN⟩ := no_late_suffix Q hQ
      exact ⟨N, fun n hn _ => hN n hn⟩
    · exact ⟨0, fun _ _ hQ' => by omega⟩
  obtain ⟨Nq1, hNq1⟩ := no_late_Q1_k1_of_H1 h1
  have h1_all : ∃ N₁, ∀ n ≥ N₁, ∀ Q ≤ C, 2 ≤ Q → ∀ L r,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → r < 2 →
      (terms n).sum + next (terms n) ≠ Q * 2 ^ (L + 1) + 2 * next (terms n) + r := by
    apply finite_max_bound C
    intro Q _
    by_cases hQ : 2 ≤ Q
    · obtain ⟨Na, hNa⟩ := h2 Q hQ
      obtain ⟨Nb, hNb⟩ := no_late_pow2_r0 Q 1 (by omega) (by decide)
      refine ⟨max Na Nb, fun n hn _ L r hL1 hL2 hr heq => ?_⟩
      by_cases hcase : r = 1 ∨ 2 ^ L < 2 * next (terms n)
      · exact hNa n ((le_max_left _ _).trans hn) L r hL1 hL2 hr hcase heq
      · have hr0 : r = 0 := by omega
        have hLeq : 2 ^ L = 2 * next (terms n) := by omega
        subst hr0
        exact hNb n ((le_max_right _ _).trans hn) L hLeq (by simpa using heq)
    · exact ⟨0, fun _ _ hQ' => by omega⟩
  have h2_all : ∃ N₂, ∀ n ≥ N₂, ∀ Q ≤ C, ∀ k ≤ C, 1 ≤ Q → 2 ≤ k → ∀ L r,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → r < 2 ^ k →
      (terms n).sum + next (terms n) ≠ Q * 2 ^ (L + k) + 2 ^ k * next (terms n) + r := by
    apply finite_max_bound C
    intro Q _
    apply finite_max_bound C
    intro k _
    by_cases hQk : 1 ≤ Q ∧ 2 ≤ k
    · obtain ⟨Na, hNa⟩ := h3 Q k hQk.1 hQk.2
      obtain ⟨Nb, hNb⟩ := no_late_pow2_r0 Q k hQk.1 (by omega)
      refine ⟨max Na Nb, fun n hn _ _ L r hL1 hL2 hr heq => ?_⟩
      by_cases hcase : r ≠ 0 ∨ 2 ^ L < 2 * next (terms n)
      · exact hNa n ((le_max_left _ _).trans hn) L r hL1 hL2 hr hcase heq
      · have hr0 : r = 0 := by
          by_contra hne
          exact hcase (Or.inl hne)
        have hLeq : 2 ^ L = 2 * next (terms n) := by omega
        subst hr0
        exact hNb n ((le_max_right _ _).trans hn) L hLeq (by simpa using heq)
    · exact ⟨0, fun _ _ hQ' hk' => by omega⟩
  obtain ⟨N₀, hN₀⟩ := h0_all
  obtain ⟨N₁, hN₁⟩ := h1_all
  obtain ⟨N₂, hN₂⟩ := h2_all
  refine ⟨max N₀ (max Nq1 (max N₁ N₂)), fun n hn hC => ?_⟩
  have hpos : 0 < next (terms n) := (step_spec n).1
  obtain ⟨Q, k, L, r, hL1, hL2, hr, heq⟩ := infix_decomp hpos (step_spec n).2.2.1
  by_cases hQ0 : Q = 0
  · subst hQ0
    simp only [zero_mul, zero_add] at heq
    refine (suffix_iff hpos).2 ⟨k, Nat.div_eq_of_lt_le ?_ ?_⟩
    · rw [heq, mul_comm]; omega
    · rw [heq, mul_comm]; nlinarith
  · have hQ1 : 1 ≤ Q := by omega
    have hQC : Q ≤ C := by
      have h1_lt : Q * next (terms n) < Q * 2 ^ L := Nat.mul_lt_mul_of_pos_left hL2 (by omega)
      have h2_le : Q * 2 ^ L ≤ Q * 2 ^ (L + k) :=
        Nat.mul_le_mul_left Q (Nat.pow_le_pow_right (by decide) (by omega))
      have h3_le : Q * 2 ^ (L + k) ≤ (terms n).sum + next (terms n) := by omega
      nlinarith
    have hkC : k ≤ C := by
      have h1_le : 2 ^ k * next (terms n) ≤ (terms n).sum + next (terms n) := by omega
      have h2_le : 2 ^ k ≤ C := by nlinarith
      have h3_lt : k < 2 ^ k := Nat.lt_pow_self (a := 2) (by decide)
      omega
    rcases k with _ | (_ | k)
    · exfalso
      have hr0 : r = 0 := by simp at hr; omega
      subst hr0
      simp only [add_zero, pow_zero, one_mul] at heq
      exact hN₀ n ((le_max_left _ _).trans hn) Q hQC hQ1 L hL1 hL2 (by omega)
    · exfalso
      have hr1 : r < 2 := by simpa using hr
      have heq1 : (terms n).sum + next (terms n) = Q * 2 ^ (L + 1) + 2 * next (terms n) + r := by
        simpa using heq
      by_cases hQeq1 : Q = 1
      · subst hQeq1
        exact hNq1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) L r hL1 hL2 hr1 heq1
      · exact hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
          Q hQC (by omega) L r hL1 hL2 hr1 heq1
    · exfalso
      exact hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
        Q hQC (k + 2) hkC hQ1 (by omega) L r hL1 hL2 hr heq

lemma step_prefix_depth_R2 (h1 : H1) (h2 : H2) (h3 : H3) (j B : ℕ)
    (hB : ∀ n ≥ B, (2 ^ j - 1) * next (terms n) ≤ (terms n).sum) :
    ∃ N₀ ≥ B, ∀ m ≥ N₀, (terms m).sum < (2 ^ (j + 2) - 1) * next (terms m) →
      ∃ k, (k = j ∨ k = j + 1) ∧
        (2 ^ k - 1) * next (terms m) ≤ (terms m).sum ∧
        (terms m).sum ≤ (2 ^ k - 1) * next (terms m) + (2 ^ k - 1) := by
  obtain ⟨N_pref, hpref⟩ := prefix_of_bounded_ratio_R2 h1 h2 h3 (2 ^ (j + 2) - 1)
  obtain ⟨N_big, hbig⟩ :=
    Filter.tendsto_atTop_atTop.mp next_injective.nat_tendsto_atTop ((2 ^ (j + 2) - 1) + 1)
  refine ⟨max B (max N_pref N_big), le_max_left _ _, fun m hm hlt => ?_⟩
  have hmB : B ≤ m := (le_max_left _ _).trans hm
  have hmP : N_pref ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmX : N_big ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hp := hpref m hmP hlt
  obtain ⟨k, hk⟩ := (suffix_iff (step_spec m).1).1 hp
  obtain ⟨lo, hi⟩ := prefix_depth_bounds hk
  have hxm : (2 ^ (j + 2) - 1) + 1 ≤ next (terms m) := hbig m hmX
  have hkj : j ≤ k := by
    by_contra! hltj
    have hAk : (2 ^ k - 1) + 1 ≤ 2 ^ j - 1 := by
      have : 2 ^ k - 1 < 2 ^ j - 1 := pow_sub_strict hltj
      omega
    have hAk_lt : 2 ^ k - 1 < 2 ^ (j + 2) - 1 := pow_sub_strict (by omega)
    have hlow := hB m hmB
    nlinarith
  have hkj2 : k < j + 2 := by
    by_contra! hge
    have hAge : 2 ^ (j + 2) - 1 ≤ 2 ^ k - 1 := pow_sub_strict.monotone hge
    have : (2 ^ (j + 2) - 1) * next (terms m) ≤ (2 ^ k - 1) * next (terms m) :=
      Nat.mul_le_mul_right _ hAge
    omega
  exact ⟨k, by omega, lo, hi⟩

lemma ratio_escapes_R2 (h1 : H1) (h2 : H2) (h3 : H3) (j : ℕ) :
    ∃ N, ∀ n ≥ N, (2 ^ j - 1) * next (terms n) ≤ (terms n).sum := by
  induction j with
  | zero => exact ⟨0, fun _ _ => by simp⟩
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      exact ⟨1, fun n hn => by simpa using next_le_sum hn⟩
    by_cases hj1 : j = 1
    · subst hj1
      simpa using three_mul_le_sum
    by_cases hj2 : j = 2
    · subst hj2
      simpa using gap_3_6_to_7 h1
    obtain ⟨B, hB⟩ := ih
    obtain ⟨N₀, _, hN₀⟩ := step_prefix_depth_R2 h1 h2 h3 j B hB
    obtain ⟨K, hK⟩ := predecessor_infix (j := j) (r := j + 1) (by omega) N₀
    obtain ⟨L, hL⟩ := predecessor_infix (j := j) (r := j + 1) (by omega) (max N₀ K)
    obtain ⟨M, hM⟩ := predecessor_infix (j := j) (r := j + 2) (by omega) N₀
    refine ⟨max (max N₀ L) (max M (100 * (2 ^ (j + 2) - 1) ^ 6 + 1)), ?_⟩
    intro n hN
    have hnN₀ : N₀ ≤ n := (le_max_left N₀ L).trans ((le_max_left _ _).trans hN)
    have hnL : L ≤ n := (le_max_right N₀ L).trans ((le_max_left _ _).trans hN)
    have hnM : M ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hbig : 100 * (2 ^ (j + 2) - 1) ^ 6 < (terms n).sum :=
      (show 100 * (2 ^ (j + 2) - 1) ^ 6 + 1 ≤ n from
        (le_max_right _ _).trans ((le_max_right _ _).trans hN)).trans (strict_sum.id_le n)
    by_contra! hbad
    have hlt_n2 : (terms n).sum < (2 ^ (j + 2) - 1) * next (terms n) :=
      lt_of_lt_of_le hbad (Nat.mul_le_mul_right _ (pow_sub_strict.monotone (by omega)))
    obtain ⟨kn, hkn, hkn_lo, hkn_hi⟩ := hN₀ n hnN₀ hlt_n2
    have hkn_eq : kn = j := by
      rcases hkn with hkn | hkn
      · exact hkn
      · rw [hkn] at hkn_lo; omega
    rw [hkn_eq] at hkn_hi
    obtain ⟨i, hi, _, hxi, hSi_lt⟩ := hL n hnL hkn_hi
    have hiN₀ : N₀ ≤ i := (le_max_left _ _).trans hi
    have hiK : K ≤ i := (le_max_right _ _).trans hi
    have hSi_lt2 : (terms i).sum < (2 ^ (j + 2) - 1) * next (terms i) :=
      lt_of_lt_of_le hSi_lt (Nat.mul_le_mul_right _ (pow_sub_strict.monotone (by omega)))
    obtain ⟨ki, hki, hi_lo, hi_hi⟩ := hN₀ i hiN₀ hSi_lt2
    have hki_eq : ki = j := by
      rcases hki with hki | hki
      · exact hki
      · rw [hki] at hi_lo; omega
    rw [hki_eq] at hi_lo hi_hi
    obtain ⟨v, hv, _, hxv, hSv_lt⟩ := hM n hnM hkn_hi
    obtain ⟨kv, hkv, hv_lo, hv_hi⟩ := hN₀ v hv hSv_lt
    obtain ⟨u, hu, _, hxu, hSu_lt⟩ := hK i hiK hi_hi
    have hSu_lt2 : (terms u).sum < (2 ^ (j + 2) - 1) * next (terms u) :=
      lt_of_lt_of_le hSu_lt (Nat.mul_le_mul_right _ (pow_sub_strict.monotone (by omega)))
    obtain ⟨ku, hku, hu_lo, hu_hi⟩ := hN₀ u hu hSu_lt2
    have hku_eq : ku = j := by
      rcases hku with hku | hku
      · exact hku
      · rw [hku] at hu_lo; omega
    rw [hku_eq] at hu_lo hu_hi
    have ha : 0 < 2 ^ j - 1 := lt_of_lt_of_le (by omega : 0 < j) (le_pow_sub j)
    rcases hkv with hkv | hkv
    · rw [hkv] at hv_lo hv_hi
      obtain ⟨lt, lt_hi⟩ := collisionTwo ha (pow_sub_succ j) (pow_sub_succ (j + 1))
        hbig hxi hxu hxv hi_lo hi_hi hu_lo hu_hi hv_lo hv_hi
      exact (not_lt_of_ge (outside lt)) lt_hi
    · rw [hkv] at hv_lo hv_hi
      obtain ⟨lt, lt_hi⟩ := collisionOne ha (pow_sub_succ j) (pow_sub_succ (j + 1))
        hbig hxi hxv hi_lo hi_hi hv_lo hv_hi
      exact (not_lt_of_ge (outside lt)) lt_hi

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a316994.main := by
  intro h1 h2 h3
  apply finish
  intro C
  obtain ⟨N, hN⟩ := ratio_escapes_R2 h1 h2 h3 C
  exact ⟨N, fun n hn => (Nat.mul_le_mul_right _ (le_pow_sub C)).trans (hN n hn)⟩

end OMA.R_oeis_a316994_R2
