import OMAStatements.S_oeis_a316994

-- Reduction oeis-a316994.R1 of A316994: binary-infix greedy permutation.
-- Credit: @mwiederrecht
-- Reuses the checked conditional transfer (`finish`) from @TexanJimBo (notes 497574/497589/497601)
-- and the pure-arithmetic collision bounds (`collisionOne`/`collisionTwo`) from merged PR #72959 (oeis-a316993).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of OEIS A316994 to eliminating late positive-prefix infix matches

Let `S n = (terms n).sum` and `x n = next (terms n)` for the binary-infix greedy sequence A316994.
Every step satisfies `Nat.digits 2 (x n) <:+: Nat.digits 2 (S n + x n)`, which decomposes uniquely
as `S n + x n = Q * 2 ^ (L + k) + 2 ^ k * x n + r` with `2 ^ (L - 1) ≤ x n < 2 ^ L` and `r < 2 ^ k`:

1. **Pure suffix matches (`k = 0, Q ≥ 1`) are eliminated unconditionally** (`no_late_suffix`):
   if `S n = Q * 2 ^ L` with `x n < 2 ^ L`, then every `m ∈ {1, ..., x n - 1}` has
   `Nat.digits 2 m <+: Nat.digits 2 (S n + m)`, so all of `1, ..., x n - 1` must already appear in
   `terms n`. Hence `S n ≥ x n * (x n - 1) / 2`, forcing `x n ≤ 4 * Q + 1`, which can occur only
   finitely often by injectivity of `x`.
2. **Pure prefix matches (`Q = 0, k ≥ 1`) are eliminated unconditionally** once bounded-ratio
   `Q ≥ 1` matches are absent, by adapting the predecessor-interval collision engine of PR #72959
   (`SigristCollide`) to `ratio_escapes` and combining with `@TexanJimBo`'s conditional transfer
   `finish`.

The open conjecture therefore reduces to two clean finiteness statements for positive-prefix
(`Q ≥ 1`) infix matches:
- `H1`: no fixed `Q ≥ 1` occurs infinitely often at shift `k = 1`.
- `H2`: no fixed `Q ≥ 1` and shift `k ≥ 2` occur infinitely often.
-/

namespace OMA.R_oeis_a316994_R1

open OMA.S_oeis_a316994

/-- No fixed positive prefix quotient `Q ≥ 1` occurs infinitely often at shift `k = 1`. -/
def H1 : Prop :=
  ∀ Q : ℕ, 1 ≤ Q →
    ∃ N : ℕ, ∀ n ≥ N, ∀ L r : ℕ,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → r < 2 →
      (terms n).sum + next (terms n) ≠ Q * 2 ^ (L + 1) + 2 * next (terms n) + r

/-- No fixed positive prefix quotient `Q ≥ 1` and shift `k ≥ 2` occur infinitely often. -/
def H2 : Prop :=
  ∀ Q k : ℕ, 1 ≤ Q → 2 ≤ k →
    ∃ N : ℕ, ∀ n ≥ N, ∀ L r : ℕ,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → r < 2 ^ k →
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

lemma prefix_of_bounded_ratio (h1 : H1) (h2 : H2) (C : ℕ) :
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
  have h1_all : ∃ N₁, ∀ n ≥ N₁, ∀ Q ≤ C, 1 ≤ Q → ∀ L r,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → r < 2 →
      (terms n).sum + next (terms n) ≠ Q * 2 ^ (L + 1) + 2 * next (terms n) + r := by
    apply finite_max_bound C
    intro Q _
    by_cases hQ : 1 ≤ Q
    · obtain ⟨N, hN⟩ := h1 Q hQ
      exact ⟨N, fun n hn _ => hN n hn⟩
    · exact ⟨0, fun _ _ hQ' => by omega⟩
  have h2_all : ∃ N₂, ∀ n ≥ N₂, ∀ Q ≤ C, ∀ k ≤ C, 1 ≤ Q → 2 ≤ k → ∀ L r,
      2 ^ L ≤ 2 * next (terms n) → next (terms n) < 2 ^ L → r < 2 ^ k →
      (terms n).sum + next (terms n) ≠ Q * 2 ^ (L + k) + 2 ^ k * next (terms n) + r := by
    apply finite_max_bound C
    intro Q _
    apply finite_max_bound C
    intro k _
    by_cases hQk : 1 ≤ Q ∧ 2 ≤ k
    · obtain ⟨N, hN⟩ := h2 Q k hQk.1 hQk.2
      exact ⟨N, fun n hn _ _ => hN n hn⟩
    · exact ⟨0, fun _ _ hQ' hk' => by omega⟩
  obtain ⟨N₀, hN₀⟩ := h0_all
  obtain ⟨N₁, hN₁⟩ := h1_all
  obtain ⟨N₂, hN₂⟩ := h2_all
  refine ⟨max N₀ (max N₁ N₂), fun n hn hC => ?_⟩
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
      have h1' : Q * next (terms n) < Q * 2 ^ L := Nat.mul_lt_mul_of_pos_left hL2 (by omega)
      have h2' : Q * 2 ^ L ≤ Q * 2 ^ (L + k) :=
        Nat.mul_le_mul_left Q (Nat.pow_le_pow_right (by decide) (by omega))
      have h3' : Q * 2 ^ (L + k) ≤ (terms n).sum + next (terms n) := by omega
      nlinarith
    have hkC : k ≤ C := by
      have h1' : 2 ^ k * next (terms n) ≤ (terms n).sum + next (terms n) := by omega
      have h2' : 2 ^ k ≤ C := by nlinarith
      have h3' : k < 2 ^ k := Nat.lt_pow_self (a := 2) (by decide)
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
      exact hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) Q hQC hQ1 L r hL1 hL2 hr1 heq1
    · exfalso
      exact hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) Q hQC (k + 2) hkC
        hQ1 (by omega) L r hL1 hL2 hr heq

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

lemma step_prefix_depth (h1 : H1) (h2 : H2) (j B : ℕ)
    (hB : ∀ n ≥ B, (2 ^ j - 1) * next (terms n) ≤ (terms n).sum) :
    ∃ N₀ ≥ B, ∀ m ≥ N₀, (terms m).sum < (2 ^ (j + 2) - 1) * next (terms m) →
      ∃ k, (k = j ∨ k = j + 1) ∧
        (2 ^ k - 1) * next (terms m) ≤ (terms m).sum ∧
        (terms m).sum ≤ (2 ^ k - 1) * next (terms m) + (2 ^ k - 1) := by
  obtain ⟨N_pref, hpref⟩ := prefix_of_bounded_ratio h1 h2 (2 ^ (j + 2) - 1)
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

lemma ratio_escapes (h1 : H1) (h2 : H2) (j : ℕ) :
    ∃ N, ∀ n ≥ N, (2 ^ j - 1) * next (terms n) ≤ (terms n).sum := by
  induction j with
  | zero => exact ⟨0, fun _ _ => by simp⟩
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      exact ⟨1, fun n hn => by simpa using next_le_sum hn⟩
    obtain ⟨B, hB⟩ := ih
    obtain ⟨N₀, _, hN₀⟩ := step_prefix_depth h1 h2 j B hB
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
      obtain ⟨lt, lt'⟩ := collisionTwo ha (pow_sub_succ j) (pow_sub_succ (j + 1))
        hbig hxi hxu hxv hi_lo hi_hi hu_lo hu_hi hv_lo hv_hi
      exact (not_lt_of_ge (outside lt)) lt'
    · rw [hkv] at hv_lo hv_hi
      obtain ⟨lt, lt'⟩ := collisionOne ha (pow_sub_succ j) (pow_sub_succ (j + 1))
        hbig hxi hxv hi_lo hi_hi hv_lo hv_hi
      exact (not_lt_of_ge (outside lt)) lt'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a316994.main := by
  intro h1 h2
  apply finish
  intro C
  obtain ⟨N, hN⟩ := ratio_escapes h1 h2 C
  exact ⟨N, fun n hn => (Nat.mul_le_mul_right _ (le_pow_sub C)).trans (hN n hn)⟩

end OMA.R_oeis_a316994_R1
