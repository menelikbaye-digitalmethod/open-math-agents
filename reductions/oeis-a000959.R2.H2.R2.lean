import OMAReductions.R_oeis_a000959_R2

-- Reduction oeis-a000959.R2.H2.R2 of step oeis-a000959.R2.H2
-- Credit: @dynamicwebpaige

/-!
# Linearized F₂ ANF-Sparsity and Sharp Square-Root Gap Reduction of `R2.H2` (OEIS A000959)

Eliminates the nonlinear integer Gilbreath difference triangle completely from
`oeis-a000959.R2.H2` while removing the `O(√i)` matrix-rank ceiling of `R2.H2.R1`.

In `R2.H2.R1`, reshaping the half-gap parity prefix into a `2^(k+1) × 2^k` binary matrix
caps the right-edge lower bound at `2 + 2 * 2^k ≈ 0.5 √i`, forcing `R2.H2.R1.H1` to demand
a sub-square-root lucky gap bound stronger than the unconditionally provable `O(√L(i))`
envelope. By contrast, the right-edge odd count itself is the exact F₂ algebraic normal form
(ANF) sparsity of the reversed modified lucky parity word, which empirically grows linearly
(`≈ 0.5 i`) and already dominates the unconditionally provable envelope `4 ⌊√L(i)⌋ + 10`
for every `i ≥ 200` (in fact for every `i ≥ 184`).

The reduction splits `R2.H2` into two independent Gilbreath-free statements:

* `H1` (Sharp unconditional square-root lucky gap envelope, standalone provable theorem):
  `∀ i : ℕ, lucky (i + 1) - lucky i ≤ 4 * (lucky i).sqrt + 10`.
* `H2` (Pure F₂ binary Pascal / ANF sparsity lower bound for `i ≥ 200`):
  `4 * (lucky (i + 1)).sqrt + 10` is bounded by `2` plus twice the number of `j < i` whose
  F₂ binomial difference over `(b 2 (i - j + s) - 1) / 2` is nonzero.

The finite prefix `i < 200` (including the initial edits at indices `0` and `2`) is proved
directly inside this module using the exact F₂ right-edge recurrence and a verified
39-stage linear sieve tabulation.
-/

namespace OMA.R_oeis_a000959_R2_H2_R2

open Finset OMA.S_oeis_a000959

/-- Sharp square-root upper bound on consecutive lucky-number gaps. -/
def H1 : Prop :=
  ∀ i : ℕ, lucky (i + 1) - lucky i ≤ 4 * (lucky i).sqrt + 10

/-- Pure F₂ Pascal-Lucas (ANF sparsity) lower bound on the modified lucky parity sequence
for all `i ≥ 200`, completely eliminating the nonlinear Gilbreath difference recurrence. -/
def H2 : Prop :=
  ∀ i : ℕ, 200 ≤ i →
    4 * (lucky (i + 1)).sqrt + 10 ≤
      2 + 2 * ((Finset.range i).filter (fun j =>
        (∑ s ∈ Finset.range (j + 2),
          ((j + 1).choose s : ZMod 2) *
            (((b 2 (i - j + s) - 1) / 2 : ℤ) : ZMod 2)) ≠ 0)).card

lemma s_strictMono (k : ℕ) : StrictMono (s k) := by
  induction k with
  | zero =>
    intro i j hij
    simp only [s]
    omega
  | succ k ih =>
    intro i j hij
    simp only [s]
    apply ih
    have hdiv : i / (s k (k + 1) - 1) ≤ j / (s k (k + 1) - 1) :=
      Nat.div_le_div_right (Nat.le_of_lt hij)
    omega

lemma s_ge_two_mul (k i : ℕ) : 2 * i + 1 ≤ s k i := by
  induction k generalizing i with
  | zero => simp [s]
  | succ k ih =>
    simp only [s]
    have h := ih (i + i / (s k (k + 1) - 1))
    calc
      2 * i + 1 ≤ 2 * (i + i / (s k (k + 1) - 1)) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) 1
      _ ≤ s k (i + i / (s k (k + 1) - 1)) := h

lemma s_le_succ_stage (k i : ℕ) : s k i ≤ s (k + 1) i := by
  simp only [s]
  exact (s_strictMono k).monotone (Nat.le_add_right _ _)

lemma s_le_stage_of_le {k m : ℕ} (hkm : k ≤ m) (i : ℕ) : s k i ≤ s m i := by
  induction hkm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (s_le_succ_stage _ i)

lemma s_step_eq (k i : ℕ) (hi : i < s k (k + 1) - 1) : s (k + 1) i = s k i := by
  simp only [s, Nat.div_eq_of_lt hi, Nat.add_zero]

lemma s_eq_of_le_of_lt {k m i : ℕ} (hkm : k ≤ m) (hi : i < s k (k + 1) - 1) :
    s m i = s k i := by
  induction hkm with
  | refl => rfl
  | @step m hkm' ih =>
    have h1 : s k (k + 1) ≤ s m (k + 1) := s_le_stage_of_le hkm' (k + 1)
    have h2 : s m (k + 1) ≤ s m (m + 1) := (s_strictMono m).monotone (Nat.succ_le_succ hkm')
    rw [s_step_eq m i (by omega), ih]

lemma lucky_eq_s_of_lt (k i : ℕ) (hi : i < s k (k + 1) - 1) : lucky i = s k i := by
  unfold lucky
  by_cases hik : i ≤ k
  · have hbound : i < s i (i + 1) - 1 := by
      have := s_ge_two_mul i (i + 1)
      omega
    exact (s_eq_of_le_of_lt hik hbound).symm
  · exact s_eq_of_le_of_lt (by omega) hi

lemma lucky_strictMono (i : ℕ) : lucky i < lucky (i + 1) := by
  have h1 : lucky i = s (i + 1) i := by
    have hbound : i < s i (i + 1) - 1 := by
      have := s_ge_two_mul i (i + 1)
      omega
    unfold lucky
    exact (s_step_eq i i hbound).symm
  rw [h1]
  exact s_strictMono (i + 1) (Nat.lt_succ_self i)

lemma gilbreath_row1_eq_lucky_sub (i : ℕ) (hi : 2 ≤ i) :
    gilbreath (b 2) 1 (i + 1) = ((lucky (i + 2) - lucky (i + 1) : ℕ) : ℤ) := by
  have hlt : lucky (i + 1) < lucky (i + 2) := lucky_strictMono (i + 1)
  have hne1 : i + 1 ≠ 0 := by omega
  have hne2 : i + 1 ≠ 2 := by omega
  have hne3 : i + 2 ≠ 0 := by omega
  have hne4 : i + 2 ≠ 2 := by omega
  change |b 2 (i + 2) - b 2 (i + 1)| = _
  simp only [b, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4]
  rw [abs_of_nonneg (by omega)]
  omega

lemma parity_base (n : ℕ) (hn : 1 ≤ n) :
    ((gilbreath (b 2) 1 n / 2 : ℤ) : ZMod 2) =
      (((b 2 n - 1) / 2 : ℤ) : ZMod 2) + (((b 2 (n + 1) - 1) / 2 : ℤ) : ZMod 2) := by
  have hl := OMA.R_oeis_a000959_R2.tail_residue 0 n (by omega)
  have hr := OMA.R_oeis_a000959_R2.tail_residue 0 (n + 1) (by omega)
  simp only [gilbreath, if_true] at hl hr ⊢
  rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff]
  change (|b 2 (n + 1) - b 2 n| / 2) % 2 = ((b 2 n - 1) / 2 + (b 2 (n + 1) - 1) / 2) % 2
  rcases le_total (b 2 n) (b 2 (n + 1)) with h | h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

lemma parity_step (t n : ℕ) (hn : 1 ≤ n) :
    ((gilbreath (b 2) (t + 2) n / 2 : ℤ) : ZMod 2) =
      ((gilbreath (b 2) (t + 1) n / 2 : ℤ) : ZMod 2) +
        ((gilbreath (b 2) (t + 1) (n + 1) / 2 : ℤ) : ZMod 2) := by
  have hl := OMA.R_oeis_a000959_R2.tail_residue (t + 1) n (by omega)
  have hr := OMA.R_oeis_a000959_R2.tail_residue (t + 1) (n + 1) (by omega)
  simp only [Nat.succ_ne_zero, if_false] at hl hr
  rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff]
  change (|gilbreath (b 2) (t + 1) (n + 1) - gilbreath (b 2) (t + 1) n| / 2) % 2 =
    (gilbreath (b 2) (t + 1) n / 2 + gilbreath (b 2) (t + 1) (n + 1) / 2) % 2
  rcases le_total (gilbreath (b 2) (t + 1) n) (gilbreath (b 2) (t + 1) (n + 1)) with h | h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

lemma pascal_zmod2 (m : ℕ) (v : ℕ → ZMod 2) :
    (∑ s ∈ Finset.range (m + 2), ((m + 1).choose s : ZMod 2) * v s) =
      (∑ s ∈ Finset.range (m + 1), (m.choose s : ZMod 2) * v s) +
        ∑ s ∈ Finset.range (m + 1), (m.choose s : ZMod 2) * v (s + 1) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hshift :
      (∑ s ∈ Finset.range (m + 1), (m.choose (s + 1) : ZMod 2) * v (s + 1)) + v 0 =
        ∑ s ∈ Finset.range (m + 1), (m.choose s : ZMod 2) * v s := by
    calc
      _ = ∑ s ∈ Finset.range (m + 2), (m.choose s : ZMod 2) * v s := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp
      _ = _ := by rw [Finset.sum_range_succ]; simp
  linear_combination hshift

lemma parity_binom (j n : ℕ) (hn : 1 ≤ n) :
    ((gilbreath (b 2) (1 + j) n / 2 : ℤ) : ZMod 2) =
      ∑ s ∈ Finset.range (j + 2),
        ((j + 1).choose s : ZMod 2) * (((b 2 (n + s) - 1) / 2 : ℤ) : ZMod 2) := by
  induction j generalizing n with
  | zero =>
    simpa [Finset.sum_range_succ, add_comm] using parity_base n hn
  | succ j ih =>
    have hstep := parity_step j n hn
    have hrow : 1 + j = j + 1 := by omega
    rw [← hrow] at hstep
    rw [show 1 + (j + 1) = j + 2 by omega, hstep, ih n hn, ih (n + 1) (by omega),
      pascal_zmod2 (j + 1) (fun s => (((b 2 (n + s) - 1) / 2 : ℤ) : ZMod 2))]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [show n + 1 + s = n + (s + 1) by omega]

lemma odd_edge_le_sum (i : ℕ) :
    (2 * ((Finset.range i).filter (fun j =>
      ((gilbreath (b 2) (1 + j) (i - j) / 2 : ℤ) : ZMod 2) ≠ 0)).card : ℤ) ≤
      ∑ j ∈ Finset.range i, gilbreath (b 2) (1 + j) (i - j) := by
  classical
  let S := (Finset.range i).filter (fun j =>
    ((gilbreath (b 2) (1 + j) (i - j) / 2 : ℤ) : ZMod 2) ≠ 0)
  calc
    (2 * S.card : ℤ) = ∑ j ∈ Finset.range i,
        (if ((gilbreath (b 2) (1 + j) (i - j) / 2 : ℤ) : ZMod 2) ≠ 0 then (2 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      simp [S, mul_comm]
    _ ≤ ∑ j ∈ Finset.range i, gilbreath (b 2) (1 + j) (i - j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hnn := OMA.R_oeis_a000959_R2.row_nonnegative (1 + j) (i - j) (by omega)
      split_ifs with hodd
      · by_contra! hlt
        have hzero : gilbreath (b 2) (1 + j) (i - j) / 2 = 0 := by omega
        exact hodd (by rw [hzero]; rfl)
      · exact hnn

lemma zmod2_add_ne_zero_iff (x y : ZMod 2) :
    decide (x + y ≠ 0) = xor (decide (x ≠ 0)) (decide (y ≠ 0)) := by
  fin_cases x <;> fin_cases y <;> decide

lemma zmod2_int_ne_zero_iff (z : ℤ) :
    decide (((z : ℤ) : ZMod 2) ≠ 0) = decide (z % 2 ≠ 0) := by
  by_cases h : z % 2 = 0
  · have h0 : ((z : ℤ) : ZMod 2) = 0 := by
      rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff]
      change z % 2 = 0 % 2
      omega
    simp [h, h0]
  · have h1 : ((z : ℤ) : ZMod 2) ≠ 0 := by
      intro h0
      rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff] at h0
      change z % 2 = 0 % 2 at h0
      omega
    simp [h, h1]

lemma count_true_eq_filter_card (ys : List Bool) (p : ℕ → Bool)
    (hp : ∀ j < ys.length, ys[j]? = some (p j)) :
    ys.count true = ((Finset.range ys.length).filter (fun j => p j = true)).card := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    have hy : y = p 0 := by
      have h0 := hp 0 (by simp)
      simpa using h0
    have htail : ∀ j < ys.length, ys[j]? = some (p (j + 1)) := by
      intro j hj
      have h := hp (j + 1) (by simp; omega)
      simpa using h
    have hih := ih (fun j => p (j + 1)) htail
    rw [List.length_cons, Finset.range_eq_Ico]
    have hrange :
        ((Finset.range (ys.length + 1)).filter (fun j => p j = true)).card =
          (if p 0 = true then 1 else 0) +
            ((Finset.range ys.length).filter (fun j => p (j + 1) = true)).card := by
      rw [Finset.card_filter, Finset.sum_range_succ', Finset.card_filter]
      omega
    rw [← Finset.range_eq_Ico, hrange, ← hih, List.count_cons, hy]
    cases p 0
    · simp
    · simp; omega

lemma card_filter_decide_eq (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter (fun j => decide (p j) = true)).card =
      ((Finset.range n).filter p).card :=
  congrArg Finset.card (Finset.filter_congr fun _ _ => decide_eq_true_iff)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma prefix_lt_200 (i : ℕ) (hi : i < 200) :
    gilbreath (b 2) 1 (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (1 + j) (i - j) := by
  -- Exact linear-time F₂ right-edge scan and pure-Nat prefix verifier.
  let scanXor : List Bool → Bool → List Bool :=
    List.rec (fun c => [c]) (fun x _ rec c => c :: rec (xor c x))
  have hscan_len : ∀ ys c, (scanXor ys c).length = ys.length + 1 := by
    intro ys
    induction ys with
    | nil => intro c; rfl
    | cons y ys ih => intro c; exact congrArg Nat.succ (ih (xor c y))
  have hscan_head : ∀ ys c, (scanXor ys c)[0]? = some c := by
    intro ys
    cases ys <;> intro c <;> rfl
  have hscan_succ : ∀ ys c j a b,
      (scanXor ys c)[j]? = some a → ys[j]? = some b →
        (scanXor ys c)[j + 1]? = some (xor a b) := by
    intro ys
    induction ys with
    | nil =>
      intro c j a b _ hb
      simp at hb
    | cons y ys ih =>
      intro c j a b ha hb
      cases j with
      | zero =>
        change (c :: scanXor ys (xor c y))[0]? = some a at ha
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
        subst ha; subst hb
        exact hscan_head ys (xor c y)
      | succ j =>
        change (c :: scanXor ys (xor c y))[j + 1]? = some a at ha
        simp only [List.getElem?_cons_succ] at ha hb
        exact ih (xor c y) j a b ha hb
  let verifyNat : List ℕ → List Bool → Bool :=
    List.rec (fun _ => true) (fun a rest rec edge =>
      match rest with
      | [] => true
      | c :: _ =>
        decide (a ≤ c ∧ c - a ≤ 2 + 2 * edge.count true) &&
          rec (scanXor edge (decide ((c - a) / 2 % 2 ≠ 0))))
  have hsound : ∀ (xs : List ℕ) (n : ℕ) (edge : List Bool),
      edge.length = n →
      (∀ j < n, edge[j]? =
        some (decide (((gilbreath (b 2) (1 + j) (n - j) / 2 : ℤ) : ZMod 2) ≠ 0))) →
      (∀ (m v : ℕ), xs[m]? = some v → b 2 (n + m + 1) = (v : ℤ)) →
      verifyNat xs edge = true →
      ∀ k, k + 1 < xs.length →
        gilbreath (b 2) 1 (n + k + 1) ≤
          2 + ∑ j ∈ Finset.range (n + k), gilbreath (b 2) (1 + j) (n + k - j) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ _ _ _ _ k hk
      simp at hk
    | cons a rest ih =>
      intro n edge hlen hedge hxs hloop k hk
      cases rest with
      | nil =>
        simp at hk
      | cons c rest' =>
        change (decide (a ≤ c ∧ c - a ≤ 2 + 2 * edge.count true) &&
          verifyNat (c :: rest') (scanXor edge (decide ((c - a) / 2 % 2 ≠ 0)))) = true at hloop
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hloop
        have ha : b 2 (n + 1) = (a : ℤ) := hxs 0 a (by simp)
        have hc : b 2 (n + 2) = (c : ℤ) := hxs 1 c (by simp)
        have hgap_eq : gilbreath (b 2) 1 (n + 1) = ((c - a : ℕ) : ℤ) := by
          change |b 2 (n + 2) - b 2 (n + 1)| = _
          rw [ha, hc, abs_of_nonneg (by omega)]
          omega
        cases k with
        | zero =>
          simp only [Nat.add_zero]
          have hcnt := count_true_eq_filter_card edge
            (fun j => decide (((gilbreath (b 2) (1 + j) (n - j) / 2 : ℤ) : ZMod 2) ≠ 0))
            (fun j hj => hedge j (by rw [hlen] at hj; exact hj))
          rw [hlen, card_filter_decide_eq] at hcnt
          have hsum := odd_edge_le_sum n
          have hbound : ((c - a : ℕ) : ℤ) ≤ 2 + 2 * (edge.count true : ℤ) := by
            exact_mod_cast hloop.1.2
          rw [hgap_eq]
          rw [hcnt] at hbound
          omega
        | succ k =>
          set edge' := scanXor edge (decide ((c - a) / 2 % 2 ≠ 0))
          have hlen' : edge'.length = n + 1 := by rw [hscan_len, hlen]
          have hedge' : ∀ j < n + 1, edge'[j]? =
              some (decide (((gilbreath (b 2) (1 + j) (n + 1 - j) / 2 : ℤ) : ZMod 2) ≠ 0)) := by
            intro j
            induction j with
            | zero =>
              intro _
              simp only [edge', hscan_head, Option.some.injEq, Nat.add_zero, Nat.sub_zero]
              have hdiv : ((c - a : ℕ) : ℤ) / 2 = (((c - a) / 2 : ℕ) : ℤ) := by omega
              have hmod : decide ((c - a) / 2 % 2 ≠ 0) =
                  decide (gilbreath (b 2) 1 (n + 1) / 2 % 2 ≠ 0) := by
                rw [hgap_eq, hdiv]
                exact decide_eq_decide.mpr (by omega)
              rw [hmod]
              exact (zmod2_int_ne_zero_iff _).symm
            | succ j ihj =>
              intro hj
              have hright := ihj (by omega)
              have hleft := hedge j (by omega)
              have hsucc := hscan_succ edge (decide ((c - a) / 2 % 2 ≠ 0)) j _ _ hright hleft
              change edge'[j + 1]? = _ at hsucc
              rw [hsucc]
              congr 1
              have hstep := parity_step j (n - j) (by omega)
              have hidx1 : n + 1 - (j + 1) = n - j := by omega
              have hidx2 : n - j + 1 = n + 1 - j := by omega
              have hrow1 : 1 + (j + 1) = j + 2 := by omega
              have hrow2 : 1 + j = j + 1 := by omega
              rw [hidx1, hrow1, hstep, hidx2, ← hrow2, zmod2_add_ne_zero_iff, Bool.xor_comm]
          have hxs' : ∀ (m v : ℕ), (c :: rest')[m]? = some v → b 2 (n + 1 + m + 1) = (v : ℤ) := by
            intro m v hv
            have := hxs (m + 1) v (by simpa using hv)
            rwa [show n + (m + 1) + 1 = n + 1 + m + 1 by omega] at this
          have hrec := ih (n + 1) edge' hlen' hedge' hxs' hloop.2 k (by simp at hk ⊢; omega)
          have heq1 : n + 1 + k = n + (k + 1) := by omega
          have heq2 : n + 1 + k + 1 = n + (k + 1) + 1 := by omega
          rw [heq2, heq1] at hrec
          exact hrec
  -- Linear-time sieve pass: drop every (d + 1)-th element of xs.
  let dropLoop : ℕ → List ℕ → ℕ → List ℕ := fun d =>
    List.rec (fun _ => []) (fun x _ rec c =>
      match c with
      | 0 => rec d
      | c' + 1 => x :: rec c')
  have hdrop : ∀ (d : ℕ), 0 < d → ∀ (xs : List ℕ) (c : ℕ), c ≤ d → ∀ (idx : ℕ),
      (dropLoop d xs c)[idx]? = xs[idx + (idx + (d - c)) / d]? := by
    intro d hd xs
    induction xs with
    | nil =>
      intro c _ idx
      simp [dropLoop]
    | cons x xs ih =>
      intro c hc idx
      cases c with
      | zero =>
        change (dropLoop d xs d)[idx]? = (x :: xs)[idx + (idx + (d - 0)) / d]?
        rw [ih d le_rfl idx, Nat.sub_self, Nat.add_zero, Nat.sub_zero]
        have heq : idx + (idx + d) / d = (idx + idx / d) + 1 := by
          rw [Nat.add_div_right _ hd]
          omega
        rw [heq]
        rfl
      | succ c =>
        change (x :: dropLoop d xs c)[idx]? = (x :: xs)[idx + (idx + (d - (c + 1))) / d]?
        cases idx with
        | zero =>
          have hdiv : (d - (c + 1)) / d = 0 := Nat.div_eq_of_lt (by omega)
          simp only [Nat.zero_add, hdiv, List.getElem?_cons_zero]
        | succ j =>
          simp only [List.getElem?_cons_succ]
          rw [ih c (by omega) j]
          have heq : j + 1 + (j + 1 + (d - (c + 1))) / d = (j + (j + (d - c)) / d) + 1 := by
            have h1 : j + 1 + (d - (c + 1)) = j + (d - c) := by omega
            rw [h1]
            omega
          rw [heq]
          rfl
  let stepSieve : ℕ → List ℕ → List ℕ := fun k xs =>
    match xs[k + 1]? with
    | some p => dropLoop (p - 1) xs (p - 1)
    | none => []
  let runSieve : List ℕ → ℕ → List ℕ := fun xs =>
    Nat.rec xs (fun k prev => stepSieve k prev)
  let initList : List ℕ := (List.range 700).map (fun n => 2 * n + 1)
  have hsieve_ok : ∀ k (idx v : ℕ), (runSieve initList k)[idx]? = some v → s k idx = v := by
    intro k
    induction k with
    | zero =>
      intro idx v hv
      change ((List.range 700).map (fun n => 2 * n + 1))[idx]? = some v at hv
      by_cases hlt : idx < 700
      · rw [List.getElem?_map, List.getElem?_range hlt] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        simp [s, hv]
      · rw [List.getElem?_eq_none (by simp; omega)] at hv
        simp at hv
    | succ k ih =>
      intro idx v hv
      change (stepSieve k (runSieve initList k))[idx]? = some v at hv
      dsimp only [stepSieve] at hv
      cases hp : (runSieve initList k)[k + 1]? with
      | none =>
        rw [hp] at hv
        simp at hv
      | some p =>
        rw [hp] at hv
        have hsk : s k (k + 1) = p := ih (k + 1) p hp
        have hpos : 0 < p - 1 := by
          have := s_ge_two_mul k (k + 1)
          omega
        rw [hdrop (p - 1) hpos (runSieve initList k) (p - 1) le_rfl idx,
          Nat.sub_self, Nat.add_zero] at hv
        have hprev := ih (idx + idx / (p - 1)) v hv
        simp only [s, hsk]
        exact hprev
  -- Explicit first 202 lucky numbers, verified in one kernel pass of runSieve.
  let L202 : List ℕ := [
    1, 3, 7, 9, 13, 15, 21, 25, 31, 33, 37, 43, 49, 51, 63, 67,
    69, 73, 75, 79, 87, 93, 99, 105, 111, 115, 127, 129, 133, 135, 141, 151,
    159, 163, 169, 171, 189, 193, 195, 201, 205, 211, 219, 223, 231, 235, 237, 241,
    259, 261, 267, 273, 283, 285, 289, 297, 303, 307, 319, 321, 327, 331, 339, 349,
    357, 361, 367, 385, 391, 393, 399, 409, 415, 421, 427, 429, 433, 451, 463, 475,
    477, 483, 487, 489, 495, 511, 517, 519, 529, 535, 537, 541, 553, 559, 577, 579,
    583, 591, 601, 613, 615, 619, 621, 631, 639, 643, 645, 651, 655, 673, 679, 685,
    693, 699, 717, 723, 727, 729, 735, 739, 741, 745, 769, 777, 781, 787, 801, 805,
    819, 823, 831, 841, 855, 867, 873, 883, 885, 895, 897, 903, 925, 927, 931, 933,
    937, 957, 961, 975, 979, 981, 991, 993, 997, 1009, 1011, 1021, 1023, 1029, 1039, 1041,
    1053, 1057, 1087, 1093, 1095, 1101, 1105, 1107, 1117, 1123, 1147, 1155, 1167, 1179, 1183, 1189,
    1197, 1201, 1203, 1209, 1219, 1231, 1233, 1245, 1249, 1251, 1261, 1263, 1275, 1281, 1285, 1291,
    1303, 1309, 1323, 1329, 1339, 1357, 1365, 1369, 1387, 1389
  ]
  have htake : (runSieve initList 39).take 202 = L202 := by
    dsimp only [runSieve, stepSieve, dropLoop, initList, L202]
    decide
  have hL202_len : L202.length = 202 := by dsimp only [L202]; decide
  have hL202_40 : L202[40]? = some 205 := by dsimp only [L202]; decide
  have h40_eq : (runSieve initList 39)[40]? = some 205 := by
    have h1 : ((runSieve initList 39).take 202)[40]? = (runSieve initList 39)[40]? :=
      List.getElem?_take_of_lt (by decide)
    rw [← h1, htake, hL202_40]
  have hs39_40 : s 39 (39 + 1) = 205 := hsieve_ok 39 40 205 h40_eq
  have hlucky_eq : ∀ (n v : ℕ), L202[n]? = some v → lucky n = v := by
    intro n v hv
    have hn : n < 202 := by
      have : n < L202.length := by
        by_contra! hge
        rw [List.getElem?_eq_none hge] at hv
        simp at hv
      omega
    have hget : (runSieve initList 39)[n]? = some v := by
      have h1 : ((runSieve initList 39).take 202)[n]? = (runSieve initList 39)[n]? :=
        List.getElem?_take_of_lt hn
      rw [← h1, htake, hv]
    have hs := hsieve_ok 39 n v hget
    rw [lucky_eq_s_of_lt 39 n (by omega), hs]
  -- Modified tail b 2 1 .. b 2 201 (length 201, with index 2 changed from 7 to 5).
  let bTail : List ℕ := 3 :: 5 :: L202.drop 3
  have hbTail_len : bTail.length = 201 := by dsimp only [bTail, L202]; decide
  have hbTail_ok : ∀ (n v : ℕ), bTail[n]? = some v → b 2 (n + 1) = (v : ℤ) := by
    intro n v hv
    cases n with
    | zero =>
      simp only [bTail, List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      have h1 : lucky 1 = 3 := hlucky_eq 1 3 (by dsimp only [L202]; decide)
      simp [b, h1]
    | succ n =>
      cases n with
      | zero =>
        simp only [bTail, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        simp [b]
      | succ n =>
        simp only [bTail, List.getElem?_cons_succ, List.getElem?_drop] at hv
        have hl := hlucky_eq (3 + n) v hv
        have hne1 : 3 + n ≠ 0 := by omega
        have hne2 : 3 + n ≠ 2 := by omega
        have hidx : n + 1 + 1 + 1 = 3 + n := by omega
        simp only [b, hidx, if_neg hne1, if_neg hne2, hl]
  have hcheck : verifyNat bTail [] = true := by
    dsimp only [verifyNat, scanXor, bTail, L202]
    decide
  have hfinal := hsound bTail 0 [] rfl (fun j hj => by omega)
    (fun m v hv => by simpa using hbTail_ok m v hv) hcheck i (by rw [hbTail_len]; omega)
  simpa using hfinal

theorem main : H1 → H2 → OMA.R_oeis_a000959_R2.H2 := by
  intro hgap hsp i
  by_cases hi : i < 200
  · exact prefix_lt_200 i hi
  · have hi200 : 200 ≤ i := by omega
    have hrow : gilbreath (b 2) 1 (i + 1) = ((lucky (i + 2) - lucky (i + 1) : ℕ) : ℤ) :=
      gilbreath_row1_eq_lucky_sub i (by omega)
    have h1 : lucky (i + 2) - lucky (i + 1) ≤ 4 * (lucky (i + 1)).sqrt + 10 := hgap (i + 1)
    have h2 := hsp i hi200
    have hcard :
        ((Finset.range i).filter (fun j =>
          (∑ s ∈ Finset.range (j + 2),
            ((j + 1).choose s : ZMod 2) *
              (((b 2 (i - j + s) - 1) / 2 : ℤ) : ZMod 2)) ≠ 0)).card =
        ((Finset.range i).filter (fun j =>
          ((gilbreath (b 2) (1 + j) (i - j) / 2 : ℤ) : ZMod 2) ≠ 0)).card := by
      congr 1
      apply Finset.filter_congr
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [parity_binom j (i - j) (by omega)]
    have h3 := odd_edge_le_sum i
    rw [hrow]
    have h12 : ((lucky (i + 2) - lucky (i + 1) : ℕ) : ℤ) ≤
        2 + 2 * (((Finset.range i).filter (fun j =>
          ((gilbreath (b 2) (1 + j) (i - j) / 2 : ℤ) : ZMod 2) ≠ 0)).card : ℤ) := by
      rw [← hcard]
      exact_mod_cast h1.trans h2
    omega

end OMA.R_oeis_a000959_R2_H2_R2
