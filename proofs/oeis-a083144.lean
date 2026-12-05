import OMAStatements.S_oeis_a083144

/-!
Original proof of OEIS A083144:
For every `n ≥ 1`, there exists an `n`-digit base-10 palindrome divisible by `nthPrime n`.

Method:
1. Represent `n`-digit palindromes via symmetric digit functions `f : Fin n → ℕ` with `f 0 ≠ 0`.
2. Pack `k` disjoint odd-length palindromic sub-blocks of length `L = 2 * B - 1` into the left
   half `{1, ..., n / 2 - 1}` and mirror them to the right half. Because each sub-block is itself
   a palindrome, its residue modulo `p` scales cleanly by `W j = 10^(n - j - L) + 10^j`.
3. For any prime `p ≥ 13`, `99 ≠ 0 (mod p)`, so at least one of every two adjacent offsets
   `j, j + 1` has `W j ≠ 0 (mod p)`.
4. Each sub-block of top-`B`-digit palindromes `< p` gives `min (10 ^ B) (p / 10 ^ (B - 1))`
   distinct residues mod `p`. Iterated Cauchy–Davenport covers all of `ZMod p` (including `0`).
5. A pure-`ℕ` central binomial bound `4^m ≤ (2m + 1) * (2m)^n` closes all `p ≥ 25000`;
   disjoint dyadic prime counts cover `500 ≤ p < 25000`; 4-digit-pair witnesses cover `n ≤ 95`.
-/

namespace OMA.P_oeis_a083144

open Finset
open scoped Pointwise BigOperators

private def HasPalMul (n p : ℕ) : Prop :=
  ∃ m : ℕ, (Nat.digits 10 m).length = n ∧ (Nat.digits 10 m).Palindrome ∧ p ∣ m

private lemma ofDigits_ofFn_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    Nat.ofDigits 10 (List.ofFn f) = ∑ i : Fin n, f i * 10 ^ i.val := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih (fun i => f i.succ), Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private lemma hasPalMul_of_symm {n p : ℕ} (hn : 0 < n) (f : Fin n → ℕ)
    (hdig : ∀ i, f i < 10) (hhead : f ⟨0, hn⟩ ≠ 0)
    (hsym : ∀ i : Fin n, f ⟨n - 1 - i.val, by omega⟩ = f i)
    (hdvd : ((∑ i : Fin n, f i * 10 ^ i.val : ℕ) : ZMod p) = 0) :
    HasPalMul n p := by
  let L : List ℕ := List.ofFn f
  have hmem : ∀ x ∈ L, x < 10 := by
    intro x hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact hdig i
  have hpal : L.Palindrome := by
    apply List.Palindrome.of_reverse_eq
    apply List.ext_getElem
    · simp [L]
    · intro i hi1 hi2
      have hin : i < n := by simpa [L] using hi2
      rw [List.getElem_reverse]
      simp only [L, List.length_ofFn, List.getElem_ofFn]
      exact hsym ⟨i, hin⟩
  have hlast : ∀ h : L ≠ [], L.getLast h ≠ 0 := by
    intro hne
    rw [List.getLast_eq_getElem]
    simp only [L, List.length_ofFn, List.getElem_ofFn]
    have h0 := hsym ⟨0, hn⟩
    simpa using h0.symm ▸ hhead
  refine ⟨Nat.ofDigits 10 L, ?_, ?_, ?_⟩
  · rw [Nat.digits_ofDigits 10 (by decide) L hmem hlast]; exact List.length_ofFn
  · rw [Nat.digits_ofDigits 10 (by decide) L hmem hlast]; exact hpal
  · rw [ofDigits_ofFn_eq_sum]; exact (ZMod.natCast_eq_zero_iff _ _).mp hdvd

/-! ### Part 1: Odd-length palindromic sub-blocks -/

private def palDigit (B x t : ℕ) : ℕ :=
  if t < B - 1 then (x / 10 ^ (B - 1 - t)) % 10
  else (x / 10 ^ (t - (B - 1))) % 10

private lemma palDigit_lt (B x t : ℕ) : palDigit B x t < 10 := by
  unfold palDigit; split_ifs <;> exact Nat.mod_lt _ (by decide)

private lemma palDigit_symm {B : ℕ} (hB : 1 ≤ B) (x : ℕ) (t : Fin (2 * B - 1)) :
    palDigit B x (2 * B - 1 - 1 - t.val) = palDigit B x t.val := by
  unfold palDigit
  have ht : t.val < 2 * B - 1 := t.isLt
  split_ifs with h1 h2 h3
  · omega
  · congr 3; omega
  · congr 3; omega
  · congr 3; omega

private def palVal (B x : ℕ) : ℕ :=
  ∑ t : Fin (2 * B - 1), palDigit B x t.val * 10 ^ t.val

private lemma sum_digits_div_pow (m x : ℕ) (hx : x < 10 ^ m) :
    ∑ i : Fin m, ((x / 10 ^ i.val) % 10) * 10 ^ i.val = x := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [Nat.lt_one_iff.mp hx]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hq : x / 10 < 10 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      rw [pow_succ] at hx; exact hx
    have hsub : ∑ i : Fin m, (x / (10 * 10 ^ i.val) % 10) * (10 * 10 ^ i.val) =
        10 * ∑ i : Fin m, ((x / 10) / 10 ^ i.val % 10) * 10 ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Nat.div_div_eq_div_mul]; ring
    rw [hsub, ih (x / 10) hq]
    exact Nat.mod_add_div x 10

private lemma palVal_div_pow {B x : ℕ} (hB : 1 ≤ B) (hx : x < 10 ^ B) :
    palVal B x / 10 ^ (B - 1) = x := by
  unfold palVal
  let low := ∑ t : Fin (2 * B - 1), if t.val < B - 1 then palDigit B x t.val * 10 ^ t.val else 0
  let high := ∑ t : Fin (2 * B - 1), if B - 1 ≤ t.val then palDigit B x t.val * 10 ^ t.val else 0
  have hsplit : ∑ t : Fin (2 * B - 1), palDigit B x t.val * 10 ^ t.val = low + high := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.val < B - 1
    · have : ¬ B - 1 ≤ t.val := by omega
      simp [ht, this]
    · have : B - 1 ≤ t.val := by omega
      simp [ht, this]
  have hlow_lt : low < 10 ^ (B - 1) := by
    have hlow_eq : low = ∑ i : Fin (B - 1), palDigit B x i.val * 10 ^ i.val := by
      dsimp [low]; rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (t : Fin (2 * B - 1)) ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ h; exact Fin.ext (by simpa using h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro t _; rfl
    have hle : low ≤ ∑ i : Fin (B - 1), 9 * 10 ^ i.val := by
      rw [hlow_eq]
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := palDigit_lt B x i.val; omega)
    have hgeom : ∀ r : ℕ, ∑ i : Fin r, 9 * 10 ^ i.val + 1 = 10 ^ r := by
      intro r; induction r with
      | zero => simp
      | succ r ihr =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [pow_succ]; omega
    have := hgeom (B - 1); omega
  have hhigh_eq : high = 10 ^ (B - 1) * x := by
    dsimp [high]; rw [← Finset.sum_filter]
    have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * B - 1) => B - 1 ≤ t.val),
        palDigit B x t.val * 10 ^ t.val =
        ∑ i : Fin B, ((x / 10 ^ i.val) % 10) * 10 ^ (B - 1 + i.val) := by
      refine Finset.sum_bij (fun (t : Fin (2 * B - 1)) ht => ⟨t.val - (B - 1), by
          have := (Finset.mem_filter.mp ht).2; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.val - (B - 1) = b.val - (B - 1) := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨B - 1 + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        ext; dsimp; omega
      · intro t ht
        have ht' := (Finset.mem_filter.mp ht).2
        have hnot : ¬ t.val < B - 1 := by omega
        unfold palDigit; simp only [hnot, ↓reduceIte]; congr 2; omega
    rw [hbij]
    have hmul : ∑ i : Fin B, (x / 10 ^ i.val % 10) * 10 ^ (B - 1 + i.val) =
        10 ^ (B - 1) * ∑ i : Fin B, (x / 10 ^ i.val % 10) * 10 ^ i.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [pow_add]; ring
    rw [hmul, sum_digits_div_pow B x hx]
  rw [hsplit, hhigh_eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow_lt, zero_add]

private lemma palVal_lt {B x M : ℕ} (hB : 1 ≤ B) (hxB : x < 10 ^ B) (hxM : x < M) :
    palVal B x < M * 10 ^ (B - 1) := by
  have hdiv := palVal_div_pow hB hxB
  have hmod := Nat.mod_lt (palVal B x) (show 0 < 10 ^ (B - 1) by positivity)
  have hdecomp := Nat.div_add_mod (palVal B x) (10 ^ (B - 1))
  rw [hdiv] at hdecomp
  have hle : (x + 1) * 10 ^ (B - 1) ≤ M * 10 ^ (B - 1) := Nat.mul_le_mul_right _ hxM
  nlinarith

private lemma palVal_inj {B : ℕ} (hB : 1 ≤ B) {x y : ℕ} (hx : x < 10 ^ B) (hy : y < 10 ^ B)
    (h : palVal B x = palVal B y) : x = y := by
  rw [← palVal_div_pow hB hx, ← palVal_div_pow hB hy, h]

/-! ### Part 2: Disjoint palindromic sub-blocks and Cauchy–Davenport -/

private lemma block_weight_ne_zero {p : ℕ} [Fact p.Prime] (hp13 : 13 ≤ p)
    (n L j : ℕ) (hjn : j + L + 1 ≤ n) :
    ((10 : ZMod p) ^ (n - j - L) + (10 : ZMod p) ^ j) ≠ 0 ∨
    ((10 : ZMod p) ^ (n - (j + 1) - L) + (10 : ZMod p) ^ (j + 1)) ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have h10 : (10 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp (by simpa using hz)
    have : p ≤ 10 := Nat.le_of_dvd (by decide) hd
    omega
  have h99 : (99 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 99 := (ZMod.natCast_eq_zero_iff 99 p).mp (by simpa using hz)
    have hp : p.Prime := Fact.out
    rcases hp.dvd_mul.mp (show p ∣ 9 * 11 by simpa using hd) with h9 | h11
    · have : p ≤ 9 := Nat.le_of_dvd (by decide) h9; omega
    · have : p ≤ 11 := Nat.le_of_dvd (by decide) h11; omega
  have hpow : (10 : ZMod p) * (10 : ZMod p) ^ (n - (j + 1) - L) = (10 : ZMod p) ^ (n - j - L) := by
    rw [← pow_succ']; congr 1; omega
  have h2' : (10 : ZMod p) ^ (n - j - L) + (10 : ZMod p) ^ (j + 2) = 0 := by
    have := congrArg ((10 : ZMod p) * ·) h2
    simp only [mul_add, mul_zero, hpow] at this
    rw [show (10 : ZMod p) * (10 : ZMod p) ^ (j + 1) = (10 : ZMod p) ^ (j + 2) by ring] at this
    exact this
  have hdiff : (99 : ZMod p) * (10 : ZMod p) ^ j = 0 := by
    calc (99 : ZMod p) * (10 : ZMod p) ^ j
        = ((10 : ZMod p) ^ (n - j - L) + (10 : ZMod p) ^ (j + 2)) -
          ((10 : ZMod p) ^ (n - j - L) + (10 : ZMod p) ^ j) := by ring
      _ = 0 - 0 := by rw [h2', h1]
      _ = 0 := sub_self 0
  rcases mul_eq_zero.mp hdiff with h99z | hpowz
  · exact h99 h99z
  · exact pow_ne_zero j h10 hpowz

private lemma sum_fin_pal_mirror {n L j : ℕ} (hjn : j + L ≤ n)
    (g : Fin L → ℕ) (hgsym : ∀ t : Fin L, g ⟨L - 1 - t.val, by omega⟩ = g t) :
    ∑ t : Fin L, g t * 10 ^ (n - 1 - (j + t.val)) =
      10 ^ (n - j - L) * ∑ t : Fin L, g t * 10 ^ t.val := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun (t : Fin L) _ => ⟨L - 1 - t.val, by omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b _ h; have hv : L - 1 - a.val = L - 1 - b.val := congrArg Fin.val h; exact Fin.ext (by omega)
  · intro t _; exact ⟨⟨L - 1 - t.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro t _; dsimp only; rw [hgsym t, ← mul_left_comm, ← pow_add]; congr 2; omega

private lemma card_sum_blocks {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) (S0 : Finset (ZMod p)) (S : Fin k → Finset (ZMod p)) (M : ℕ),
      S0.Nonempty → (∀ r, M ≤ (S r).card) → 1 ≤ M →
      min p (S0.card + k * (M - 1)) ≤ (S0 + ∑ r : Fin k, S r).card := by
  intro k; induction k with
  | zero =>
    intro S0 _ _ _ _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_mul]
    exact min_le_right _ _
  | succ k ih =>
    intro S0 S M hS0 hcard hM
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    have hprev := ih S0 (fun r => S r.castSucc) M hS0 (fun r => hcard r.castSucc) hM
    have hne1 : (S0 + ∑ r : Fin k, S r.castSucc).Nonempty := by
      have : 0 < (S0 + ∑ r : Fin k, S r.castSucc).card := by
        have := hS0.card_pos; have := hp.pos; omega
      exact Finset.card_pos.mp this
    have hne2 : (S (Fin.last k)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le hM (hcard (Fin.last k)))
    have hcd := ZMod.cauchy_davenport hp hne1 hne2
    have hlast := hcard (Fin.last k); have hS0pos : 1 ≤ S0.card := hS0.card_pos
    have hstep : min p (S0.card + (k + 1) * (M - 1)) ≤
        min p ((S0 + ∑ r : Fin k, S r.castSucc).card + (S (Fin.last k)).card - 1) := by
      rw [Nat.add_mul, one_mul]; omega
    exact hstep.trans hcd

private lemma mem_sum_fin_zmod {p : ℕ} : ∀ (m : ℕ) (T : Fin m → Finset (ZMod p)) (z : ZMod p),
    z ∈ ∑ r : Fin m, T r → ∃ g : Fin m → ZMod p, (∀ r, g r ∈ T r) ∧ ∑ r, g r = z := by
  intro m; induction m with
  | zero =>
    intro T z hz; simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_zero] at hz
    exact ⟨Fin.elim0, fun r => r.elim0, by simp [hz]⟩
  | succ m ihm =>
    intro T z hz; rw [Fin.sum_univ_castSucc] at hz
    rcases Finset.mem_add.mp hz with ⟨z1, hz1, z2, hz2, rfl⟩
    rcases ihm (fun r => T r.castSucc) z1 hz1 with ⟨g1, hg1, hsum1⟩
    refine ⟨Fin.snoc g1 z2, ?_, ?_⟩
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simpa using hz2
      · intro r'; simpa using hg1 r'
    · rw [Fin.sum_univ_castSucc]; simp [hsum1]

private lemma exists_zero_of_card_blocks {p : ℕ} (hp : p.Prime)
    (k : ℕ) (S0 : Finset (ZMod p)) (S : Fin k → Finset (ZMod p)) (M : ℕ)
    (hS0 : S0.Nonempty) (hcard : ∀ r, M ≤ (S r).card) (hM : 1 ≤ M)
    (hcover : p ≤ S0.card + k * (M - 1)) :
    ∃ a0 ∈ S0, ∃ gv : Fin k → ZMod p, (∀ r, gv r ∈ S r) ∧ a0 + ∑ r, gv r = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcd := card_sum_blocks hp k S0 S M hS0 hcard hM
  have hfull : (S0 + ∑ r : Fin k, S r).card = p := by
    apply le_antisymm
    · simpa [ZMod.card] using Finset.card_le_univ (S0 + ∑ r : Fin k, S r)
    · exact (le_min le_rfl hcover).trans hcd
  have hzero : (0 : ZMod p) ∈ S0 + ∑ r : Fin k, S r := by
    have huniv : S0 + ∑ r : Fin k, S r = Finset.univ :=
      Finset.eq_univ_of_card (S0 + ∑ r : Fin k, S r) (by simpa [ZMod.card] using hfull)
    rw [huniv]
    exact Finset.mem_univ 0
  rcases Finset.mem_add.mp hzero with ⟨a0, ha0, asum, hasum, htot⟩
  rcases mem_sum_fin_zmod k S asum hasum with ⟨gv, hgv, hgv_sum⟩
  exact ⟨a0, ha0, gv, hgv, by rwa [hgv_sum]⟩

private lemma hasPalMul_from_blocks {n p B k c0 : ℕ} (hB : 1 ≤ B) (hn : 2 ≤ n)
    (hc0_lo : 1 ≤ c0) (hc0_hi : c0 ≤ 9) (j xv : Fin k → ℕ)
    (hj_lo : ∀ r, 1 ≤ j r) (hj_hi : ∀ r, j r + (2 * B - 1) ≤ n / 2)
    (hj_disj : ∀ r1 r2 : Fin k, r1 < r2 → j r1 + (2 * B - 1) ≤ j r2)
    (hzero : ((c0 * (10 ^ (n - 1) + 1) +
      ∑ r : Fin k, palVal B (xv r) * (10 ^ (n - j r - (2 * B - 1)) + 10 ^ (j r)) : ℕ) : ZMod p) = 0) :
    HasPalMul n p := by
  let L := 2 * B - 1
  let leftDig (r : Fin k) (i : ℕ) : ℕ :=
    if j r ≤ i ∧ i < j r + L then palDigit B (xv r) (i - j r) else 0
  let rightDig (r : Fin k) (i : ℕ) : ℕ :=
    if j r ≤ n - 1 - i ∧ n - 1 - i < j r + L then palDigit B (xv r) (n - 1 - i - j r) else 0
  let f : Fin n → ℕ := fun i =>
    (if i.val = 0 ∨ i.val = n - 1 then c0 else 0) +
    ∑ r : Fin k, (leftDig r i.val + rightDig r i.val)
  have hpair_disj : ∀ (r1 r2 : Fin k) (i : ℕ), r1 ≠ r2 →
      j r1 ≤ i → i < j r1 + L → ¬ (j r2 ≤ i ∧ i < j r2 + L) := by
    intro r1 r2 i hne h1 h2 ⟨h3, h4⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hj_disj r1 r2 hlt; dsimp [L] at *; omega
    · have := hj_disj r2 r1 hgt; dsimp [L] at *; omega
  have hlr_disj : ∀ (r1 r2 : Fin k) (i : ℕ), i < n →
      j r1 ≤ i → i < j r1 + L → ¬ (j r2 ≤ n - 1 - i ∧ n - 1 - i < j r2 + L) := by
    intro r1 r2 i hi h1 h2 ⟨h3, h4⟩
    have := hj_hi r1; have := hj_hi r2; dsimp [L] at *; omega
  have houter_disj : ∀ (r : Fin k) (i : ℕ), i < n →
      (i = 0 ∨ i = n - 1) → leftDig r i = 0 ∧ rightDig r i = 0 := by
    intro r i hi hor; have := hj_lo r; have := hj_hi r
    constructor <;> [dsimp [leftDig]; dsimp [rightDig]] <;> split_ifs <;> first | (dsimp [L] at *; omega) | rfl
  have hdig : ∀ i : Fin n, f i < 10 := by
    intro i
    by_cases hout : i.val = 0 ∨ i.val = n - 1
    · have hzr : ∀ r : Fin k, leftDig r i.val + rightDig r i.val = 0 := by
        intro r; rcases houter_disj r i.val i.isLt hout with ⟨hl, hr⟩; omega
      simp only [f, hout, ↓reduceIte, hzr, Finset.sum_const_zero, add_zero]; omega
    · by_cases hleft : ∃ r0 : Fin k, j r0 ≤ i.val ∧ i.val < j r0 + L
      · rcases hleft with ⟨r0, hl1, hl2⟩
        have hsum_eq : ∑ r : Fin k, (leftDig r i.val + rightDig r i.val) =
            palDigit B (xv r0) (i.val - j r0) := by
          rw [Finset.sum_eq_single r0]
          · have hr0 : rightDig r0 i.val = 0 := by
              dsimp [rightDig]; split_ifs with hr
              · exact (hlr_disj r0 r0 i.val i.isLt hl1 hl2 hr).elim
              · rfl
            simp [leftDig, hl1, hl2, hr0]
          · intro r _ hne
            have hl : leftDig r i.val = 0 := by
              dsimp [leftDig]; split_ifs with hl' <;> [exact (hpair_disj r0 r i.val hne.symm hl1 hl2 hl').elim; rfl]
            have hr : rightDig r i.val = 0 := by
              dsimp [rightDig]; split_ifs with hr' <;> [exact (hlr_disj r0 r i.val i.isLt hl1 hl2 hr').elim; rfl]
            omega
          · intro h; exact (h (Finset.mem_univ r0)).elim
        simp only [f, hout, ↓reduceIte, zero_add, hsum_eq]; exact palDigit_lt B (xv r0) _
      · by_cases hright : ∃ r0 : Fin k, j r0 ≤ n - 1 - i.val ∧ n - 1 - i.val < j r0 + L
        · rcases hright with ⟨r0, hr1, hr2⟩
          have hsum_eq : ∑ r : Fin k, (leftDig r i.val + rightDig r i.val) =
              palDigit B (xv r0) (n - 1 - i.val - j r0) := by
            rw [Finset.sum_eq_single r0]
            · have hl0 : leftDig r0 i.val = 0 := by
                dsimp [leftDig]; split_ifs with hl <;> [exact (hleft ⟨r0, hl⟩).elim; rfl]
              simp [rightDig, hr1, hr2, hl0]
            · intro r _ hne
              have hl : leftDig r i.val = 0 := by
                dsimp [leftDig]; split_ifs with hl' <;> [exact (hleft ⟨r, hl'⟩).elim; rfl]
              have hr : rightDig r i.val = 0 := by
                dsimp [rightDig]; split_ifs with hr' <;> [exact (hpair_disj r0 r (n - 1 - i.val) hne.symm hr1 hr2 hr').elim; rfl]
              omega
            · intro h; exact (h (Finset.mem_univ r0)).elim
          simp only [f, hout, ↓reduceIte, zero_add, hsum_eq]; exact palDigit_lt B (xv r0) _
        · have hsum_eq : ∑ r : Fin k, (leftDig r i.val + rightDig r i.val) = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            have hl : leftDig r i.val = 0 := by
              dsimp [leftDig]; split_ifs with hl' <;> [exact (hleft ⟨r, hl'⟩).elim; rfl]
            have hr : rightDig r i.val = 0 := by
              dsimp [rightDig]; split_ifs with hr' <;> [exact (hright ⟨r, hr'⟩).elim; rfl]
            omega
          simp only [f, hout, ↓reduceIte, zero_add, hsum_eq]; decide
  have hhead : f ⟨0, by omega⟩ ≠ 0 := by
    have hzr : ∀ r : Fin k, leftDig r 0 + rightDig r 0 = 0 := by
      intro r; rcases houter_disj r 0 (by omega) (Or.inl rfl) with ⟨hl, hr⟩; omega
    simp only [f, true_or, ↓reduceIte, hzr, Finset.sum_const_zero, add_zero]; omega
  have hsym : ∀ i : Fin n, f ⟨n - 1 - i.val, by omega⟩ = f i := by
    intro i; have hi := i.isLt; dsimp only [f]
    apply congrArg₂ (· + ·)
    · have hiff : (n - 1 - i.val = 0 ∨ n - 1 - i.val = n - 1) ↔ (i.val = 0 ∨ i.val = n - 1) := by omega
      simp [hiff]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hsub : n - 1 - (n - 1 - i.val) = i.val := by omega
      dsimp only [leftDig, rightDig]; rw [hsub, add_comm]
  have hval : ∑ i : Fin n, f i * 10 ^ i.val =
      c0 * (10 ^ (n - 1) + 1) + ∑ r : Fin k, palVal B (xv r) * (10 ^ (n - j r - L) + 10 ^ (j r)) := by
    have hsplit : ∑ i : Fin n, f i * 10 ^ i.val =
        (∑ i : Fin n, (if i.val = 0 ∨ i.val = n - 1 then c0 else 0) * 10 ^ i.val) +
        ∑ r : Fin k, ((∑ i : Fin n, leftDig r i.val * 10 ^ i.val) +
          ∑ i : Fin n, rightDig r i.val * 10 ^ i.val) := by
      calc ∑ i : Fin n, f i * 10 ^ i.val
          = ∑ i : Fin n, ((if i.val = 0 ∨ i.val = n - 1 then c0 else 0) * 10 ^ i.val +
              ∑ r : Fin k, (leftDig r i.val * 10 ^ i.val + rightDig r i.val * 10 ^ i.val)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [f, add_mul, Finset.sum_mul]
        _ = (∑ i : Fin n, (if i.val = 0 ∨ i.val = n - 1 then c0 else 0) * 10 ^ i.val) +
            ∑ i : Fin n, ∑ r : Fin k, (leftDig r i.val * 10 ^ i.val + rightDig r i.val * 10 ^ i.val) :=
            Finset.sum_add_distrib
        _ = (∑ i : Fin n, (if i.val = 0 ∨ i.val = n - 1 then c0 else 0) * 10 ^ i.val) +
            ∑ r : Fin k, ∑ i : Fin n, (leftDig r i.val * 10 ^ i.val + rightDig r i.val * 10 ^ i.val) := by
            rw [Finset.sum_comm]
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun r _ => Finset.sum_add_distrib
    rw [hsplit]
    apply congrArg₂ (· + ·)
    · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨n - 1, by omega⟩ hne]
      · simp; ring
      · intro i _ h01
        have hi0 : i.val ≠ 0 := fun hv => h01.1 (Fin.ext hv)
        have hi1 : i.val ≠ n - 1 := fun hv => h01.2 (Fin.ext hv)
        simp [hi0, hi1]
      · simp
      · simp
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hleft_sum : ∑ i : Fin n, leftDig r i.val * 10 ^ i.val = 10 ^ (j r) * palVal B (xv r) := by
        have hhi := hj_hi r; dsimp only [leftDig]; simp only [ite_mul, zero_mul]; rw [← Finset.sum_filter]
        have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin n => j r ≤ i.val ∧ i.val < j r + L),
            palDigit B (xv r) (i.val - j r) * 10 ^ i.val =
            ∑ t : Fin L, palDigit B (xv r) t.val * 10 ^ (j r + t.val) := by
          refine Finset.sum_bij (fun (i : Fin n) hi => ⟨i.val - j r, by have := (Finset.mem_filter.mp hi).2; omega⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro a ha b hb h
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            have hv : a.val - j r = b.val - j r := congrArg Fin.val h; exact Fin.ext (by omega)
          · intro t _
            refine ⟨⟨j r + t.val, by dsimp [L] at *; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
            ext; dsimp; omega
          · intro i hi; have hi' := (Finset.mem_filter.mp hi).2; congr 2; dsimp only; omega
        rw [hbij, palVal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_; rw [pow_add]; ring
      have hright_sum : ∑ i : Fin n, rightDig r i.val * 10 ^ i.val =
          10 ^ (n - j r - L) * palVal B (xv r) := by
        have hhi := hj_hi r; dsimp only [rightDig]; simp only [ite_mul, zero_mul]; rw [← Finset.sum_filter]
        have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin n => j r ≤ n - 1 - i.val ∧ n - 1 - i.val < j r + L),
            palDigit B (xv r) (n - 1 - i.val - j r) * 10 ^ i.val =
            ∑ t : Fin L, palDigit B (xv r) t.val * 10 ^ (n - 1 - (j r + t.val)) := by
          refine Finset.sum_bij (fun (i : Fin n) hi => ⟨n - 1 - i.val - j r, by have := (Finset.mem_filter.mp hi).2; omega⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro a ha b hb h
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            have := a.isLt; have := b.isLt
            have hv : n - 1 - a.val - j r = n - 1 - b.val - j r := congrArg Fin.val h; exact Fin.ext (by omega)
          · intro t _
            refine ⟨⟨n - 1 - (j r + t.val), by dsimp [L] at *; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; dsimp [L] at *; omega⟩, ?_⟩
            ext; dsimp; omega
          · intro i hi; have hi' := (Finset.mem_filter.mp hi).2; have := i.isLt; congr 2; dsimp only; omega
        rw [hbij]
        exact sum_fin_pal_mirror (by dsimp [L] at *; omega) (fun t => palDigit B (xv r) t.val) (fun t => palDigit_symm hB (xv r) t)
      rw [hleft_sum, hright_sum]; ring
  exact hasPalMul_of_symm (by omega) f hdig hhead hsym (by rw [hval]; exact hzero)

private theorem hasPalMul_of_blocks {n p B : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hB : 1 ≤ B) (hn : 2 ≤ n)
    (hM1 : 1 ≤ min (10 ^ B) (p / 10 ^ (B - 1)))
    (hcover : p ≤ 9 + ((n / 2 - 1) / (2 * B)) * (min (10 ^ B) (p / 10 ^ (B - 1)) - 1)) :
    HasPalMul n p := by
  have : Fact p.Prime := ⟨hp⟩
  let L := 2 * B - 1
  let M := min (10 ^ B) (p / 10 ^ (B - 1))
  let k := (n / 2 - 1) / (2 * B)
  by_cases hw0 : ((10 : ZMod p) ^ (n - 1) + 1) = 0
  · let f : Fin n → ℕ := fun i => if i.val = 0 ∨ i.val = n - 1 then 1 else 0
    apply hasPalMul_of_symm (by omega) f
    · intro i; dsimp [f]; split_ifs <;> decide
    · simp [f]
    · intro i; dsimp [f]; have hi := i.isLt
      have hiff : (n - 1 - i.val = 0 ∨ n - 1 - i.val = n - 1) ↔ (i.val = 0 ∨ i.val = n - 1) := by omega
      simp [hiff]
    · have hsum : ∑ i : Fin n, f i * 10 ^ i.val = 10 ^ (n - 1) + 1 := by
        have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨n - 1, by omega⟩ hne]
        · simp [f, add_comm]
        · intro i _ h01
          have hi0 : i.val ≠ 0 := fun hv => h01.1 (Fin.ext hv)
          have hi1 : i.val ≠ n - 1 := fun hv => h01.2 (Fin.ext hv)
          simp [f, hi0, hi1]
        · simp
        · simp
      rw [hsum]; push_cast; exact hw0
  · have hwin : ∀ r : Fin k, ∃ j : ℕ, (j = 1 + r.val * (2 * B) ∨ j = 2 + r.val * (2 * B)) ∧
        ((10 : ZMod p) ^ (n - j - L) + (10 : ZMod p) ^ j) ≠ 0 := by
      intro r
      have hr : r.val < k := r.isLt
      have hk : k * (2 * B) ≤ n / 2 - 1 := Nat.div_mul_le_self _ _
      have hstep : (r.val + 1) * (2 * B) ≤ k * (2 * B) := Nat.mul_le_mul_right _ hr
      have hexp : (r.val + 1) * (2 * B) = r.val * (2 * B) + 2 * B := by ring
      have hbound : 1 + r.val * (2 * B) + L + 1 ≤ n := by dsimp [L]; omega
      rcases block_weight_ne_zero hp13 n L (1 + r.val * (2 * B)) hbound with ha | hb
      · exact ⟨1 + r.val * (2 * B), Or.inl rfl, ha⟩
      · refine ⟨2 + r.val * (2 * B), Or.inr rfl, ?_⟩
        simpa only [show 1 + r.val * (2 * B) + 1 = 2 + r.val * (2 * B) by omega] using hb
    choose j hj_pos hj_ne using hwin
    have hj_lo : ∀ r : Fin k, 1 ≤ j r := by intro r; rcases hj_pos r with h | h <;> omega
    have hj_hi : ∀ r : Fin k, j r + L ≤ n / 2 := by
      intro r
      have hr : r.val < k := r.isLt
      have hk : k * (2 * B) ≤ n / 2 - 1 := Nat.div_mul_le_self _ _
      have hstep : (r.val + 1) * (2 * B) ≤ k * (2 * B) := Nat.mul_le_mul_right _ hr
      have hexp : (r.val + 1) * (2 * B) = r.val * (2 * B) + 2 * B := by ring
      rcases hj_pos r with h | h <;> dsimp [L] at * <;> omega
    have hj_disj : ∀ r1 r2 : Fin k, r1 < r2 → j r1 + L ≤ j r2 := by
      intro r1 r2 hlt
      have hmul : (r1.val + 1) * (2 * B) ≤ r2.val * (2 * B) := Nat.mul_le_mul_right _ hlt
      have hexp : (r1.val + 1) * (2 * B) = r1.val * (2 * B) + 2 * B := by ring
      rcases hj_pos r1 with h1 | h1 <;> rcases hj_pos r2 with h2 | h2 <;> dsimp [L] at * <;> omega
    let W0 : ZMod p := (10 : ZMod p) ^ (n - 1) + 1
    let S0 : Finset (ZMod p) := (Finset.Icc (1 : ℕ) 9).image (fun c : ℕ => (c : ZMod p) * W0)
    let W : Fin k → ZMod p := fun r => (10 : ZMod p) ^ (n - j r - L) + (10 : ZMod p) ^ (j r)
    let S : Fin k → Finset (ZMod p) := fun r => (Finset.range M).image (fun x => (palVal B x : ZMod p) * W r)
    have hS0_card : S0.card = 9 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        have hcast : (a : ZMod p) = (b : ZMod p) := mul_right_cancel₀ hw0 hab
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        exact hval
    have hS_card : ∀ r : Fin k, (S r).card = M := by
      intro r
      rw [Finset.card_image_of_injOn]
      · simp
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_range] at hx hy
        have hxB : x < 10 ^ B := lt_of_lt_of_le hx (min_le_left _ _)
        have hyB : y < 10 ^ B := lt_of_lt_of_le hy (min_le_left _ _)
        have hxP : palVal B x < p :=
          lt_of_lt_of_le (palVal_lt hB hxB (lt_of_lt_of_le hx (min_le_right _ _))) (Nat.div_mul_le_self p _)
        have hyP : palVal B y < p :=
          lt_of_lt_of_le (palVal_lt hB hyB (lt_of_lt_of_le hy (min_le_right _ _))) (Nat.div_mul_le_self p _)
        have hcast : (palVal B x : ZMod p) = (palVal B y : ZMod p) := mul_right_cancel₀ (hj_ne r) hxy
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt hxP, ZMod.val_natCast_of_lt hyP] at hval
        exact palVal_inj hB hxB hyB hval
    rcases exists_zero_of_card_blocks hp k S0 S M
      (Finset.card_pos.mp (by omega)) (fun r => (hS_card r).ge) hM1
      (by rw [hS0_card]; exact hcover) with ⟨a0, ha0, gv, hgv, htot⟩
    rcases Finset.mem_image.mp ha0 with ⟨c0, hc0, rfl⟩
    have hpick : ∀ r : Fin k, ∃ x < M, (palVal B x : ZMod p) * W r = gv r := by
      intro r; rcases Finset.mem_image.mp (hgv r) with ⟨x, hx, hxe⟩
      exact ⟨x, Finset.mem_range.mp hx, hxe⟩
    choose xv _ hxv_eq using hpick
    have hc0_b : 1 ≤ c0 ∧ c0 ≤ 9 := Finset.mem_Icc.mp hc0
    apply hasPalMul_from_blocks hB hn hc0_b.1 hc0_b.2 j xv hj_lo hj_hi hj_disj
    push_cast
    have hcast_sum : ∑ r : Fin k, (palVal B (xv r) : ZMod p) *
        ((10 : ZMod p) ^ (n - j r - L) + (10 : ZMod p) ^ (j r)) = ∑ r, gv r :=
      Finset.sum_congr rfl fun r _ => hxv_eq r
    rw [hcast_sum]; exact htot

/-! ### Part 3: Pure-ℕ Chebyshev bound `2 * (p - 1) < 7 * (d + 1) * (n + 1)` -/

private lemma central_binom_chebyshev (m : ℕ) (hm : 1 ≤ m) :
    4 ^ m ≤ (2 * m + 1) * (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
  have h4 : 4 ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  have hsum : 2 ^ (2 * m) = ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j :=
    (Nat.sum_range_choose (2 * m)).symm
  have hmid : ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j ≤ (2 * m + 1) * (2 * m).choose m := by
    calc ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j
        ≤ ∑ _j ∈ Finset.range (2 * m + 1), (2 * m).choose ((2 * m) / 2) :=
          Finset.sum_le_sum fun j _ => Nat.choose_le_middle j (2 * m)
      _ = (2 * m + 1) * (2 * m).choose m := by simp
  have hpos : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hfac : (2 * m).choose m ≤ (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
    have hprod := Nat.prod_factorization_pow_eq_self hpos
    rw [← hprod, Finsupp.prod]
    have hle1 : ∏ q ∈ ((2 * m).choose m).factorization.support,
        q ^ (((2 * m).choose m).factorization q) ≤
        ∏ _q ∈ ((2 * m).choose m).factorization.support, (2 * m) :=
      Finset.prod_le_prod' fun q _ => Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const] at hle1
    have hsub : ((2 * m).choose m).factorization.support ⊆ (Finset.range (2 * m + 1)).filter Nat.Prime := by
      intro q hq
      rw [Nat.support_factorization] at hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ (2 * m).choose m := Nat.dvd_of_mem_primeFactors hq
      have hqle : q ≤ 2 * m := by
        by_contra hgt
        have hzero := Nat.factorization_choose_eq_zero_of_lt (n := 2 * m) (k := m) (p := q) (by omega)
        have hne : ((2 * m).choose m).factorization q ≠ 0 :=
          Nat.ne_of_gt ((Nat.Prime.dvd_iff_one_le_factorization hqp hpos).mp hqd)
        exact hne hzero
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩
    have hcard : ((2 * m).choose m).factorization.support.card ≤ Nat.count Nat.Prime (2 * m + 1) := by
      rw [Nat.count_eq_card_filter_range]; exact Finset.card_le_card hsub
    exact hle1.trans (Nat.pow_le_pow_right (by omega) hcard)
  calc 4 ^ m = 2 ^ (2 * m) := h4
    _ = ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j := hsum
    _ ≤ (2 * m + 1) * (2 * m).choose m := hmid
    _ ≤ (2 * m + 1) * (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := Nat.mul_le_mul_left _ hfac

private lemma prime_index_chebyshev {n p d : ℕ} (hn : 1 ≤ n)
    (hp_eq : p = OMA.S_oeis_a083144.nthPrime n) (hp_ge : 3 ≤ p) (hpd : p < 10 ^ (d + 1)) :
    2 * (p - 1) < 7 * (d + 1) * (n + 1) := by
  have hp_prime : p.Prime := hp_eq ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hodd : p % 2 = 1 := by rcases hp_prime.eq_two_or_odd with rfl | h <;> [omega; exact h]
  let m := p / 2
  have hm1 : 1 ≤ m := by omega
  have h2m1 : 2 * m + 1 = p := by omega
  have hcnt : Nat.count Nat.Prime (2 * m + 1) ≤ n := by
    rw [h2m1, hp_eq, OMA.S_oeis_a083144.nthPrime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hch' : 4 ^ m ≤ (2 * m + 1) * (2 * m) ^ n :=
    (central_binom_chebyshev m hm1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hcnt))
  have hsq : (4 ^ m) ^ 2 ≤ ((2 * m + 1) * (2 * m) ^ n) ^ 2 := Nat.pow_le_pow_left hch' 2
  have hbase : (2 * m + 1) ^ 2 < 2 ^ (7 * (d + 1)) := by
    have h1 : (2 * m + 1) ^ 2 ≤ (10 ^ (d + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (10 ^ (d + 1)) ^ 2 = 100 ^ (d + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h3 : 100 ^ (d + 1) < 128 ^ (d + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
    have h4 : 128 ^ (d + 1) = 2 ^ (7 * (d + 1)) := by rw [pow_mul]; norm_num
    omega
  have hbase2 : (2 * m) ^ 2 ≤ 2 ^ (7 * (d + 1)) :=
    (Nat.pow_le_pow_left (by omega : 2 * m ≤ 2 * m + 1) 2).trans hbase.le
  have hlhs : (4 ^ m) ^ 2 = 2 ^ (4 * m) := by
    rw [← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have hrhs : ((2 * m + 1) * (2 * m) ^ n) ^ 2 < 2 ^ (7 * (d + 1) * (n + 1)) := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    calc (2 * m + 1) ^ 2 * ((2 * m) ^ 2) ^ n
        < 2 ^ (7 * (d + 1)) * (2 ^ (7 * (d + 1))) ^ n :=
          Nat.mul_lt_mul_of_lt_of_le' hbase (Nat.pow_le_pow_left hbase2 n) (by positivity)
      _ = 2 ^ (7 * (d + 1) * (n + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hpow_lt : 2 ^ (4 * m) < 2 ^ (7 * (d + 1) * (n + 1)) := by
    rw [← hlhs]; exact lt_of_le_of_lt hsq hrhs
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  omega

private lemma pow10_ge_quad : ∀ B : ℕ, 4 ≤ B → 56 * B ^ 2 + 1 ≤ 10 ^ (B - 1) := by
  intro B hB
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 10 ^ (k + 1 - 1) = 10 * 10 ^ (k - 1) := by
      rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ']
    rw [h1]; nlinarith

private theorem hasPalMul_large {n : ℕ} (hn : 1 ≤ n) (hp_big : 25000 ≤ OMA.S_oeis_a083144.nthPrime n) :
    HasPalMul n (OMA.S_oeis_a083144.nthPrime n) := by
  let p := OMA.S_oeis_a083144.nthPrime n
  have hp_prime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  let d := Nat.log 10 p
  have hd_lo : 10 ^ d ≤ p := Nat.pow_log_le_self 10 (by omega)
  have hd_hi : p < 10 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hd4 : 4 ≤ d := by
    by_contra hlt
    have : 10 ^ (d + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hch : 2 * p < 7 * (d + 1) * (n + 1) + 2 := by
    have := prime_index_chebyshev hn rfl (by omega) hd_hi; omega
  let B := d / 2 + 1
  have hB3 : 3 ≤ B := by dsimp [B]; omega
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    have hp1 : p = 2 := by simp [p, OMA.S_oeis_a083144.nthPrime, hn1]
    omega
  let M := min (10 ^ B) (p / 10 ^ (B - 1))
  let k := (n / 2 - 1) / (2 * B)
  have hk_bound : n + 1 ≤ 4 * B * k + 4 * B + 3 := by
    have hdiv : n / 2 - 1 < k * (2 * B) + 2 * B := Nat.lt_div_mul_add (a := n / 2 - 1) (b := 2 * B) (by omega)
    have hmul : 4 * B * k = 2 * (k * (2 * B)) := by ring
    omega
  have hM_ge : 1 ≤ M := by
    have h1 : 1 ≤ 10 ^ B := Nat.one_le_pow B 10 (by decide)
    have h2 : 10 ^ (B - 1) ≤ p := (Nat.pow_le_pow_right (by decide) (by dsimp [B]; omega)).trans hd_lo
    exact le_min h1 ((Nat.le_div_iff_mul_le (by positivity)).mpr (by omega))
  apply hasPalMul_of_blocks hp_prime (by omega) (by omega) hn2 hM_ge
  change p ≤ 9 + k * (M - 1)
  by_cases hd_eq : d = 4
  · have hB_eq : B = 3 := by dsimp [B]; omega
    have hch4 : 2 * p < 35 * (n + 1) + 2 := by rw [hd_eq] at hch; omega
    have hk4 : n + 1 ≤ 12 * k + 15 := by rw [hB_eq] at hk_bound; omega
    have h420 : 2 * p < 420 * k + 527 := by omega
    have hM250 : 250 ≤ M := by
      dsimp [M]; rw [hB_eq]
      exact le_min (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))
    have hmul : 420 * k * 249 ≤ 420 * (k * (M - 1)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  · have hd_le : d + 1 ≤ 2 * B := by dsimp [B]; omega
    have hchB : 2 * p < 14 * B * (n + 1) + 2 := by
      have : 7 * (d + 1) * (n + 1) ≤ 14 * B * (n + 1) := by
        have := Nat.mul_le_mul_left 7 hd_le
        have := Nat.mul_le_mul_right (n + 1) this
        linarith
      omega
    have h56 : 2 * p < 56 * B ^ 2 * k + 56 * B ^ 2 + 42 * B + 2 := by
      have := Nat.mul_le_mul_left (14 * B) hk_bound
      linarith
    by_cases hd5_eq : d = 5
    · have hB_eq : B = 3 := by dsimp [B]; omega
      have hp100k : 10 ^ 5 ≤ p := hd5_eq ▸ hd_lo
      have hM1000 : 1000 ≤ M := by
        dsimp [M]; rw [hB_eq]
        exact le_min (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))
      have h504 : 2 * p < 504 * k + 632 := by rw [hB_eq] at h56; omega
      have hmul : 504 * k * 999 ≤ 504 * (k * (M - 1)) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      omega
    · have hB4 : 4 ≤ B := by dsimp [B]; omega
      have hp_loB : 10 ^ (2 * B - 2) ≤ p :=
        (Nat.pow_le_pow_right (by decide) (by dsimp [B]; omega)).trans hd_lo
      have hM_lo : 10 ^ (B - 1) ≤ M := by
        dsimp [M]
        apply le_min (Nat.pow_le_pow_right (by decide) (by omega))
        refine (Nat.le_div_iff_mul_le (show 0 < 10 ^ (B - 1) by positivity)).mpr ?_
        calc 10 ^ (B - 1) * 10 ^ (B - 1) = 10 ^ (2 * B - 2) := by rw [← pow_add]; congr 1; omega
          _ ≤ p := hp_loB
      have hquad := pow10_ge_quad B hB4
      have h1000 : 1000 ≤ 10 ^ (B - 1) :=
        show 10 ^ 3 ≤ 10 ^ (B - 1) from Nat.pow_le_pow_right (by decide) (by omega)
      have hp_bigB : 56 * B ^ 2 + 42 * B + 2 ≤ p := by
        have h1 : 10 ^ (B - 1) * 10 ^ (B - 1) = 10 ^ (2 * B - 2) := by rw [← pow_add]; congr 1; omega
        nlinarith
      have hpk : p ≤ 56 * B ^ 2 * k := by omega
      have h56pos : 0 < 56 * B ^ 2 := by positivity
      have hstep : 56 * B ^ 2 * p ≤ 56 * B ^ 2 * (9 + k * (M - 1)) := by
        have h1 : (56 * B ^ 2 * k) * (56 * B ^ 2) ≤ (56 * B ^ 2 * k) * (M - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : p * (56 * B ^ 2) ≤ (56 * B ^ 2 * k) * (56 * B ^ 2) :=
          Nat.mul_le_mul_right _ hpk
        have h3 : 56 * B ^ 2 * (k * (M - 1)) = (56 * B ^ 2 * k) * (M - 1) := by ring
        nlinarith
      exact Nat.le_of_mul_le_mul_left hstep h56pos

/-! ### Part 4: Disjoint dyadic prime counts up to `10240` -/

private def smallPrimes101 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def isPGo (q : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if q < p * p then true else if q % p == 0 then false else isPGo q ps

private def isPFast (q : ℕ) : Bool :=
  if q < 2 then false
  else if q % 2 == 0 then q == 2
  else if q % 3 == 0 then q == 3
  else if q % 5 == 0 then q == 5
  else isPGo q smallPrimes101

private lemma isPGo_true_iff (q : ℕ) : ∀ (L : List ℕ), L.Pairwise (· < ·) →
    (isPGo q L = true ↔ ∀ p ∈ L, p * p ≤ q → q % p ≠ 0) := by
  intro L; induction L with
  | nil => intro _; simp [isPGo]
  | cons a t ih =>
    intro hpw
    rcases List.pairwise_cons.mp hpw with ⟨hlt, hpw_t⟩
    unfold isPGo
    by_cases h1 : q < a * a
    · simp only [h1, ↓reduceIte, true_iff]
      intro p hp hpsq
      rcases List.mem_cons.mp hp with rfl | hpt
      · omega
      · have := hlt p hpt; nlinarith
    · by_cases h2 : q % a = 0
      · simp only [h1, ↓reduceIte, h2, beq_self_eq_true, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨a, List.mem_cons_self, by omega, by simpa using h2⟩
      · have hb : (q % a == 0) = false := beq_false_of_ne h2
        simp only [h1, ↓reduceIte, hb, Bool.false_eq_true]
        rw [ih hpw_t]
        constructor
        · intro ht p hp hpsq
          rcases List.mem_cons.mp hp with rfl | hpt
          · exact h2
          · exact ht p hpt hpsq
        · intro hall p hpt hpsq
          exact hall p (List.mem_cons_of_mem a hpt) hpsq

private lemma isPFast_iff {q : ℕ} (hq : q < 10609) : isPFast q = true ↔ q.Prime := by
  have hpw : smallPrimes101.Pairwise (· < ·) := by decide
  have hall_p : ∀ p ∈ smallPrimes101, p.Prime := by
    intro p hp; revert p; decide
  have hcover : ∀ p < 103, p.Prime → p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ smallPrimes101 := by decide
  unfold isPFast
  by_cases hlt2 : q < 2
  · simp only [hlt2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [hlt2, ↓reduceIte]
    by_cases hm2 : q % 2 = 0
    · simp only [hm2, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      constructor
      · rintro rfl; decide
      · intro hp; rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm2) with h | h <;> [omega; exact h.symm]
    · simp only [beq_false_of_ne hm2, Bool.false_eq_true, ↓reduceIte]
      by_cases hm3 : q % 3 = 0
      · simp only [hm3, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
        constructor
        · rintro rfl; decide
        · intro hp; rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm3) with h | h <;> [omega; exact h.symm]
      · simp only [beq_false_of_ne hm3, Bool.false_eq_true, ↓reduceIte]
        by_cases hm5 : q % 5 = 0
        · simp only [hm5, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
          constructor
          · rintro rfl; decide
          · intro hp; rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm5) with h | h <;> [omega; exact h.symm]
        · simp only [beq_false_of_ne hm5, Bool.false_eq_true, ↓reduceIte, isPGo_true_iff q smallPrimes101 hpw]
          constructor
          · intro hall
            by_contra hnot
            let d := q.minFac
            have hdp : d.Prime := Nat.minFac_prime (by omega)
            have hdd : d ∣ q := Nat.minFac_dvd q
            have hdsq : d * d ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
            have hdlt : d < 103 := by nlinarith
            rcases hcover d hdlt hdp with hd2 | hd3 | hd5 | hmem
            · rw [hd2] at hdd; exact hm2 (Nat.mod_eq_zero_of_dvd hdd)
            · rw [hd3] at hdd; exact hm3 (Nat.mod_eq_zero_of_dvd hdd)
            · rw [hd5] at hdd; exact hm5 (Nat.mod_eq_zero_of_dvd hdd)
            · exact hall d hmem hdsq (Nat.mod_eq_zero_of_dvd hdd)
          · intro hp p hpm hpsq hmod
            have hd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
            have hpp : p.Prime := hall_p p hpm
            rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
            · exact hpp.ne_one rfl
            · nlinarith [hpp.two_le]

private def cntPow2 : ℕ → ℕ → ℕ
  | 0, lo => if isPFast lo then 1 else 0
  | d + 1, lo => cntPow2 d lo + cntPow2 d (lo + 2 ^ d)

private lemma cntPow2_eq : ∀ (d lo : ℕ), lo + 2 ^ d ≤ 10609 →
    cntPow2 d lo = ((Finset.Ico lo (lo + 2 ^ d)).filter Nat.Prime).card := by
  intro d; induction d with
  | zero =>
    intro lo hle
    simp only [cntPow2, pow_zero, Nat.Ico_succ_singleton]
    by_cases hp : lo.Prime
    · have ht : isPFast lo = true := (isPFast_iff (by omega)).mpr hp
      simp [ht, hp, Finset.filter_singleton]
    · have hf : isPFast lo = false := Bool.eq_false_iff.mpr fun ht => hp ((isPFast_iff (by omega)).mp ht)
      simp [hf, hp, Finset.filter_singleton]
  | succ d ih =>
    intro lo hle
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hle1 : lo + 2 ^ d ≤ 10609 := le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (hpow ▸ hle)
    have hle2 : lo + 2 ^ d + 2 ^ d ≤ 10609 := by rw [add_assoc, ← hpow]; exact hle
    simp only [cntPow2]
    rw [ih lo hle1, ih (lo + 2 ^ d) hle2]
    have hunion : Finset.Ico lo (lo + 2 ^ (d + 1)) =
        Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint ((Finset.Ico lo (lo + 2 ^ d)).filter Nat.Prime)
        ((Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private lemma count_add_Ico (a b : ℕ) :
    Nat.count Nat.Prime (a + b) = Nat.count Nat.Prime a + ((Finset.Ico a (a + b)).filter Nat.Prime).card := by
  simp only [Nat.count_eq_card_filter_range]
  have hunion : Finset.range (a + b) = Finset.range a ∪ Finset.Ico a (a + b) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint ((Finset.range a).filter Nat.Prime) ((Finset.Ico a (a + b)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private lemma cnt_0_512 : cntPow2 9 0 = 97 := by decide
private lemma cnt_512_1024 : cntPow2 9 512 = 75 := by decide
private lemma cnt_1024_2048 : cntPow2 10 1024 = 137 := by decide
private lemma cnt_2048_3072 : cntPow2 10 2048 = 130 := by decide
private lemma cnt_3072_4096 : cntPow2 10 3072 = 125 := by decide
private lemma cnt_4096_6144 : cntPow2 11 4096 = 237 := by decide
private lemma cnt_6144_8192 : cntPow2 11 6144 = 227 := by decide
private lemma cnt_8192_10240 : cntPow2 11 8192 = 226 := by decide

private lemma pi_512 : Nat.count Nat.Prime 512 = 97 := by
  have h0 := cntPow2_eq 9 0 (by decide)
  rw [cnt_0_512, zero_add] at h0
  rw [Nat.count_eq_card_filter_range, show Finset.range 512 = Finset.Ico 0 (2 ^ 9) by ext x; simp]
  exact h0.symm
private lemma pi_1024 : Nat.count Nat.Prime 1024 = 172 := by
  have h := count_add_Ico 512 (2 ^ 9)
  rw [← cntPow2_eq 9 512 (by decide), cnt_512_1024, pi_512] at h; exact h
private lemma pi_2048 : Nat.count Nat.Prime 2048 = 309 := by
  have h := count_add_Ico 1024 (2 ^ 10)
  rw [← cntPow2_eq 10 1024 (by decide), cnt_1024_2048, pi_1024] at h; exact h
private lemma pi_3072 : Nat.count Nat.Prime 3072 = 439 := by
  have h := count_add_Ico 2048 (2 ^ 10)
  rw [← cntPow2_eq 10 2048 (by decide), cnt_2048_3072, pi_2048] at h; exact h
private lemma pi_4096 : Nat.count Nat.Prime 4096 = 564 := by
  have h := count_add_Ico 3072 (2 ^ 10)
  rw [← cntPow2_eq 10 3072 (by decide), cnt_3072_4096, pi_3072] at h; exact h
private lemma pi_6144 : Nat.count Nat.Prime 6144 = 801 := by
  have h := count_add_Ico 4096 (2 ^ 11)
  rw [← cntPow2_eq 11 4096 (by decide), cnt_4096_6144, pi_4096] at h; exact h
private lemma pi_8192 : Nat.count Nat.Prime 8192 = 1028 := by
  have h := count_add_Ico 6144 (2 ^ 11)
  rw [← cntPow2_eq 11 6144 (by decide), cnt_6144_8192, pi_6144] at h; exact h
private lemma pi_10240 : Nat.count Nat.Prime 10240 = 1254 := by
  have h := count_add_Ico 8192 (2 ^ 11)
  rw [← cntPow2_eq 11 8192 (by decide), cnt_8192_10240, pi_8192] at h; exact h

private lemma index_ge_of_prime_ge {n K C : ℕ} (hn : 1 ≤ n)
    (hge : K ≤ OMA.S_oeis_a083144.nthPrime n) (hcnt : Nat.count Nat.Prime K = C) :
    C + 1 ≤ n := by
  have hmono := Nat.count_monotone Nat.Prime hge
  rw [hcnt, OMA.S_oeis_a083144.nthPrime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hmono
  omega

private theorem hasPalMul_mid {n : ℕ} (hn : 96 ≤ n)
    (hp_lo : 500 ≤ OMA.S_oeis_a083144.nthPrime n)
    (hp_hi : OMA.S_oeis_a083144.nthPrime n < 25000) :
    HasPalMul n (OMA.S_oeis_a083144.nthPrime n) := by
  let p := OMA.S_oeis_a083144.nthPrime n
  have hp_prime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  by_cases h1 : p < 1024
  · apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
    have hk : 11 ≤ (n / 2 - 1) / (2 * 2) := by omega
    by_cases h1k : p < 1000
    · rw [min_eq_right (by omega : p / 10 ^ 1 ≤ 10 ^ 2)]
      have hmul := Nat.mul_le_mul_right (p / 10 ^ 1 - 1) hk; omega
    · rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]
      have hmul := Nat.mul_le_mul_right (10 ^ 2 - 1) hk; omega
  · by_cases h2 : p < 2048
    · have := index_ge_of_prime_ge (by omega) (by omega : 1024 ≤ p) pi_1024
      apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
      rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
    · by_cases h3 : p < 3072
      · have := index_ge_of_prime_ge (by omega) (by omega : 2048 ≤ p) pi_2048
        apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
        rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
      · by_cases h4 : p < 4096
        · have := index_ge_of_prime_ge (by omega) (by omega : 3072 ≤ p) pi_3072
          apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
          rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
        · by_cases h5 : p < 6144
          · have := index_ge_of_prime_ge (by omega) (by omega : 4096 ≤ p) pi_4096
            apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
            rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
          · by_cases h6 : p < 8192
            · have := index_ge_of_prime_ge (by omega) (by omega : 6144 ≤ p) pi_6144
              apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
              rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
            · by_cases h7 : p < 10240
              · have := index_ge_of_prime_ge (by omega) (by omega : 8192 ≤ p) pi_8192
                apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
                rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
              · have := index_ge_of_prime_ge (by omega) (by omega : 10240 ≤ p) pi_10240
                apply hasPalMul_of_blocks (B := 3) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
                have hk : 104 ≤ (n / 2 - 1) / (2 * 3) := by omega
                rw [min_eq_right (by omega : p / 10 ^ 2 ≤ 10 ^ 3)]
                have hmul := Nat.mul_le_mul_right (p / 10 ^ 2 - 1) hk; omega

/-! ### Part 5: Explicit small cases `1 ≤ n ≤ 95` (`p < 500`) -/

private def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (b * powMod b e m) % m

private lemma powMod_eq (b e m : ℕ) (_hm : 0 < m) : powMod b e m = b ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ k ih =>
    simp only [powMod, ih, pow_succ']
    exact (Nat.mul_mod_mod b (b ^ k) m).trans rfl

private def primes95 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]

private def witnesses88 : List ℕ :=
  [1015, 1048, 1031, 1002, 1101, 1066, 1026, 1036, 1017, 1206, 1078, 1016, 1062, 1000, 1159, 1070,
   1100, 1132, 1001, 1005, 1007, 1074, 1300, 1142, 1260, 9500, 1040, 1019, 1082, 1243, 1007, 1033,
   1134, 1180, 1043, 1220, 1080, 1260, 1067, 1026, 1095, 1259, 1130, 1070, 1466, 1168, 1790, 1188,
   1222, 1799, 1112, 1120, 6049, 1263, 3207, 1209, 1341, 3007, 1417, 1259, 1181, 1246, 1387, 1290,
   1398, 1026, 1053, 1036, 1060, 1006, 1750, 1073, 1971, 1017, 1999, 1254, 1406, 1294, 1368, 1290,
   1650, 1238, 1359, 1189, 1184, 1026, 1020, 1493]

set_option maxRecDepth 2000 in
private lemma primes95_eq_filter : primes95 = (List.range 500).filter isPFast := by decide

private lemma primes95_len : primes95.length = 95 := by decide

private lemma nthPrime_eq_primes95 {n : ℕ} (hn1 : 1 ≤ n) (hn95 : n ≤ 95) :
    OMA.S_oeis_a083144.nthPrime n = primes95[n - 1]'(by rw [primes95_len]; omega) := by
  have hlen : primes95.length = 95 := primes95_len
  have hsort : primes95.Pairwise (· < ·) := by decide
  let q := primes95[n - 1]'(by omega)
  have hq_mem : q ∈ (List.range 500).filter isPFast := by rw [← primes95_eq_filter]; exact List.getElem_mem _
  have hq_lt : q < 500 := List.mem_range.mp (List.mem_filter.mp hq_mem).1
  have hq_prime : q.Prime := (isPFast_iff (by omega)).mp (List.mem_filter.mp hq_mem).2
  have hcnt : Nat.count Nat.Prime q = n - 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hEq : (Finset.range q).filter Nat.Prime = (primes95.take (n - 1)).toFinset := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hxq, hxp⟩
        have hx_mem : x ∈ primes95 := by
          rw [primes95_eq_filter]
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), (isPFast_iff (by omega)).mpr hxp⟩
        rcases List.mem_iff_getElem.mp hx_mem with ⟨i, hi, rfl⟩
        have hilt : i < n - 1 := by
          by_contra hge
          rcases lt_or_eq_of_le (show n - 1 ≤ i by omega) with hlt | rfl
          · have := (List.pairwise_iff_getElem.mp hsort) (n - 1) i (by omega) hi hlt; omega
          · omega
        exact List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
      · intro hx
        rcases List.mem_take_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have hilt : i < n - 1 := by omega
        have hlt_q : primes95[i]'(by omega) < q :=
          (List.pairwise_iff_getElem.mp hsort) i (n - 1) (by omega) (by omega) hilt
        have hm : primes95[i]'(by omega) ∈ (List.range 500).filter isPFast := by
          rw [← primes95_eq_filter]; exact List.getElem_mem _
        exact ⟨hlt_q, (isPFast_iff (by omega)).mp (List.mem_filter.mp hm).2⟩
    have hnodup : (primes95.take (n - 1)).Nodup := (hsort.imp ne_of_lt).take
    rw [hEq, List.toFinset_card_of_nodup hnodup, List.length_take]; omega
  rw [OMA.S_oeis_a083144.nthPrime]
  conv_lhs => rw [← hcnt]
  exact Nat.nth_count hq_prime

private lemma hasPalMul_four_pair {n p c0 c1 c2 c3 : ℕ}
    (hn : 8 ≤ n) (hc0 : 1 ≤ c0) (hc0' : c0 < 10) (hc1 : c1 < 10) (hc2 : c2 < 10) (hc3 : c3 < 10)
    (hp : 0 < p)
    (hmod : (c0 * (powMod 10 (n - 1) p + 1) + c1 * (powMod 10 (n - 2) p + 10) +
      c2 * (powMod 10 (n - 3) p + 100) + c3 * (powMod 10 (n - 4) p + 1000)) % p = 0) :
    HasPalMul n p := by
  let f : Fin n → ℕ := fun i =>
    if i.val = 0 ∨ i.val = n - 1 then c0
    else if i.val = 1 ∨ i.val = n - 2 then c1
    else if i.val = 2 ∨ i.val = n - 3 then c2
    else if i.val = 3 ∨ i.val = n - 4 then c3
    else 0
  apply hasPalMul_of_symm (by omega) f
  · intro i; dsimp [f]; split_ifs <;> omega
  · simp [f]; omega
  · intro i; have hi := i.isLt; dsimp [f]
    have h0 : (n - 1 - i.val = 0 ∨ n - 1 - i.val = n - 1) ↔ (i.val = 0 ∨ i.val = n - 1) := by omega
    have h1 : (n - 1 - i.val = 1 ∨ n - 1 - i.val = n - 2) ↔ (i.val = 1 ∨ i.val = n - 2) := by omega
    have h2 : (n - 1 - i.val = 2 ∨ n - 1 - i.val = n - 3) ↔ (i.val = 2 ∨ i.val = n - 3) := by omega
    have h3 : (n - 1 - i.val = 3 ∨ n - 1 - i.val = n - 4) ↔ (i.val = 3 ∨ i.val = n - 4) := by omega
    simp only [h0, h1, h2, h3]
  · have hsum : ∑ i : Fin n, f i * 10 ^ i.val =
        c0 * (10 ^ (n - 1) + 1) + c1 * (10 ^ (n - 2) + 10) +
        c2 * (10 ^ (n - 3) + 100) + c3 * (10 ^ (n - 4) + 1000) := by
      let idx : Finset (Fin n) :=
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
         ⟨n - 4, by omega⟩, ⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
      rw [← Finset.sum_subset (Finset.subset_univ idx)]
      · simp only [idx]
        rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
            Finset.sum_insert (by simp [Fin.ext_iff]; omega),
            Finset.sum_insert (by simp [Fin.ext_iff]; omega),
            Finset.sum_insert (by simp [Fin.ext_iff]; omega),
            Finset.sum_insert (by simp [Fin.ext_iff]; omega),
            Finset.sum_insert (by simp [Fin.ext_iff]; omega),
            Finset.sum_insert (by simp [Fin.ext_iff]; omega),
            Finset.sum_singleton]
        dsimp [f]
        simp only [or_true, ↓reduceIte,
          show ¬ ((1 : ℕ) = 0 ∨ 1 = n - 1) by omega,
          show ¬ ((2 : ℕ) = 0 ∨ 2 = n - 1) by omega,
          show ¬ ((2 : ℕ) = 1 ∨ 2 = n - 2) by omega,
          show ¬ ((3 : ℕ) = 0 ∨ 3 = n - 1) by omega,
          show ¬ ((3 : ℕ) = 1 ∨ 3 = n - 2) by omega,
          show ¬ ((3 : ℕ) = 2 ∨ 3 = n - 3) by omega,
          show ¬ (n - 4 = 0 ∨ n - 4 = n - 1) by omega,
          show ¬ (n - 4 = 1 ∨ n - 4 = n - 2) by omega,
          show ¬ (n - 4 = 2 ∨ n - 4 = n - 3) by omega,
          show ¬ (n - 3 = 0 ∨ n - 3 = n - 1) by omega,
          show ¬ (n - 3 = 1 ∨ n - 3 = n - 2) by omega,
          show ¬ (n - 2 = 0 ∨ n - 2 = n - 1) by omega]
        ring
      · intro i _ hni
        simp only [idx, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hni
        rcases hni with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
        simp [f, h0, h1, h2, h3, h4, h5, h6, h7]
    rw [hsum, ZMod.natCast_eq_zero_iff]
    rw [powMod_eq 10 (n - 1) p hp, powMod_eq 10 (n - 2) p hp,
        powMod_eq 10 (n - 3) p hp, powMod_eq 10 (n - 4) p hp] at hmod
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.add_mod, Nat.mul_mod] using hmod

private def checkWitnesses88 : Bool :=
  (List.range 88).all fun idx =>
    let n := idx + 8
    let p := primes95.getD (idx + 7) 1
    let w := witnesses88.getD idx 0
    let c0 := w / 1000
    let c1 := (w / 100) % 10
    let c2 := (w / 10) % 10
    let c3 := w % 10
    decide (1 ≤ c0 ∧ c0 < 10) &&
    decide ((c0 * (powMod 10 (n - 1) p + 1) + c1 * (powMod 10 (n - 2) p + 10) +
      c2 * (powMod 10 (n - 3) p + 100) + c3 * (powMod 10 (n - 4) p + 1000)) % p = 0)

set_option maxRecDepth 2000 in
private lemma checkWitnesses88_ok : checkWitnesses88 = true := by decide

private theorem hasPalMul_small {n : ℕ} (hn1 : 1 ≤ n) (hn95 : n ≤ 95) :
    HasPalMul n (OMA.S_oeis_a083144.nthPrime n) := by
  have hp_eq := nthPrime_eq_primes95 hn1 hn95
  by_cases hn8 : n < 8
  · interval_cases n
    · rw [hp_eq]; exact ⟨2, by decide, by decide, by norm_num [primes95]⟩
    · rw [hp_eq]; exact ⟨33, by decide, by decide, by norm_num [primes95]⟩
    · rw [hp_eq]; exact ⟨505, by decide, by decide, by norm_num [primes95]⟩
    · rw [hp_eq]; exact ⟨1001, by decide, by decide, by norm_num [primes95]⟩
    · rw [hp_eq]; exact ⟨10901, by decide, by decide, by norm_num [primes95]⟩
    · rw [hp_eq]; exact ⟨101101, by decide, by decide, by norm_num [primes95]⟩
    · rw [hp_eq]; exact ⟨1009001, by decide, by decide, by norm_num [primes95]⟩
  · have hcheck := checkWitnesses88_ok
    unfold checkWitnesses88 at hcheck
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    let idx := n - 8
    have hidx : idx < 88 := by omega
    obtain ⟨⟨hc0_lo, hc0_hi⟩, hmod⟩ := hcheck idx hidx
    have hn_eq : idx + 8 = n := by omega
    have hget : primes95.getD (idx + 7) 1 = OMA.S_oeis_a083144.nthPrime n := by
      rw [hp_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [primes95_len]; omega)]
      simp only [Option.getD_some]; congr 1; omega
    rw [hn_eq, hget] at hmod
    have hp_pos : 0 < OMA.S_oeis_a083144.nthPrime n :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)).pos
    exact hasPalMul_four_pair (by omega) hc0_lo hc0_hi (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hp_pos hmod

private theorem hasPalMul_all (n : ℕ) (hn : 0 < n) :
    HasPalMul n (OMA.S_oeis_a083144.nthPrime n) := by
  by_cases hsmall : n ≤ 95
  · exact hasPalMul_small hn hsmall
  · have hp500 : 500 ≤ OMA.S_oeis_a083144.nthPrime n := by
      by_contra hlt
      have hp_prime : (OMA.S_oeis_a083144.nthPrime n).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
      have hcnt : Nat.count Nat.Prime (OMA.S_oeis_a083144.nthPrime n + 1) ≤ Nat.count Nat.Prime 500 :=
        Nat.count_monotone Nat.Prime (by omega)
      rw [Nat.count_succ, if_pos hp_prime, OMA.S_oeis_a083144.nthPrime,
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hcnt
      have h500 : Nat.count Nat.Prime 500 = 95 := by
        rw [Nat.count_eq_card_filter_range]
        have hEq : (Finset.range 500).filter Nat.Prime = primes95.toFinset := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, primes95_eq_filter,
            List.mem_filter, List.mem_range]
          constructor
          · rintro ⟨hx, hp⟩; exact ⟨hx, (isPFast_iff (by omega)).mpr hp⟩
          · rintro ⟨hx, hf⟩; exact ⟨hx, (isPFast_iff (by omega)).mp hf⟩
        rw [hEq, List.toFinset_card_of_nodup (by decide : primes95.Nodup), primes95_len]
      omega
    by_cases hmid : OMA.S_oeis_a083144.nthPrime n < 25000
    · exact hasPalMul_mid (by omega) hp500 hmid
    · exact hasPalMul_large hn (by omega)

end OMA.P_oeis_a083144

theorem OMA.solution : type_of% @OMA.S_oeis_a083144.main := by
  intro n hn
  obtain ⟨m, hlen, hpal, k, hm⟩ := OMA.P_oeis_a083144.hasPalMul_all n hn
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.digits_zero, List.length_nil] at hlen; omega
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hm; omega
    · exact hpos
  let S : Set ℕ := {k' : ℕ | 0 < k' ∧ (Nat.digits 10 (k' * OMA.S_oeis_a083144.nthPrime n)).length = n ∧
    (Nat.digits 10 (k' * OMA.S_oeis_a083144.nthPrime n)).Palindrome}
  have hmem : k ∈ S := ⟨hk_pos, by rwa [mul_comm, ← hm], by rwa [mul_comm, ← hm]⟩
  exact (Nat.sInf_mem ⟨k, hmem⟩).1
