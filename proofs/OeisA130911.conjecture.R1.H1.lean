import OMAReductions.R_OeisA130911_conjecture_R1

/-!
# OeisA130911.conjecture.R1.H1: `a n ≥ 0` for `3 < n ≤ 10 ^ 6`

Checked by the kernel on big-`Nat` bitsets, with no per-prime work:
* a sieve of the numbers below `N = 15485888` as one `Nat` (`cm`, with `sieve_spec`);
* the Thue-Morse mask `tm` (bit `i` set iff `i` has an odd number of binary ones);
* a popcount that costs about 100 big-number operations at any size (`fp`, with `fp_spec`):
  a number whose base-`2 ^ 32` digits are 0 or 1 is congruent to its digit sum mod `2 ^ 32 - 1`;
* 75 interval boundaries `X_0 = 64 < X_1 < ... = N` with
  (evil primes below `X_(i+1)`) ≤ (odious primes below `X_i`), which gives
  evil ≤ odious at every point in between by monotonicity (`chain_sound`).
The boundaries were found outside Lean; the kernel only recounts at the boundaries.
-/


/- Kernel tool: a prime sieve on one big `Nat` bitset, with a soundness lemma.
`cm N L` is the "composite mask": the OR, over `p ∈ L`, of the multiples of `p` from `2 * p` on.
Each mask is built by doubling (`dbl`), so the kernel does about `3 * N` bit-work per `p`.
`sieveOK N B L` is a cheap Bool side check; `sieve_spec` then says bit `i` of `cm N L` is clear
exactly when `i` is prime, for `2 ≤ i < N`. -/

namespace KT

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

/-- Bits at the multiples of `p` from `2 * p` on (up to past `N` when `N ≤ p * 2 ^ pj N p`). -/
def pm (N p : ℕ) : ℕ := dbl p (pj N p) <<< (2 * p)

theorem pm_testBit (N p : ℕ) (hp : 0 < p) (i : ℕ) :
    (pm N p).testBit i = decide (2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p) := by
  rw [pm, Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hd : p ∣ 2 * p := ⟨2, by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    have : p ∣ (i - u) + u := dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.dvd_sub h2 hd, by omega⟩

/-- The composite mask. -/
def cm (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L

theorem cm_testBit (N : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (i : ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L, 2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p := by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm, Nat.testBit_or, Bool.or_eq_true, pm_testBit N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal: matching `m + 1` against
`k + 1` binds `k` to a numeral, so a big mask is not recomputed at every use inside `f`. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

/-- Side conditions, checked by the kernel: `L` reaches `√N`, every entry is at least 2 and its
mask reaches `N`, and every `d ≤ B` outside `L` is already marked composite. -/
def sieveOK (N B : ℕ) (L : List ℕ) : Bool :=
  decide (N ≤ (B + 1) ^ 2) &&
  L.all (fun p => decide (2 ≤ p) && decide (N ≤ p * 2 ^ pj N p)) &&
  withVal (cm N L) fun m => allBelow (fun d => decide (d < 2) || m.testBit d || L.contains d) (B + 1)

theorem sieve_spec (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (i : ℕ) (h2 : 2 ≤ i)
    (hi : i < N) : (cm N L).testBit i = false ↔ i.Prime := by
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allBelow_spec,
    Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hB, hL⟩, hA⟩ := h
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  have sound : ∀ k, (cm N L).testBit k = true → ¬ k.Prime := by
    intro k hk hpr
    obtain ⟨p, hp, h1, h3, -⟩ := (cm_testBit N L hpos k).1 hk
    have := (hL p hp).1
    rcases (Nat.dvd_prime hpr).1 h3 with h | h <;> omega
  constructor
  · intro hf
    by_contra hnp
    have hq := Nat.minFac_prime (show i ≠ 1 by omega)
    have hqd := Nat.minFac_dvd i
    have hsq := Nat.minFac_sq_le_self (show 0 < i by omega) hnp
    generalize i.minFac = q at hq hqd hsq
    have hqB : q < B + 1 := by
      by_contra hc
      have : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hqL : q ∈ L := by
      rcases hA q hqB with (h | h) | h
      · have := hq.two_le; omega
      · exact absurd hq (sound q h)
      · exact h
    have hne : q ≠ i := fun e => hnp (e ▸ hq)
    obtain ⟨m, hm⟩ := hqd
    have hm2 : 2 * q ≤ i := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · rw [hm]; nlinarith [hq.two_le]
    have hN := (hL q hqL).2
    have : (cm N L).testBit i = true :=
      (cm_testBit N L hpos i).2 ⟨q, hqL, hm2, ⟨m, hm⟩, by omega⟩
    rw [hf] at this
    cases this
  · intro hpr
    by_contra hc
    exact sound i (by simpa using hc) hpr


/-- Count of `f` on `[lo, lo + 2 ^ d)` by binary splitting (recursion depth `d`, no thunk chain). -/
def cntR (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => cond (f lo) 1 0
  | d + 1, lo => cntR f d lo + cntR f d (lo + 2 ^ d)

theorem cntR_spec (f : ℕ → Bool) (d lo : ℕ) :
    Nat.count (fun i => f i = true) (lo + 2 ^ d) =
      Nat.count (fun i => f i = true) lo + cntR f d lo := by
  induction d generalizing lo with
  | zero =>
    rw [pow_zero, Nat.count_succ, cntR]
    cases f lo <;> simp
  | succ d ih =>
    have : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    rw [this, ih, ih, cntR]
    ring

theorem count_congr (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] (n : ℕ)
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun i hi => h i (by omega))]
    simp only [h n (by omega)]

/-- Prime counting from the sieve: the number of primes below `2 ^ d`. -/
theorem primeCounting'_two_pow (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (d : ℕ)
    (hd : 2 ^ d ≤ N) :
    Nat.primeCounting' (2 ^ d) =
      withVal (cm N L) fun m => cntR (fun i => decide (2 ≤ i) && !m.testBit i) d 0 := by
  rw [withVal_eq]
  have := cntR_spec (fun i => decide (2 ≤ i) && !(cm N L).testBit i) d 0
  rw [Nat.count_zero, zero_add, zero_add] at this
  rw [← this, Nat.primeCounting']
  apply count_congr
  intro i hi
  by_cases h2 : 2 ≤ i
  · rw [← sieve_spec N B L h i h2 (by omega)]
    simp [h2]
  · have : ¬ i.Prime := fun hp => h2 hp.two_le
    simp [h2, this]

/- ## Fast verified popcount: about `3 * w` big-`Nat` operations for any size.
For each residue `r < w`, `(x >>> r) &&& R` keeps one bit per `w`-bit field (`R` has a 1 at the
bottom of each field), and a number whose base-`2 ^ w` digits are 0/1 is congruent to its digit
sum modulo `2 ^ w - 1`. So one `%` counts the set bits at positions `≡ r mod w`. -/

/-- Spec popcount of the low `k` bits. -/
def pcS : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => x % 2 + pcS k (x >>> 1)

theorem pcS_add (a b x : ℕ) : pcS (a + b) x = pcS a x + pcS b (x >>> a) := by
  induction a generalizing x with
  | zero => simp [pcS]
  | succ a ih =>
    have e : x >>> (a + 1) = (x >>> 1) >>> a := by rw [Nat.add_comm, Nat.shiftRight_add]
    rw [show a + 1 + b = (a + b) + 1 by ring, pcS, pcS, ih, e]
    ring

theorem pcS_eq_sum (k x : ℕ) : pcS k x = ∑ t ∈ Finset.range k, (x >>> t) % 2 := by
  induction k generalizing x with
  | zero => simp [pcS]
  | succ k ih =>
    rw [pcS, ih, Finset.sum_range_succ']
    simp only [Nat.shiftRight_zero]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← Nat.shiftRight_add, Nat.add_comm]

theorem pcS_eq_count (k x : ℕ) : pcS k x = Nat.count (fun i => x.testBit i = true) k := by
  induction k generalizing x with
  | zero => simp [pcS]
  | succ k ih =>
    rw [pcS, ih, show k + 1 = 1 + k by omega, Nat.count_add]
    simp only [Nat.testBit_shiftRight]
    congr 1
    rw [Nat.count_succ, Nat.count_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

/-- Spec count of the set bits at positions `0, w, 2w, ..., (n-1)w`. -/
def cntS (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + cntS w n (x >>> w)

theorem cntS_le (w n x : ℕ) : cntS w n x ≤ n := by
  induction n generalizing x with
  | zero => simp [cntS]
  | succ n ih =>
    have := ih (x >>> w)
    have := Nat.mod_lt x (show 0 < 2 by norm_num)
    rw [cntS]
    omega

/-- The repunit in base `2 ^ w` with `n` digits. -/
def rep (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ w * rep w n + 1

theorem land_rep_succ (w : ℕ) (hw : 0 < w) (x r : ℕ) :
    x &&& (2 ^ w * r + 1) = 2 ^ w * ((x >>> w) &&& r) + x % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2 : x % 2 < 2 ^ w := by
    have := Nat.mod_lt x (show 0 < 2 by norm_num)
    omega
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
  by_cases hi : i < w
  · simp only [hi, if_true]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.testBit_zero, h]
    · have e1 : Nat.testBit 1 i = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      have e2 : (x % 2).testBit i = false := by
        apply Nat.testBit_lt_two_pow
        have := Nat.mod_lt x (show 0 < 2 by norm_num)
        have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hpos
        omega
      rw [e1, e2, Bool.and_false]
  · simp only [hi, if_false, Nat.testBit_and, Nat.testBit_shiftRight]
    rw [show w + (i - w) = i by omega]

theorem land_rep_mod (w : ℕ) (hw : 0 < w) (n x : ℕ) (hn : n < 2 ^ w - 1) :
    (x &&& rep w n) % (2 ^ w - 1) = cntS w n x := by
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ w = M + 1 := ⟨2 ^ w - 1, by have := Nat.one_le_two_pow (n := w); omega⟩
  have hM' : 2 ^ w - 1 = M := by omega
  have key : ∀ n x, (x &&& rep w n) % M = cntS w n x % M := by
    intro n
    induction n with
    | zero => intro x; simp [rep, cntS]
    | succ n ih =>
      intro x
      rw [rep, land_rep_succ w hw, cntS, hM]
      have e : (M + 1) * ((x >>> w) &&& rep w n) + x % 2 =
          M * ((x >>> w) &&& rep w n) + (((x >>> w) &&& rep w n) + x % 2) := by ring
      rw [e, Nat.mul_add_mod, Nat.add_mod, ih (x >>> w), ← Nat.add_mod, Nat.add_comm]
  rw [hM', key, Nat.mod_eq_of_lt]
  have := cntS_le w n x
  omega

/-- The fast popcount: `r` residues, `R` the repunit. -/
def fp (w R : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, x => (x &&& R) % (2 ^ w - 1) + fp w R r (x >>> 1)

theorem fp_eq (w : ℕ) (hw : 0 < w) (n : ℕ) (hn : n < 2 ^ w - 1) (r x : ℕ) :
    fp w (rep w n) r x = ∑ t ∈ Finset.range r, cntS w n (x >>> t) := by
  induction r generalizing x with
  | zero => simp [fp]
  | succ r ih =>
    rw [fp, ih, Finset.sum_range_succ', land_rep_mod w hw n x hn]
    simp only [Nat.shiftRight_zero]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← Nat.shiftRight_add, Nat.add_comm]

theorem sum_cntS (w n x : ℕ) :
    ∑ t ∈ Finset.range w, cntS w n (x >>> t) = pcS (w * n) x := by
  induction n generalizing x with
  | zero => simp [cntS, pcS]
  | succ n ih =>
    simp only [cntS]
    rw [Finset.sum_add_distrib, show w * (n + 1) = w + w * n by ring, pcS_add, ← ih (x >>> w),
      pcS_eq_sum w x]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_comm]

theorem rep_eq (w : ℕ) (hw : 0 < w) (n : ℕ) : rep w n = (2 ^ (w * n) - 1) / (2 ^ w - 1) := by
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ w = M + 1 := ⟨2 ^ w - 1, by have := Nat.one_le_two_pow (n := w); omega⟩
  have hMpos : 0 < M := by
    have : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    omega
  have key : ∀ n, rep w n * M + 1 = (M + 1) ^ n := by
    intro n
    induction n with
    | zero => simp [rep]
    | succ n ih => rw [rep, pow_succ, ← ih, hM]; ring
  rw [pow_mul, hM, show M + 1 - 1 = M by omega, ← key n, Nat.add_sub_cancel]
  exact (Nat.mul_div_cancel _ hMpos).symm

/-- **Fast popcount, soundness.** With `R = (2^(w*n) - 1) / (2^w - 1)` and `n < 2^w - 1`,
`fp w R w x` is the number of set bits of `x` below `w * n`. -/
theorem fp_spec (w n : ℕ) (hw : 0 < w) (hn : n < 2 ^ w - 1) (x : ℕ) :
    fp w ((2 ^ (w * n) - 1) / (2 ^ w - 1)) w x =
      Nat.count (fun i => x.testBit i = true) (w * n) := by
  rw [← rep_eq w hw, fp_eq w hw n hn, sum_cntS, pcS_eq_count]

/-- Primes plus marked composites fill `[2, X)`. -/
theorem count_prime_add_marked (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (X : ℕ)
    (hX : X ≤ N) :
    Nat.count Nat.Prime X + Nat.count (fun i => (cm N L).testBit i = true) X + min X 2 = X := by
  have h' := h
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  have hL := h'.1.2
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  induction X with
  | zero => simp
  | succ X ih =>
    have ih' := ih (by omega)
    rw [Nat.count_succ, Nat.count_succ]
    by_cases h2 : 2 ≤ X
    · have hs := sieve_spec N B L h X h2 (by omega)
      by_cases hb : (cm N L).testBit X = true
      · have hnp : ¬ X.Prime := fun hp => by rw [hs.2 hp] at hb; cases hb
        simp only [hb, hnp, if_true, if_false]
        omega
      · have hb' : (cm N L).testBit X = false := by simpa using hb
        have hp : X.Prime := hs.1 hb'
        simp only [hb', hp, if_true, Bool.false_eq_true, if_false]
        omega
    · have hnp : ¬ X.Prime := fun hp => h2 hp.two_le
      have hb : ¬ (cm N L).testBit X = true := by
        intro hb
        obtain ⟨p, hp, h1, -, -⟩ := (cm_testBit N L hpos X).1 hb
        have := (hL p hp).1
        omega
      have hb' : (cm N L).testBit X = false := by simpa using hb
      simp only [hb', hnp, Bool.false_eq_true, if_false]
      omega

/-- **Prime counting in about `3 * w` big operations after the sieve.** -/
theorem primeCounting'_fast (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (w n : ℕ)
    (hw : 0 < w) (hn : n < 2 ^ w - 1) (hX : w * n ≤ N) (h2 : 2 ≤ w * n) :
    Nat.primeCounting' (w * n) + 2 +
      (withVal (cm N L) fun m => fp w ((2 ^ (w * n) - 1) / (2 ^ w - 1)) w m) = w * n := by
  rw [withVal_eq, fp_spec w n hw hn]
  have := count_prime_add_marked N B L h (w * n) hX
  rw [Nat.primeCounting']
  omega

/-- The same with the kernel-computed popcount `v` passed in, so that no tactic has to
traverse the big mask term: use `(by decide +kernel)` for `hv`. -/
theorem primeCounting'_fast' (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (w n : ℕ)
    (hw : 0 < w) (hn : n < 2 ^ w - 1) (hX : w * n ≤ N) (h2 : 2 ≤ w * n) (v : ℕ)
    (hv : (withVal (cm N L) fun m => fp w ((2 ^ (w * n) - 1) / (2 ^ w - 1)) w m) = v) :
    Nat.primeCounting' (w * n) + 2 + v = w * n :=
  hv ▸ primeCounting'_fast N B L h w n hw hn hX h2

/-- Ready-to-use form: all numerals are explicit arguments, so neither the elaborator nor the
kernel has to compare `primeCounting' (w * n)` with `primeCounting' X` by unfolding.
Use `(by norm_num)` for the side goals and `(by decide +kernel)` for `hv`. -/
theorem primeCounting'_val (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (w n : ℕ)
    (hw : 0 < w) (hn : n < 2 ^ w - 1) (v r X : ℕ) (hXe : w * n = X) (hX : X ≤ N) (h2 : 2 ≤ X)
    (hv : (withVal (cm N L) fun m => fp w ((2 ^ (w * n) - 1) / (2 ^ w - 1)) w m) = v)
    (hr : r + 2 + v = X) : Nat.primeCounting' X = r := by
  subst hXe
  have := primeCounting'_fast' N B L h w n hw hn hX h2 v hv
  omega


/- ## Odious/evil prime walk (OeisA130911): Thue-Morse mask and an interval chain check -/

/-- Thue-Morse mask: bit `i < 2 ^ k` is set iff `i` has an odd number of binary ones. -/
def tm : ℕ → ℕ
  | 0 => 0
  | k + 1 => (fun t => t ||| ((2 ^ (2 ^ k) - 1 - t) <<< (2 ^ k))) (tm k)

theorem dsum_flip : ∀ k j, j < 2 ^ k →
    (Nat.digits 2 (j + 2 ^ k)).sum = (Nat.digits 2 j).sum + 1
  | 0, j, h => by
    have : j = 0 := by simpa using h
    subst this
    norm_num
  | k + 1, j, h => by
    have hn : 0 < j + 2 ^ (k + 1) := by positivity
    rw [Nat.digits_def' (by norm_num) hn]
    have h1 : (j + 2 ^ (k + 1)) % 2 = j % 2 := by rw [pow_succ]; omega
    have h2 : (j + 2 ^ (k + 1)) / 2 = j / 2 + 2 ^ k := by rw [pow_succ]; omega
    rw [h1, h2, List.sum_cons, dsum_flip k (j / 2) (by rw [pow_succ] at h; omega)]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [Nat.digits_def' (by norm_num) hj, List.sum_cons]
      ring

theorem tm_testBit (k i : ℕ) :
    (tm k).testBit i = (decide (i < 2 ^ k) && decide ((Nat.digits 2 i).sum % 2 = 1)) := by
  induction k generalizing i with
  | zero =>
    rw [tm, Nat.zero_testBit]
    by_cases h : i < 2 ^ 0
    · have : i = 0 := by simpa using h
      subst this
      simp
    · rw [decide_eq_false h, Bool.false_and]
  | succ k ih =>
    have hlt : tm k < 2 ^ (2 ^ k) := by
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      rw [ih]
      have : ¬ j < 2 ^ k := by omega
      simp [this]
    show (tm k ||| ((2 ^ (2 ^ k) - 1 - tm k) <<< (2 ^ k))).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.sub_sub, Nat.add_comm 1,
      Nat.testBit_two_pow_sub_succ hlt, ih, ih]
    by_cases h1 : i < 2 ^ k
    · have h2 : ¬ (i ≥ 2 ^ k) := by omega
      have h3 : i < 2 ^ (k + 1) := by rw [pow_succ]; omega
      simp [h1, h2, h3]
    · by_cases h2 : i < 2 ^ (k + 1)
      · have hj : i - 2 ^ k < 2 ^ k := by rw [pow_succ] at h2; omega
        have hf := dsum_flip k (i - 2 ^ k) hj
        rw [Nat.sub_add_cancel (by omega)] at hf
        have hge : i ≥ 2 ^ k := by omega
        simp only [h1, h2, hge, hj, decide_true, decide_false, Bool.false_and, Bool.true_and,
          Bool.false_or, hf]
        by_cases h3 : (Nat.digits 2 (i - 2 ^ k)).sum % 2 = 1
        · have : ¬ ((Nat.digits 2 (i - 2 ^ k)).sum + 1) % 2 = 1 := by omega
          simp [h3, this]
        · have : ((Nat.digits 2 (i - 2 ^ k)).sum + 1) % 2 = 1 := by omega
          simp [h3, this]
      · have hj : ¬ (i - 2 ^ k < 2 ^ k) := by rw [pow_succ] at h2; omega
        simp [h1, h2, hj]

/-- Sum over the first `n` primes as a sum over the primes below the `n`-th prime. -/
theorem sum_nth_prime (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f (Nat.nth Nat.Prime i) =
      ∑ p ∈ (Finset.range (Nat.nth Nat.Prime n)).filter Nat.Prime, f p := by
  induction n with
  | zero =>
    rw [Nat.nth_prime_zero_eq_two]
    have : (Finset.range 2).filter Nat.Prime = ∅ := by decide
    simp [this]
  | succ n ih =>
    have hset : (Finset.range (Nat.nth Nat.Prime (n + 1))).filter Nat.Prime =
        insert (Nat.nth Nat.Prime n) ((Finset.range (Nat.nth Nat.Prime n)).filter Nat.Prime) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hq⟩
        have := Nat.le_nth_of_lt_nth_succ hlt hq
        rcases Nat.lt_or_eq_of_le this with h | h
        · exact Or.inr ⟨h, hq⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hlt, hq⟩)
        · exact ⟨Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n),
            Nat.prime_nth_prime n⟩
        · exact ⟨hlt.trans (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)), hq⟩
    rw [Finset.sum_range_succ, ih, hset, Finset.sum_insert (by simp), add_comm]

/-- Counts of odious and evil primes below `X`. -/
def Oc (X : ℕ) : ℕ := Nat.count (fun i => Nat.Prime i ∧ (Nat.digits 2 i).sum % 2 = 1) X
def Ec (X : ℕ) : ℕ := Nat.count (fun i => Nat.Prime i ∧ ¬ (Nat.digits 2 i).sum % 2 = 1) X

theorem Oc_mono : Monotone Oc := fun _ _ h => Nat.count_monotone _ h
theorem Ec_mono : Monotone Ec := fun _ _ h => Nat.count_monotone _ h

theorem sum_sign_eq (X : ℕ) :
    ∑ p ∈ (Finset.range X).filter Nat.Prime,
      (if (Nat.digits 2 p).sum % 2 = 1 then (1 : ℤ) else -1) = (Oc X : ℤ) - (Ec X : ℤ) := by
  induction X with
  | zero => simp [Oc, Ec]
  | succ X ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    unfold Oc Ec at ih ⊢
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hp : Nat.Prime X
    · rw [if_pos hp, Finset.sum_insert (by simp), ih]
      by_cases ho : (Nat.digits 2 X).sum % 2 = 1
      · simp only [hp, ho, true_and, not_true_eq_false, if_true, if_false]
        push_cast
        ring
      · simp only [hp, ho, true_and, not_false_eq_true, if_true, if_false]
        push_cast
        ring
    · rw [if_neg hp, ih]
      simp only [hp, false_and, if_false]
      push_cast
      ring

theorem count_mod (z j X : ℕ) (hX : X ≤ j) :
    Nat.count (fun i => (z % 2 ^ j).testBit i = true) X =
      Nat.count (fun i => z.testBit i = true) X := by
  apply count_congr
  intro i hi
  rw [Nat.testBit_mod_two_pow, decide_eq_true (show i < j by omega), Bool.true_and]

def FP (n x : ℕ) : ℕ := fp 32 ((2 ^ (32 * n) - 1) / (2 ^ 32 - 1)) 32 x

theorem FP_spec (n x : ℕ) (hn : n < 2 ^ 32 - 1) :
    FP n x = Nat.count (fun i => x.testBit i = true) (32 * n) :=
  fp_spec 32 n (by norm_num) hn x

/-- The interval chain: consecutive boundaries `32 * a ≤ 32 * b` with
`E(32 b) ≤ O(32 a)`, read off the two masks. -/
def chain (N zo u : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: rest =>
    decide (1 ≤ a) && decide (a ≤ b) && decide (b < 2 ^ 32 - 1) && decide (32 * b ≤ N) &&
      decide (32 * b ≤ FP a (zo % 2 ^ (32 * a)) + FP b (u % 2 ^ (32 * b))) && chain N zo u b rest

def lst : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b :: rest => lst b rest

theorem chain_sound (N zo u : ℕ)
    (hzo : ∀ X, X ≤ N → 2 ≤ X → Nat.count (fun i => zo.testBit i = true) X = Oc X + 1)
    (hu : ∀ X, X ≤ N → 2 ≤ X → Nat.count (fun i => u.testBit i = true) X + Ec X + 1 = X)
    (l : List ℕ) : ∀ a, chain N zo u a l = true →
      ∀ x, 32 * a ≤ x → x < 32 * lst a l → Ec x ≤ Oc x := by
  induction l with
  | nil =>
    intro a _ x h1 h2
    simp only [lst] at h2
    omega
  | cons b rest ih =>
    intro a h x h1 h2
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨ha1, hab⟩, hb⟩, hbN⟩, hineq⟩, hrest⟩ := h
    by_cases hx : x ≤ 32 * b
    · rw [FP_spec a _ (by omega), FP_spec b _ hb, count_mod _ _ _ le_rfl, count_mod _ _ _ le_rfl,
        hzo (32 * a) (by omega) (by omega)] at hineq
      have h3 := hu (32 * b) hbN (by omega)
      have h4 : Ec x ≤ Ec (32 * b) := Ec_mono hx
      have h5 : Oc (32 * a) ≤ Oc x := Oc_mono h1
      omega
    · exact ih b hrest x (by omega) (by simpa [lst] using h2)

theorem Oc_succ (X : ℕ) : Oc (X + 1) =
    Oc X + if Nat.Prime X ∧ (Nat.digits 2 X).sum % 2 = 1 then 1 else 0 := Nat.count_succ _ _

theorem Ec_succ (X : ℕ) : Ec (X + 1) =
    Ec X + if Nat.Prime X ∧ ¬ (Nat.digits 2 X).sum % 2 = 1 then 1 else 0 := Nat.count_succ _ _

theorem Oc_add_Ec_le (X : ℕ) : Oc X + Ec X ≤ Nat.count Nat.Prime X := by
  induction X with
  | zero => simp [Oc, Ec]
  | succ X ih =>
    rw [Oc_succ, Ec_succ, Nat.count_succ]
    by_cases hp : Nat.Prime X <;> by_cases ho : (Nat.digits 2 X).sum % 2 = 1 <;>
      simp only [hp, ho, true_and, false_and, not_true_eq_false, not_false_eq_true, if_true,
        if_false] <;> omega

/-- The two masks count odious primes and (by complement) evil primes. -/
theorem masks_spec (N B k : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (hk : N ≤ 2 ^ k) :
    (∀ X, X ≤ N → 2 ≤ X →
      Nat.count (fun i => (tm k ^^^ (tm k &&& cm N L)).testBit i = true) X = Oc X + 1) ∧
    (∀ X, X ≤ N → 2 ≤ X →
      Nat.count (fun i => (tm k ||| cm N L).testBit i = true) X + Ec X + 1 = X) := by
  have h' := h
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  have hL := h'.1.2
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  have hm_small : ∀ i, i < 2 → (cm N L).testBit i = false := by
    intro i hi
    by_contra hb
    have hb' : (cm N L).testBit i = true := by simpa using hb
    obtain ⟨p, hp, h1, -, -⟩ := (cm_testBit N L hpos i).1 hb'
    have := (hL p hp).1
    omega
  have hbit : ∀ X, 2 ≤ X → X < N →
      (((tm k ^^^ (tm k &&& cm N L)).testBit X = true) ↔
        (Nat.Prime X ∧ (Nat.digits 2 X).sum % 2 = 1)) ∧
      (((tm k ||| cm N L).testBit X = true) ↔
        ¬ (Nat.Prime X ∧ ¬ (Nat.digits 2 X).sum % 2 = 1)) := by
    intro X h2 hXN
    have hlt : X < 2 ^ k := by omega
    have hs := sieve_spec N B L h X h2 hXN
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, tm_testBit, decide_eq_true hlt,
      Bool.true_and]
    by_cases hp : Nat.Prime X
    · rw [hs.2 hp]
      by_cases ho : (Nat.digits 2 X).sum % 2 = 1 <;> simp [hp, ho]
    · have hb : (cm N L).testBit X = true := by
        by_contra hb
        exact hp (hs.1 (by simpa using hb))
      rw [hb]
      by_cases ho : (Nat.digits 2 X).sum % 2 = 1 <;> simp [hp, ho]
  have h1k : N ≤ 1 ∨ 1 < 2 ^ k := by omega
  constructor
  · intro X hX h2
    induction X, h2 using Nat.le_induction with
    | base =>
      have hk1 : 1 < 2 ^ k := by omega
      have e0 : (tm k ^^^ (tm k &&& cm N L)).testBit 0 = false := by
        rw [Nat.testBit_xor, Nat.testBit_and, tm_testBit, hm_small 0 (by norm_num)]
        simp
      have e1 : (tm k ^^^ (tm k &&& cm N L)).testBit 1 = true := by
        rw [Nat.testBit_xor, Nat.testBit_and, tm_testBit, hm_small 1 (by norm_num),
          decide_eq_true hk1]
        norm_num
      have : Oc 2 = 0 := by
        rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, Oc_succ, Oc_succ]
        simp [Oc, Nat.not_prime_zero, Nat.not_prime_one]
      rw [this, show (2 : ℕ) = 0 + 1 + 1 from rfl, Nat.count_succ, Nat.count_succ, Nat.count_zero]
      simp [e0, e1]
    | succ X h2 ih =>
      have ih' := ih (by omega)
      rw [Nat.count_succ, Oc_succ]
      simp only [(hbit X h2 (by omega)).1]
      omega
  · intro X hX h2
    induction X, h2 using Nat.le_induction with
    | base =>
      have hk1 : 1 < 2 ^ k := by omega
      have e0 : (tm k ||| cm N L).testBit 0 = false := by
        rw [Nat.testBit_or, tm_testBit, hm_small 0 (by norm_num)]
        simp
      have e1 : (tm k ||| cm N L).testBit 1 = true := by
        rw [Nat.testBit_or, tm_testBit, hm_small 1 (by norm_num), decide_eq_true hk1]
        norm_num
      have : Ec 2 = 0 := by
        rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, Ec_succ, Ec_succ]
        simp [Ec, Nat.not_prime_zero, Nat.not_prime_one]
      rw [this, show (2 : ℕ) = 0 + 1 + 1 from rfl, Nat.count_succ, Nat.count_succ, Nat.count_zero]
      simp [e0, e1]
    | succ X h2 ih =>
      have ih' := ih (by omega)
      rw [Nat.count_succ, Ec_succ]
      simp only [(hbit X h2 (by omega)).2]
      by_cases hc : Nat.Prime X ∧ ¬ (Nat.digits 2 X).sum % 2 = 1
      · rw [if_neg (not_not.mpr hc), if_pos hc]
        omega
      · rw [if_pos hc, if_neg hc]
        omega

/-- One kernel run: sieve side conditions, the small range `8 ≤ x ≤ 64` bit by bit, the interval
chain from 64 to `N`, and at least `K` primes below `N`. -/
def fullCheck (N B k nb K : ℕ) (L bounds : List ℕ) : Bool :=
  decide (N ≤ (B + 1) ^ 2) &&
  L.all (fun p => decide (2 ≤ p) && decide (N ≤ p * 2 ^ pj N p)) &&
  withVal (cm N L) fun m =>
    (withVal (m % 2 ^ (B + 1)) fun ms =>
      allBelow (fun d => decide (d < 2) || ms.testBit d || L.contains d) (B + 1)) &&
    withVal (tm k) fun T =>
      withVal (T ^^^ (T &&& m)) fun zo => withVal (T ||| m) fun u =>
        (withVal (zo % 2 ^ 64) fun zs => withVal (u % 2 ^ 64) fun us =>
          allBelow (fun x => decide (x < 8) || decide (x ≤ pcS x zs + pcS x us)) 65) &&
        chain N zo u 2 bounds && decide (N ≤ 32 * lst 2 bounds) &&
        decide (nb < 2 ^ 32 - 1) && decide (K + 2 + FP nb u ≤ FP nb zo + 32 * nb)

theorem fullCheck_spec (N B k nb K : ℕ) (L bounds : List ℕ)
    (h : fullCheck N B k nb K L bounds = true) (hk : N ≤ 2 ^ k) (h64 : 64 ≤ N)
    (hnb : N = 32 * nb) :
    (∀ x, 8 ≤ x → x < N → Ec x ≤ Oc x) ∧ K ≤ Nat.count Nat.Prime N := by
  simp only [fullCheck, withVal_eq, Bool.and_eq_true] at h
  obtain ⟨hs1, hs2, ⟨⟨⟨hsmall, hchain⟩, hlst⟩, hnb'⟩, hK⟩ := h
  have hs : sieveOK N B L = true := by
    simp only [sieveOK, withVal_eq, Bool.and_eq_true]
    refine ⟨hs1, ?_⟩
    rw [allBelow_spec] at hs2 ⊢
    intro d hd
    have := hs2 d hd
    rwa [Nat.testBit_mod_two_pow, decide_eq_true hd, Bool.true_and] at this
  obtain ⟨hzo, hu⟩ := masks_spec N B k L hs hk
  rw [decide_eq_true_eq] at hlst hnb' hK
  constructor
  · intro x h8 hx
    by_cases hx64 : x < 65
    · have := (allBelow_spec _ 65).1 hsmall x hx64
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h | h
      · omega
      · rw [pcS_eq_count, pcS_eq_count, count_mod _ 64 x (by omega), count_mod _ 64 x (by omega),
          hzo x (by omega) (by omega)] at h
        have := hu x (by omega) (by omega)
        omega
    · exact chain_sound N _ _ hzo hu bounds 2 hchain x (by omega) (by omega)
  · rw [FP_spec nb _ hnb', FP_spec nb _ hnb', ← hnb, hzo N le_rfl (by omega)] at hK
    have := hu N le_rfl (by omega)
    have := Oc_add_Ec_le N
    omega

def L : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931]

def bounds : List Nat := [3, 5, 9, 17, 27, 44, 68, 106, 162, 234, 318, 428, 578, 750, 937, 1182, 1520, 1966, 2495, 2988, 3467, 3977, 4560, 5306, 6202, 7227, 8444, 9858, 11196, 12373, 13620, 15053, 16576, 18411, 20702, 23304, 26346, 29965, 34026, 38209, 42374, 46222, 49689, 53255, 57461, 61978, 66681, 72039, 78171, 85268, 93151, 101655, 111150, 121687, 133731, 146236, 158840, 171574, 183335, 194162, 205278, 217311, 230819, 244790, 258779, 274218, 291754, 311043, 332507, 355660, 380202, 406990, 435948, 467108, 483934]

theorem chk : fullCheck 15485888 3936 24 483934 1000001 L bounds = true := by decide +kernel

end KT

theorem OMA.solution : OMA.R_OeisA130911_conjecture_R1.H1 := by
  intro n h3 hn
  obtain ⟨hmain, hK⟩ := KT.fullCheck_spec _ _ _ _ _ _ _ KT.chk (by norm_num) (by norm_num)
    (by norm_num)
  have hlt : Nat.nth Nat.Prime n < 15485888 :=
    Nat.nth_lt_of_lt_count (lt_of_lt_of_le (by omega : n < 1000001) hK)
  have h8 : 8 ≤ Nat.nth Nat.Prime n := by
    have := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (show 4 ≤ n by omega)
    rw [Nat.nth_prime_four_eq_eleven] at this
    exact le_trans (by norm_num) this
  have hle := hmain _ h8 hlt
  have e : ∀ p, OeisA130911.signWeight p =
      if (Nat.digits 2 p).sum % 2 = 1 then (1 : ℤ) else -1 := fun p => rfl
  unfold OeisA130911.a
  rw [KT.sum_nth_prime OeisA130911.signWeight n]
  simp only [e]
  rw [KT.sum_sign_eq]
  have : (KT.Ec (Nat.nth Nat.Prime n) : ℤ) ≤ KT.Oc (Nat.nth Nat.Prime n) := by exact_mod_cast hle
  linarith
