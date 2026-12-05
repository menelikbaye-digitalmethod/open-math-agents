import OMAStatements.S_oeis_a354798

namespace BinaryTwoUp

/-- Symbolic representation of terms in OEIS A354169 (`0`, `2^e`, or `2^e + 2^f`). -/
inductive Term
  | zero : Term
  | one (e : ℕ) : Term
  | two (e f : ℕ) : Term
  deriving DecidableEq, Repr

def Term.val : Term → ℕ
  | .zero => 0
  | .one e => 2 ^ e
  | .two e f => 2 ^ e + 2 ^ f

def Term.bits : Term → Finset ℕ
  | .zero => ∅
  | .one e => {e}
  | .two e f => {e, f}

def Term.bitsList : Term → List ℕ
  | .zero => []
  | .one e => [e]
  | .two e f => [e, f]

def Term.wf : Term → Prop
  | .zero => True
  | .one _ => True
  | .two e f => e < f

def Term.wfBool : Term → Bool
  | .zero => true
  | .one _ => true
  | .two e f => decide (e < f)

def Term.isOne : Term → Bool
  | .one _ => true
  | _ => false

def Term.fstBit : Term → ℕ
  | .zero => 0
  | .one e => e
  | .two e _ => e

def Term.maxBit : Term → ℕ
  | .zero => 0
  | .one e => e
  | .two _ f => f

/-- Value of a finite set of bit indices. -/
def toNat (B : Finset ℕ) : ℕ := ∑ i ∈ B, 2 ^ i

lemma Term.bits_eq_toFinset (t : Term) : t.bits = t.bitsList.toFinset := by
  cases t <;> simp [Term.bits, Term.bitsList]

lemma Term.val_eq_toNat {t : Term} (ht : t.wf) : t.val = toNat t.bits := by
  cases t with
  | zero => simp only [Term.val, toNat, Term.bits, Finset.sum_empty]
  | one e => simp only [Term.val, toNat, Term.bits, Finset.sum_singleton]
  | two e f =>
    simp only [Term.wf] at ht
    simp only [Term.val, toNat, Term.bits, Finset.sum_pair (Nat.ne_of_lt ht)]

private lemma toNat_range_spec : ∀ K : ℕ, ∀ B : Finset ℕ, B ⊆ Finset.range K →
    toNat B < 2 ^ K ∧ ∀ j : ℕ, (toNat B).testBit j = decide (j ∈ B)
  | 0, B, hB => by
    have hE : B = ∅ := Finset.subset_empty.mp (by simpa only [Finset.range_zero] using hB)
    subst hE
    simp [toNat]
  | K + 1, B, hB => by
    let B' := B.erase K
    have hB' : B' ⊆ Finset.range K := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have := Finset.mem_range.mp (hB hx.2)
      exact Finset.mem_range.mpr (by omega)
    obtain ⟨hlt', hbit'⟩ := toNat_range_spec K B' hB'
    by_cases hK : K ∈ B
    · have hsum : toNat B = toNat B' + 2 ^ K := by
        unfold toNat
        rw [← Finset.add_sum_erase B (fun i => 2 ^ i) hK]
        ring
      refine ⟨?_, ?_⟩
      · rw [hsum, pow_succ']
        omega
      · intro j
        rcases lt_trichotomy j K with hj | rfl | hj
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hj
          have hd' : K = j + (d + 1) := by omega
          rw [hsum, hd', Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ (j + (d + 1)) = 2 ^ j * (2 * 2 ^ d) := by ring
          rw [hpow, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
          rw [← Nat.testBit_eq_decide_div_mod_eq, hbit']
          simp only [B', Finset.mem_erase, Nat.ne_of_lt hj, ne_eq, not_false_eq_true, true_and]
        · have hdiv : (toNat B' + 2 ^ j) / 2 ^ j = 1 := by
            rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt']
          rw [hsum, Nat.testBit_eq_decide_div_mod_eq, hdiv]
          simp only [Nat.one_mod, decide_true, hK]
        · have hge : 2 ^ (K + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
          have hltj : toNat B < 2 ^ j := by rw [hsum, pow_succ'] at *; omega
          rw [Nat.testBit_lt_two_pow hltj]
          have hnot : j ∉ B := fun h => by
            have := Finset.mem_range.mp (hB h)
            omega
          simp only [hnot, decide_false]
    · have hEq : B = B' := (Finset.erase_eq_self.mpr hK).symm
      rw [hEq]
      refine ⟨lt_trans hlt' (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self K)), ?_⟩
      intro j
      exact hbit' j

lemma toNat_lt_two_pow {B : Finset ℕ} {K : ℕ} (h : ∀ b ∈ B, b < K) : toNat B < 2 ^ K :=
  (toNat_range_spec K B fun _ hx => Finset.mem_range.mpr (h _ hx)).1

lemma testBit_toNat (B : Finset ℕ) (j : ℕ) : (toNat B).testBit j = decide (j ∈ B) := by
  let K := B.sup id + 1
  have hB : B ⊆ Finset.range K := fun x hx => by
    have : x ≤ B.sup id := Finset.le_sup (f := id) hx
    exact Finset.mem_range.mpr (by omega)
  exact (toNat_range_spec K B hB).2 j

lemma toNat_inj {B₁ B₂ : Finset ℕ} : toNat B₁ = toNat B₂ ↔ B₁ = B₂ := by
  constructor
  · intro h
    ext j
    have hj := congrArg (fun x => x.testBit j) h
    simp only [testBit_toNat, decide_eq_decide] at hj
    exact hj
  · intro h; rw [h]

lemma toNat_land_eq_zero {B₁ B₂ : Finset ℕ} :
    toNat B₁ &&& toNat B₂ = 0 ↔ Disjoint B₁ B₂ := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i hi1 hi2
    have hbit := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_land, Nat.zero_testBit, testBit_toNat, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hbit
    rcases hbit with h1 | h2
    · exact h1 hi1
    · exact h2 hi2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_land, Nat.zero_testBit, testBit_toNat, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases hi1 : i ∈ B₁
    · exact Or.inr (h hi1)
    · exact Or.inl hi1

lemma toNat_eq_pow_iff {B : Finset ℕ} {r : ℕ} : toNat B = 2 ^ r ↔ B = {r} := by
  have hr : 2 ^ r = toNat {r} := by simp only [toNat, Finset.sum_singleton]
  rw [hr, toNat_inj]

lemma mem_filter_range_disjoint_of_land {m z : ℕ} (hm : m < 2 ^ z)
    {W : Finset ℕ} (hdisj : ∀ b ∈ W, m &&& 2 ^ b = 0) :
    let B := (Finset.range z).filter (fun i => m.testBit i = true)
    toNat B = m ∧ B ⊆ Finset.range z \ W := by
  intro B
  refine ⟨?_, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_toNat]
    by_cases hj : j < z
    · simp only [B, Finset.mem_filter, Finset.mem_range, hj, true_and]
      cases m.testBit j <;> decide
    · have hm' : m.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
      have hnot : j ∉ B := fun h => by
        rw [Finset.mem_filter, Finset.mem_range] at h; omega
      simp only [hnot, decide_false, hm']
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    rw [Finset.mem_sdiff, Finset.mem_range]
    refine ⟨hb.1, fun hbW => ?_⟩
    have hbit := congrArg (fun x => x.testBit b) (hdisj b hbW)
    simp only [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_two_pow, decide_true,
      Bool.and_true] at hbit
    rw [hb.2] at hbit
    exact Bool.false_ne_true hbit.symm

lemma subset_sdiff_of_window_land {N m z : ℕ} (hm : m < 2 ^ z) {A : ℕ → Term}
    (hwf : ∀ k, k < N → (A k).wf) {Widx : Finset ℕ}
    (hWin : ∀ k ∈ Widx, k < N)
    (hperp : ∀ k ∈ Widx, m &&& (A k).val = 0) :
    ∃ B, toNat B = m ∧ B ⊆ Finset.range z \ Widx.biUnion (fun k => (A k).bits) := by
  have h1 := mem_filter_range_disjoint_of_land hm (W := Widx.biUnion (fun k => (A k).bits)) ?_
  · exact ⟨_, h1.1, h1.2⟩
  · intro b hb
    rw [Finset.mem_biUnion] at hb
    rcases hb with ⟨k, hk, hbk⟩
    have hp := hperp k hk
    rw [(A k).val_eq_toNat (hwf k (hWin k hk))] at hp
    apply Nat.eq_of_testBit_eq
    intro j
    have hj := congrArg (fun x => x.testBit j) hp
    simp only [Nat.testBit_land, Nat.zero_testBit, testBit_toNat, Nat.testBit_two_pow] at hj ⊢
    by_cases hjb : j = b
    · subst hjb
      simp only [hbk, decide_true, Bool.and_true] at hj
      simp only [hj, decide_true, Bool.false_and]
    · simp only [decide_eq_false (Ne.symm hjb), Bool.and_false]

/-- Base terms `0..96` for OEIS A354169. -/
def baseTerms : List Term := [
  .zero, .one 0, .one 1, .one 2, .one 3, .two 0 1, .one 4, .one 5,
  .one 6, .two 2 3, .one 7, .one 8, .one 9, .two 0 4, .one 10, .two 1 5,
  .one 11, .one 12, .one 13, .two 2 6, .one 14, .two 3 7, .one 15, .one 16,
  .one 17, .two 8 9, .one 18, .one 19, .one 20, .two 0 10, .one 21, .two 1 4,
  .one 22, .two 5 11, .one 23, .one 24, .one 25, .two 12 13, .one 26, .one 27,
  .one 28, .two 2 14, .one 29, .two 3 6, .one 30, .two 7 15, .one 31, .one 32,
  .one 33, .two 16 17, .one 34, .one 35, .one 36, .two 8 18, .one 37, .two 9 19,
  .one 38, .one 39, .one 40, .two 0 20, .one 41, .two 10 21, .one 42, .one 43,
  .one 44, .two 1 22, .one 45, .two 4 5, .one 46, .two 11 23, .one 47, .one 48,
  .one 49, .two 24 25, .one 50, .one 51, .one 52, .two 12 26, .one 53, .two 13 27,
  .one 54, .one 55, .one 56, .two 2 28, .one 57, .two 14 29, .one 58, .one 59,
  .one 60, .two 3 30, .one 61, .two 6 7, .one 62, .two 15 31, .one 63, .one 64,
  .one 65
]

def baseChunk (c : ℕ) : Fin 12 → Term := fun i =>
  baseTerms.getD (12 * c + 1 + i.1) .zero

def isXULoop : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, c =>
    if c < 2 then false
    else if c < 4 then true
    else if c % 2 = 0 then false
    else isXULoop fuel (c / 2)

def isXU (c : ℕ) : Bool := isXULoop c c

def zStart (c : ℕ) : ℕ := 18 + 8 * (c - 2)

/-- Transform a 6-term `V/W` atom into a 12-term `V W` output chunk. -/
def step6 (u v r : ℕ) (t0 t4 : Term) (d : ℕ) : Fin 12 → Term
  | 0 => .two u v
  | 1 => .one r
  | 2 => .one (r + 1)
  | 3 => .one (r + 2)
  | 4 => .two t0.fstBit d
  | 5 => .one (r + 3)
  | 6 => .two t0.maxBit (d + 1)
  | 7 => .one (r + 4)
  | 8 => .one (r + 5)
  | 9 => .one (r + 6)
  | 10 => .two t4.fstBit (d + 2)
  | 11 => .one (r + 7)

/-- Produce `(chunk (2*c), chunk (2*c + 1))` from `prev = chunk (c - 1)` and `inp = chunk c`. -/
def stepChunk (xu : Bool) (r : ℕ) (prev inp : Fin 12 → Term) :
    (Fin 12 → Term) × (Fin 12 → Term) :=
  let u := (prev 10).maxBit
  let v := (prev 11).maxBit
  let c0 := step6 u v r (inp 0) (inp 4) (inp 1).fstBit
  let u2 := (inp 4).maxBit
  let v2 := (inp 5).fstBit
  let c1 : Fin 12 → Term :=
    if !xu then
      step6 u2 v2 (r + 8) (inp 6) (inp 10) (inp 7).fstBit
    else fun
      | 0 => .two u2 v2
      | 1 => .one (r + 8)
      | 2 => .one (r + 9)
      | 3 => .one (r + 10)
      | 4 => .two (inp 6).fstBit (inp 7).fstBit
      | 5 => .one (r + 11)
      | 6 => .two (inp 6).maxBit (inp 8).maxBit
      | 7 => .one (r + 12)
      | 8 => .two (inp 8).fstBit (inp 9).fstBit
      | 9 => .one (r + 13)
      | 10 => .one (r + 14)
      | 11 => .one (r + 15)
  (c0, c1)

def chunk (c : ℕ) : Fin 12 → Term :=
  if c < 8 then baseChunk c
  else
    let res := stepChunk (isXU (c / 2)) (zStart (2 * (c / 2))) (chunk (c / 2 - 1)) (chunk (c / 2))
    if c % 2 = 0 then res.1 else res.2
termination_by c
decreasing_by
  · have : c / 2 ≤ c := Nat.div_le_self c 2
    omega
  · exact Nat.div_lt_self (by omega) (by decide)

def T0 : ℕ → Term
  | 0 => .zero
  | n + 1 => chunk (n / 12) ⟨n % 12, Nat.mod_lt n (by decide)⟩

lemma T0_base {t : ℕ} (ht : t ≤ 96) : T0 t = baseTerms.getD t .zero := by
  cases t with
  | zero => rfl
  | succ m =>
    have hc : m / 12 < 8 := by omega
    rw [T0]
    conv_lhs => rw [chunk]
    rw [if_pos hc, baseChunk]
    have hm : 12 * (m / 12) + 1 + m % 12 = m + 1 := by omega
    rw [hm]

lemma T0_chunk_eq (c : ℕ) (i : Fin 12) : T0 (12 * c + 1 + i.1) = chunk c i := by
  have h1 : 12 * c + 1 + i.1 = (12 * c + i.1) + 1 := by omega
  rw [h1, T0]
  have hdiv : (12 * c + i.1) / 12 = c := by omega
  have hmod : (12 * c + i.1) % 12 = i.1 := by omega
  congr 1
  ext
  exact hmod

lemma chunk_lt_eight {c : ℕ} (hc : c < 8) : chunk c = baseChunk c := by
  conv_lhs => rw [chunk]
  rw [if_pos hc]

lemma isXULoop_eq {f1 f2 c : ℕ} (h1 : c ≤ f1) (h2 : c ≤ f2) :
    isXULoop f1 c = isXULoop f2 c := by
  induction f1 generalizing f2 c with
  | zero =>
    have hc : c = 0 := by omega
    subst hc
    cases f2 with
    | zero => rfl
    | succ k => simp [isXULoop]
  | succ k1 ih =>
    cases f2 with
    | zero =>
      have hc : c = 0 := by omega
      subst hc
      unfold isXULoop
      rfl
    | succ k2 =>
      unfold isXULoop
      split_ifs with hlt2 hlt4 hev
      · rfl
      · rfl
      · rfl
      · exact ih (by omega) (by omega)

lemma isXU_even {p : ℕ} (hp : 2 ≤ p) : isXU (2 * p) = false := by
  unfold isXU
  have hk : 2 * p = (2 * p - 1) + 1 := by omega
  rw [hk]
  unfold isXULoop
  have h1 : ¬ (2 * p < 2) := by omega
  have h2 : ¬ (2 * p < 4) := by omega
  have h3 : (2 * p) % 2 = 0 := by omega
  simp only [← hk, h1, ↓reduceIte, h2, h3]

lemma isXU_odd {p : ℕ} (hp : 2 ≤ p) : isXU (2 * p + 1) = isXU p := by
  unfold isXU
  conv_lhs => unfold isXULoop
  have h1 : ¬ (2 * p + 1 < 2) := by omega
  have h2 : ¬ (2 * p + 1 < 4) := by omega
  have h3 : ¬ ((2 * p + 1) % 2 = 0) := by omega
  have h4 : (2 * p + 1) / 2 = p := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4]
  exact isXULoop_eq (by omega) (le_refl p)

lemma stepChunk_even {p : ℕ} (hp : 4 ≤ p) :
    chunk (2 * p) = (stepChunk (isXU p) (zStart (2 * p)) (chunk (p - 1)) (chunk p)).1 := by
  conv_lhs => unfold chunk
  have hge : ¬ (2 * p < 8) := by omega
  rw [if_neg hge]
  have hp1 : 2 * p / 2 = p := by omega
  have hp2 : (2 * p) % 2 = 0 := by omega
  simp only [hp1, hp2, ↓reduceIte]

lemma stepChunk_odd {p : ℕ} (hp : 4 ≤ p) :
    chunk (2 * p + 1) = (stepChunk (isXU p) (zStart (2 * p)) (chunk (p - 1)) (chunk p)).2 := by
  conv_lhs => unfold chunk
  have hge : ¬ (2 * p + 1 < 8) := by omega
  rw [if_neg hge]
  have hp1 : (2 * p + 1) / 2 = p := by omega
  have hp2 : (2 * p + 1) % 2 ≠ 0 := by omega
  simp only [hp1, if_neg hp2]

/-- Structural invariant on `chunk c` for `2 ≤ c`. -/
def ChunkStruct (c : ℕ) : Prop :=
  let ch := chunk c
  let r := zStart c
  (∀ i : Fin 12, (ch i).wf ∧ ch i ≠ .zero) ∧
  (∀ i : Fin 12, ∀ b ∈ (ch i).bits, (ch i).isOne = false → b < r) ∧
  (if !isXU c then
    ch 1 = .one r ∧ ch 2 = .one (r + 1) ∧ ch 3 = .one (r + 2) ∧ ch 5 = .one (r + 3) ∧
    ch 7 = .one (r + 4) ∧ ch 8 = .one (r + 5) ∧ ch 9 = .one (r + 6) ∧ ch 11 = .one (r + 7) ∧
    (ch 0).isOne = false ∧ (ch 4).isOne = false ∧ (ch 6).isOne = false ∧ (ch 10).isOne = false
   else
    ch 1 = .one r ∧ ch 2 = .one (r + 1) ∧ ch 3 = .one (r + 2) ∧ ch 5 = .one (r + 3) ∧
    ch 7 = .one (r + 4) ∧ ch 9 = .one (r + 5) ∧ ch 10 = .one (r + 6) ∧ ch 11 = .one (r + 7) ∧
    (ch 0).isOne = false ∧ (ch 4).isOne = false ∧ (ch 6).isOne = false ∧ (ch 8).isOne = false) ∧
  (4 ≤ c → isXU c = true →
    (ch 6).maxBit < (ch 8).maxBit ∧
    (ch 6).maxBit ≠ (ch 8).fstBit ∧
    (∃ m < 12 * c + 7, (T0 m).bits = {(ch 6).maxBit, (ch 8).fstBit}) ∧
    (∃ s₁, 2 * s₁ + 1 = 12 * c + 9 ∧ T0 s₁ = .one (ch 8).maxBit))

lemma chunk_wf_bits_two {t : Term} (hwf : t.wf) (hne : t ≠ .zero) (hnot : t.isOne = false) :
    ∃ x y, t = .two x y ∧ x < y ∧ t.fstBit = x ∧ t.maxBit = y := by
  cases t with
  | zero => exact (hne rfl).elim
  | one _ => simp only [Term.isOne] at hnot; cases hnot
  | two x y => exact ⟨x, y, rfl, hwf, rfl, rfl⟩

lemma chunkStruct_last_lt {c : ℕ} (_hc : 2 ≤ c) (hs : ChunkStruct c) :
    (chunk c 10).maxBit < (chunk c 11).maxBit ∧ (chunk c 11) = .one (zStart c + 7) := by
  rcases hs with ⟨hwf, hbound, hshape, _⟩
  by_cases hxu : isXU c = true
  · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hshape
    rw [hshape.2.2.2.2.2.2.1, hshape.2.2.2.2.2.2.2.1]
    constructor
    · simp only [Term.maxBit]; omega
    · rfl
  · have hxuf : isXU c = false := Bool.eq_false_iff.mpr hxu
    simp only [hxuf, Bool.not_false, ↓reduceIte] at hshape
    have h10wf := (hwf 10).1
    have h10ne := (hwf 10).2
    have h10not := hshape.2.2.2.2.2.2.2.2.2.2.2
    rcases chunk_wf_bits_two h10wf h10ne h10not with ⟨x, y, h10, hxy, _, hmax⟩
    have hy : y < zStart c := hbound 10 y (by rw [h10]; simp only [Term.bits, Finset.mem_insert,
      Finset.mem_singleton, or_true]) h10not
    rw [hshape.2.2.2.2.2.2.2.1]
    constructor
    · rw [hmax]; simp only [Term.maxBit]; omega
    · rfl

def checkBaseChunkBool (c : ℕ) : Bool :=
  let r := zStart c
  let ch := baseChunk c
  let wfOk := (List.finRange 12).all fun i => (ch i).wfBool && decide (ch i ≠ .zero)
  let boundOk := (List.finRange 12).all fun i =>
    if (ch i).isOne then true else (ch i).bitsList.all fun b => decide (b < r)
  let shapeOk :=
    if !isXU c then
      ch 1 == .one r && ch 2 == .one (r + 1) && ch 3 == .one (r + 2) && ch 5 == .one (r + 3) &&
      ch 7 == .one (r + 4) && ch 8 == .one (r + 5) && ch 9 == .one (r + 6) && ch 11 == .one (r + 7) &&
      !(ch 0).isOne && !(ch 4).isOne && !(ch 6).isOne && !(ch 10).isOne
    else
      ch 1 == .one r && ch 2 == .one (r + 1) && ch 3 == .one (r + 2) && ch 5 == .one (r + 3) &&
      ch 7 == .one (r + 4) && ch 9 == .one (r + 5) && ch 10 == .one (r + 6) && ch 11 == .one (r + 7) &&
      !(ch 0).isOne && !(ch 4).isOne && !(ch 6).isOne && !(ch 8).isOne
  wfOk && boundOk && shapeOk

lemma checkBaseChunk_ok : [2, 3, 4, 5, 6, 7].all checkBaseChunkBool = true := by decide

lemma baseChunk_wf_ne (t : Term) (h : t.wfBool = true ∧ decide (t ≠ .zero) = true) :
    t.wf ∧ t ≠ .zero := by
  rw [decide_eq_true_eq] at h
  cases t with
  | zero => exact (h.2 rfl).elim
  | one e => exact ⟨trivial, h.2⟩
  | two x y => simp only [Term.wfBool, decide_eq_true_eq] at h; exact ⟨h.1, h.2⟩

private lemma chunkStruct_base (c : ℕ) (_hc2 : 2 ≤ c) (hc8 : c < 8) : ChunkStruct c := by
  have hmem : c ∈ [2, 3, 4, 5, 6, 7] := by
    rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) with h | h | h | h | h | h <;> simp [h]
  have hok : checkBaseChunkBool c = true := (List.all_eq_true.mp checkBaseChunk_ok) c hmem
  simp only [checkBaseChunkBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hwf, hbound⟩, hshape⟩
  unfold ChunkStruct
  rw [chunk_lt_eight hc8]
  refine ⟨fun i => ?_, fun i b hb hnot => ?_, ?_, fun _ hxu => ?_⟩
  · have h' := hwf i
    exact baseChunk_wf_ne _ ⟨h'.1, decide_eq_true h'.2⟩
  · have hb' := hbound i
    rw [hnot, if_neg (by decide)] at hb'
    rw [List.all_eq_true] at hb'
    rw [Term.bits_eq_toFinset, List.mem_toFinset] at hb
    exact decide_eq_true_eq.mp (hb' b hb)
  · by_cases hxu : isXU c = true
    · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hshape ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hshape
      tauto
    · have hxuf : isXU c = false := Bool.eq_false_iff.mpr hxu
      simp only [hxuf, Bool.not_false, ↓reduceIte] at hshape ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hshape
      tauto
  · have hc57 : c = 5 ∨ c = 7 := by
      rcases (by omega : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) with rfl | rfl | rfl | rfl <;>
        (try simp [isXU] at hxu) <;> tauto
    rcases hc57 with rfl | rfl
    · refine ⟨by decide, by decide, ?_, ?_⟩
      · refine ⟨33, by omega, ?_⟩
        rw [T0_base (by omega)]; decide
      · refine ⟨34, by omega, ?_⟩
        rw [T0_base (by omega)]; decide
    · refine ⟨by decide, by decide, ?_, ?_⟩
      · refine ⟨45, by omega, ?_⟩
        rw [T0_base (by omega)]; decide
      · refine ⟨46, by omega, ?_⟩
        rw [T0_base (by omega)]; decide

lemma chunkStruct_all : ∀ c : ℕ, 2 ≤ c → ChunkStruct c := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro hc2
    by_cases hc8 : c < 8
    · exact chunkStruct_base c hc2 hc8
    · have hcge8 : 8 ≤ c := by omega
      set p := c / 2 with hp_def
      have hp4 : 4 ≤ p := by omega
      have ih_prev := ih (p - 1) (by omega) (by omega)
      have ih_p := ih p (by omega) (by omega)
      have hprev_last := chunkStruct_last_lt (by omega) ih_prev
      rcases ih_p with ⟨hp_wf, hp_bound, hp_shape, hp_anc⟩
      have hzpm1 : zStart (p - 1) + 7 < zStart (2 * p) := by unfold zStart; omega
      have hz_prev : ∀ b ∈ (chunk (p - 1) 10).bits ∪ (chunk (p - 1) 11).bits, b < zStart (2 * p) := by
        intro b hb
        rcases Finset.mem_union.mp hb with hb10 | hb11
        · have hlt := ih_prev.2.1 10 b hb10
          by_cases h10 : (chunk (p - 1) 10).isOne = true
          · have hxu_p1 : isXU (p - 1) = true := by
              by_cases hx : isXU (p - 1) = true
              · exact hx
              · have hs := ih_prev.2.2.1
                simp only [Bool.eq_false_iff.mpr hx, Bool.not_false, ↓reduceIte] at hs
                rw [hs.2.2.2.2.2.2.2.2.2.2.2] at h10
                cases h10
            have hs := ih_prev.2.2.1
            simp only [hxu_p1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
            rw [hs.2.2.2.2.2.2.1] at hb10
            simp only [Term.bits, Finset.mem_singleton] at hb10
            subst hb10; unfold zStart; omega
          · have hlt' := hlt (Bool.eq_false_iff.mpr h10)
            unfold zStart at hlt' ⊢; omega
        · rw [hprev_last.2] at hb11
          simp only [Term.bits, Finset.mem_singleton] at hb11
          subst hb11; exact hzpm1
      have hzp_odd : zStart (2 * p + 1) = zStart (2 * p) + 8 := by unfold zStart; omega
      rcases Nat.mod_two_eq_zero_or_one c with hceven | hcodd
      · have hcp : c = 2 * p := by omega
        rw [hcp]
        unfold ChunkStruct
        rw [stepChunk_even hp4, isXU_even (by omega : 2 ≤ p)]
        simp only [stepChunk, Bool.not_false]
        have h0 : ∃ b c0, chunk p 0 = .two b c0 ∧ b < c0 ∧ c0 < zStart p := by
          have hn : (chunk p 0).isOne = false := by
            by_cases hxu : isXU p = true
            · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp_shape; exact hp_shape.2.2.2.2.2.2.2.2.1
            · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hp_shape; exact hp_shape.2.2.2.2.2.2.2.2.1
          rcases chunk_wf_bits_two (hp_wf 0).1 (hp_wf 0).2 hn with ⟨b, c0, h0, hbc, _⟩
          exact ⟨b, c0, h0, hbc, hp_bound 0 c0 (by rw [h0]; simp only [Term.bits, Finset.mem_insert,
            Finset.mem_singleton, or_true]) hn⟩
        have h4 : ∃ e f, chunk p 4 = .two e f ∧ e < f ∧ f < zStart p := by
          have hn : (chunk p 4).isOne = false := by
            by_cases hxu : isXU p = true
            · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp_shape; exact hp_shape.2.2.2.2.2.2.2.2.2.1
            · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hp_shape; exact hp_shape.2.2.2.2.2.2.2.2.2.1
          rcases chunk_wf_bits_two (hp_wf 4).1 (hp_wf 4).2 hn with ⟨e, f, h4', hef, _⟩
          exact ⟨e, f, h4', hef, hp_bound 4 f (by rw [h4']; simp only [Term.bits, Finset.mem_insert,
            Finset.mem_singleton, or_true]) hn⟩
        have h1 : chunk p 1 = .one (zStart p) := by
          by_cases hxu : isXU p = true
          · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp_shape; exact hp_shape.1
          · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hp_shape; exact hp_shape.1
        rcases h0 with ⟨b, c0, h0eq, hbc, hc0lt⟩
        rcases h4 with ⟨e, f, h4eq, hef, hflt⟩
        have hu_lt_v : (chunk (p - 1) 10).maxBit < (chunk (p - 1) 11).maxBit := hprev_last.1
        have hu_lt_z : (chunk (p - 1) 10).maxBit < zStart (2 * p) := by
          have hm : (chunk (p - 1) 10).maxBit ∈ (chunk (p - 1) 10).bits := by
            cases h10 : chunk (p - 1) 10 <;> simp only [Term.maxBit, Term.bits, Finset.mem_singleton,
              Finset.mem_insert, or_true, Finset.notMem_empty]
            · exfalso; exact (ih_prev.1 10).2 h10
          exact hz_prev _ (Finset.mem_union_left _ hm)
        have hv_lt_z : (chunk (p - 1) 11).maxBit < zStart (2 * p) := by
          rw [hprev_last.2]; simp only [Term.maxBit]; exact hzpm1
        have hzp_le : zStart p + 2 < zStart (2 * p) := by unfold zStart; omega
        generalize (chunk (p - 1) 10).maxBit = u at hu_lt_v hu_lt_z ⊢
        generalize (chunk (p - 1) 11).maxBit = v at hu_lt_v hv_lt_z ⊢
        rw [h0eq, h4eq, h1]
        refine ⟨fun i => ?_, fun i bit hbit hnot => ?_, ?_, fun _ h => by simp at h⟩
        · fin_cases i <;>
            simp only [step6, Term.fstBit, Term.maxBit, Term.wf, ne_eq, reduceCtorEq,
              not_false_eq_true, and_true] <;>
            omega
        · fin_cases i <;>
            simp only [step6, Term.fstBit, Term.maxBit, Term.isOne, Term.bits, Finset.mem_insert,
              Finset.mem_singleton] at hbit hnot <;>
            (try cases hnot) <;>
            (try rcases hbit with rfl | rfl) <;>
            omega
        · simp only [↓reduceIte, step6, Term.fstBit, Term.maxBit, Term.isOne, and_self]
      · have hcp : c = 2 * p + 1 := by omega
        rw [hcp]
        unfold ChunkStruct
        rw [stepChunk_odd hp4, isXU_odd (by omega : 2 ≤ p)]
        simp only [stepChunk]
        by_cases hxu : isXU p = true
        · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp_shape
          rcases hp_shape with ⟨h1, h2, h3, h5, h7, h9, h10, h11, hn0, hn4, hn6, hn8⟩
          rcases chunk_wf_bits_two (hp_wf 4).1 (hp_wf 4).2 hn4 with ⟨e, f, h4eq, hef, _⟩
          rcases chunk_wf_bits_two (hp_wf 6).1 (hp_wf 6).2 hn6 with ⟨fg0, g, h6eq, hfg0, _⟩
          rcases chunk_wf_bits_two (hp_wf 8).1 (hp_wf 8).2 hn8 with ⟨hbit', ibit, h8eq, hhi, _⟩
          have hflt : f < zStart p := hp_bound 4 f (by rw [h4eq]; simp only [Term.bits, Finset.mem_insert,
            Finset.mem_singleton, or_true]) hn4
          have hglt : g < zStart p := hp_bound 6 g (by rw [h6eq]; simp only [Term.bits, Finset.mem_insert,
            Finset.mem_singleton, or_true]) hn6
          have hilt : ibit < zStart p := hp_bound 8 ibit (by rw [h8eq]; simp only [Term.bits, Finset.mem_insert,
            Finset.mem_singleton, or_true]) hn8
          obtain ⟨hgi, hgh, hanc, hs1⟩ := hp_anc hp4 hxu
          rw [h6eq, h8eq] at hgi hgh
          simp only [Term.maxBit, Term.fstBit] at hgi hgh
          have hzp_lt : zStart p + 7 < zStart (2 * p + 1) := by unfold zStart; omega
          refine ⟨fun i => ?_, fun i bit hbit hnot => ?_, ?_, fun _ _ => ?_⟩
          · fin_cases i <;>
              simp only [h4eq, h5, h6eq, h7, h8eq, h9, Term.wf, Term.fstBit, Term.maxBit, ne_eq,
                reduceCtorEq, not_false_eq_true, and_true] <;>
              omega
          · fin_cases i <;>
              simp only [h4eq, h5, h6eq, h7, h8eq, h9, Term.isOne, Term.bits, Term.fstBit, Term.maxBit,
                Finset.mem_insert, Finset.mem_singleton] at hbit hnot <;>
              (try cases hnot) <;>
              (try rcases hbit with rfl | rfl) <;>
              omega
          · simp only [hzp_odd, Term.isOne, and_self]
          · simp only [Term.maxBit, Term.fstBit, h8eq, h9]
            refine ⟨by omega, by omega, ?_, ?_⟩
            · refine ⟨12 * p + 9, by omega, ?_⟩
              have hT : T0 (12 * p + 9) = chunk p 8 := by simpa using T0_chunk_eq p 8
              rw [hT, h8eq]
              simp only [Term.bits]
              exact Finset.pair_comm hbit' ibit
            · refine ⟨12 * p + 10, by omega, ?_⟩
              have hT : T0 (12 * p + 10) = chunk p 9 := by simpa using T0_chunk_eq p 9
              rw [hT, h9]
        · have hxuf : isXU p = false := Bool.eq_false_iff.mpr hxu
          simp only [hxuf, Bool.not_false, ↓reduceIte]
          simp only [hxuf, Bool.not_false, ↓reduceIte] at hp_shape
          rcases hp_shape with ⟨h1, h2, h3, h5, h7, h8, h9, h11, hn0, hn4, hn6, hn10⟩
          rcases chunk_wf_bits_two (hp_wf 4).1 (hp_wf 4).2 hn4 with ⟨e, f, h4eq, hef, _⟩
          rcases chunk_wf_bits_two (hp_wf 6).1 (hp_wf 6).2 hn6 with ⟨b2, c2, h6eq, hbc2, _⟩
          rcases chunk_wf_bits_two (hp_wf 10).1 (hp_wf 10).2 hn10 with ⟨e2, f2, h10eq, hef2, _⟩
          have hflt : f < zStart p := hp_bound 4 f (by rw [h4eq]; simp only [Term.bits, Finset.mem_insert,
            Finset.mem_singleton, or_true]) hn4
          have hc2lt : c2 < zStart p := hp_bound 6 c2 (by rw [h6eq]; simp only [Term.bits, Finset.mem_insert,
            Finset.mem_singleton, or_true]) hn6
          have hf2lt : f2 < zStart p := hp_bound 10 f2 (by rw [h10eq]; simp only [Term.bits, Finset.mem_insert,
            Finset.mem_singleton, or_true]) hn10
          have hzp_lt : zStart p + 7 < zStart (2 * p + 1) := by unfold zStart; omega
          refine ⟨fun i => ?_, fun i bit hbit hnot => ?_, ?_, fun _ h => by simp at h⟩
          · fin_cases i <;>
              simp only [step6, h4eq, h5, h6eq, h7, h10eq, Term.wf, Term.fstBit, Term.maxBit, ne_eq,
                reduceCtorEq, not_false_eq_true, and_true] <;>
              omega
          · fin_cases i <;>
              simp only [step6, h4eq, h5, h6eq, h7, h10eq, Term.isOne, Term.bits, Term.fstBit, Term.maxBit,
                Finset.mem_insert, Finset.mem_singleton] at hbit hnot <;>
              (try cases hnot) <;>
              (try rcases hbit with rfl | rfl) <;>
              omega
          · simp only [step6, hzp_odd, Term.isOne, and_self]

def windowIdx (t : ℕ) : Finset ℕ := Finset.Ico ((t + 1) / 2) t

def windowBits (t : ℕ) : Finset ℕ := (windowIdx t).biUnion (fun k => (T0 k).bits)

lemma windowIdx_zero : windowIdx 0 = ∅ := by simp [windowIdx]

lemma windowIdx_one : windowIdx 1 = ∅ := by simp [windowIdx]

lemma windowIdx_succ_odd {t : ℕ} (_ht : 0 < t) (_hodd : t % 2 = 1) :
    windowIdx (t + 1) = insert t (windowIdx t) := by
  ext x
  simp only [windowIdx, Finset.mem_insert, Finset.mem_Ico]
  omega

lemma windowIdx_succ_even {t : ℕ} (_ht : 0 < t) (_heven : t % 2 = 0) :
    windowIdx (t + 1) = (insert t (windowIdx t)).erase (t / 2) := by
  ext x
  simp only [windowIdx, Finset.mem_erase, Finset.mem_insert, Finset.mem_Ico]
  omega

lemma windowBits_succ_odd {t : ℕ} (ht : 0 < t) (hodd : t % 2 = 1) :
    windowBits (t + 1) = windowBits t ∪ (T0 t).bits := by
  unfold windowBits
  rw [windowIdx_succ_odd ht hodd, Finset.biUnion_insert, Finset.union_comm]

lemma windowBits_succ_even_union {t : ℕ} (ht : 0 < t) (heven : t % 2 = 0) :
    windowBits t ∪ (T0 t).bits = windowBits (t + 1) ∪ (T0 (t / 2)).bits := by
  ext b
  simp only [windowBits, Finset.mem_union, Finset.mem_biUnion, windowIdx, Finset.mem_Ico]
  constructor
  · rintro (⟨k, ⟨hk1, hk2⟩, hbk⟩ | hbt)
    · by_cases hk : k = t / 2
      · right; rwa [← hk]
      · left; exact ⟨k, ⟨by omega, by omega⟩, hbk⟩
    · left; exact ⟨t, ⟨by omega, by omega⟩, hbt⟩
  · rintro (⟨k, ⟨hk1, hk2⟩, hbk⟩ | hbh)
    · by_cases hkt : k = t
      · right; rwa [← hkt]
      · left; exact ⟨k, ⟨by omega, by omega⟩, hbk⟩
    · left; exact ⟨t / 2, ⟨by omega, by omega⟩, hbh⟩

private lemma disjoint_biUnion_left_iff {α β : Type*} [DecidableEq β] {s : Finset α}
    {f : α → Finset β} {u : Finset β} :
    Disjoint (s.biUnion f) u ↔ ∀ i ∈ s, Disjoint (f i) u := by
  simp only [Finset.disjoint_left, Finset.mem_biUnion]
  exact ⟨fun h i hi x hxi hxu => h ⟨i, hi, hxi⟩ hxu, fun h x ⟨i, hi, hxi⟩ hxu => h i hi hxi hxu⟩

private lemma disjoint_biUnion_right_iff {α β : Type*} [DecidableEq β] {u : Finset β}
    {s : Finset α} {f : α → Finset β} :
    Disjoint u (s.biUnion f) ↔ ∀ i ∈ s, Disjoint u (f i) := by
  rw [disjoint_comm, disjoint_biUnion_left_iff]
  exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

def nextState (t : ℕ) (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
  let z := st.1
  let F := st.2
  let z' := match T0 t with | .one _ => z + 1 | _ => z
  let F' := match T0 t with | .two x y => F \ {x, y} | _ => F
  let F'' := if 0 < t ∧ t % 2 = 0 then F' ∪ (T0 (t / 2)).bits else F'
  (z', F'')

def stateBefore : ℕ → ℕ × Finset ℕ
  | 0 => (0, ∅)
  | t + 1 => nextState t (stateBefore t)

structure InvUpTo (N : ℕ) : Prop where
  wf : ∀ k < N, (T0 k).wf
  bitsLt : ∀ k < N, ∀ b ∈ (T0 k).bits, b < (stateBefore N).1
  onesCover : ∀ e < (stateBefore N).1, ∃ k < N, T0 k = .one e
  oneValLt : ∀ s < N, ∀ y, T0 s = .one y → ∀ j < s, ∀ b ∈ (T0 j).bits, b < y
  windowPerp : ∀ k < N, ∀ s ∈ windowIdx k, Disjoint (T0 s).bits (T0 k).bits
  windowDisj : ∀ i ∈ windowIdx N, ∀ j ∈ windowIdx N, i ≠ j → Disjoint (T0 i).bits (T0 j).bits
  partUnion : windowBits N ∪ (stateBefore N).2 = Finset.range (stateBefore N).1
  partDisj : Disjoint (windowBits N) (stateBefore N).2
  least : ∀ k < N, IsLeast
    {m : ℕ | (∀ j < k, m ≠ (T0 j).val) ∧ ∀ j, (k + 1) / 2 ≤ j → j < k → m &&& (T0 j).val = 0}
    (T0 k).val

lemma InvUpTo_zero : InvUpTo 0 := by
  refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by simp [stateBefore] at h,
    fun _ h => by omega, fun _ h => by omega, fun i hi => by simp [windowIdx] at hi,
    ?_, ?_, fun _ h => by omega⟩
  · simp [windowBits, windowIdx, stateBefore]
  · simp [windowBits, windowIdx, stateBefore]

private lemma range_sdiff_windowBits {N : ℕ} (h : InvUpTo N) :
    Finset.range (stateBefore N).1 \ windowBits N = (stateBefore N).2 := by
  rw [← h.partUnion, Finset.union_sdiff_cancel_left h.partDisj]

private lemma windowBits_subset_range {N : ℕ} (h : InvUpTo N) :
    windowBits N ⊆ Finset.range (stateBefore N).1 := by
  rw [← h.partUnion]
  exact Finset.subset_union_left

private lemma stateBefore_F_subset_range {N : ℕ} (h : InvUpTo N) :
    (stateBefore N).2 ⊆ Finset.range (stateBefore N).1 := by
  rw [← h.partUnion]
  exact Finset.subset_union_right

lemma step_one {t : ℕ} (ih : InvUpTo t) (ht : 1 ≤ t)
    (hT : T0 t = .one (stateBefore t).1)
    (hF : ∀ B ⊆ (stateBefore t).2, toNat B < 2 ^ (stateBefore t).1 →
      ∃ j < t, (T0 j).val = toNat B) :
    InvUpTo (t + 1) := by
  set z := (stateBefore t).1 with hz_def
  set F := (stateBefore t).2 with hf_def
  have hTwf : (T0 t).wf := by rw [hT]; trivial
  have hTbits : (T0 t).bits = {z} := by rw [hT]; rfl
  have hz_not_w : z ∉ windowBits t := fun hmem => by
    have := Finset.mem_range.mp (windowBits_subset_range ih hmem)
    omega
  have hz_not_F : z ∉ F := fun hmem => by
    have := Finset.mem_range.mp (stateBefore_F_subset_range ih hmem)
    omega
  have hdisj_t_w : Disjoint (T0 t).bits (windowBits t) := by
    rw [hTbits, Finset.disjoint_singleton_left]
    exact hz_not_w
  have hwin_t_disj_t : ∀ i ∈ windowIdx t, Disjoint (T0 i).bits (T0 t).bits := by
    have hw := hdisj_t_w.symm
    unfold windowBits at hw
    exact disjoint_biUnion_left_iff.mp hw
  have hdisj_t_F : Disjoint (T0 t).bits F := by
    rw [hTbits, Finset.disjoint_singleton_left]
    exact hz_not_F
  have hz_next : (stateBefore (t + 1)).1 = z + 1 := by
    rw [stateBefore, nextState]; dsimp only; rw [hT]
  have hwf_next : ∀ k < t + 1, (T0 k).wf := fun k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkt
    · exact ih.wf k hlt
    · rw [hkt]; exact hTwf
  have hbitsLt_next : ∀ k < t + 1, ∀ b ∈ (T0 k).bits, b < (stateBefore (t + 1)).1 := by
    rw [hz_next]
    intro k hk b hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkt
    · exact lt_trans (ih.bitsLt k hlt b hb) (Nat.lt_succ_self z)
    · rw [hkt, hTbits, Finset.mem_singleton] at hb; omega
  have hones_next : ∀ e < (stateBefore (t + 1)).1, ∃ k < t + 1, T0 k = .one e := by
    rw [hz_next]
    intro e he
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | hez
    · rcases ih.onesCover e hlt with ⟨k, hk, hke⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, hke⟩
    · rw [hez]; exact ⟨t, Nat.lt_succ_self t, hT⟩
  have honeVal_next : ∀ s < t + 1, ∀ y, T0 s = .one y → ∀ j < s, ∀ b ∈ (T0 j).bits, b < y := by
    intro s hs y hsy j hj b hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | hst
    · exact ih.oneValLt s hlt y hsy j hj b hb
    · rw [hst] at hsy hj
      rw [hT] at hsy; injection hsy with hy; rw [← hy]
      exact ih.bitsLt j hj b hb
  have hperp_next : ∀ k < t + 1, ∀ s ∈ windowIdx k, Disjoint (T0 s).bits (T0 k).bits := by
    intro k hk s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkt
    · exact ih.windowPerp k hlt s hs
    · rw [hkt] at hs ⊢
      exact hwin_t_disj_t s hs
  have hpart_and_win :
      (∀ i ∈ windowIdx (t + 1), ∀ j ∈ windowIdx (t + 1), i ≠ j → Disjoint (T0 i).bits (T0 j).bits) ∧
      (windowBits (t + 1) ∪ (stateBefore (t + 1)).2 = Finset.range (stateBefore (t + 1)).1) ∧
      Disjoint (windowBits (t + 1)) (stateBefore (t + 1)).2 := by
    rw [hz_next]
    by_cases hodd : t % 2 = 1
    · have hF_next : (stateBefore (t + 1)).2 = F := by
        rw [stateBefore, nextState]; dsimp only; rw [hT, if_neg (by omega)]
      rw [hF_next, windowBits_succ_odd ht hodd]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi j hj hne
        rw [windowIdx_succ_odd ht hodd, Finset.mem_insert] at hi hj
        rcases hi with hit | hi <;> rcases hj with hjt | hj
        · exact False.elim (hne (by rw [hit, hjt]))
        · rw [hit]; exact (hwin_t_disj_t j hj).symm
        · rw [hjt]; exact hwin_t_disj_t i hi
        · exact ih.windowDisj i hi j hj hne
      · calc (windowBits t ∪ (T0 t).bits) ∪ F
            = (windowBits t ∪ F) ∪ (T0 t).bits := by ac_rfl
          _ = Finset.range z ∪ {z} := by rw [ih.partUnion, hTbits]
          _ = Finset.range (z + 1) := by
            rw [Finset.range_add_one, Finset.insert_eq, Finset.union_comm]
      · rw [Finset.disjoint_union_left]
        exact ⟨ih.partDisj, hdisj_t_F⟩
    · have heven : t % 2 = 0 := by omega
      have hF_next : (stateBefore (t + 1)).2 = F ∪ (T0 (t / 2)).bits := by
        rw [stateBefore, nextState]; dsimp only; rw [hT, if_pos ⟨ht, heven⟩]
      have hhalf_in : t / 2 ∈ windowIdx t := by
        simp only [windowIdx, Finset.mem_Ico]; omega
      have hdisj_half_F : Disjoint (T0 (t / 2)).bits F :=
        disjoint_biUnion_left_iff.mp ih.partDisj (t / 2) hhalf_in
      have hwin_sub : windowIdx (t + 1) ⊆ insert t (windowIdx t) := by
        rw [windowIdx_succ_even ht heven]
        exact Finset.erase_subset _ _
      have hdisj_win_next : ∀ i ∈ windowIdx (t + 1), ∀ j ∈ windowIdx (t + 1), i ≠ j →
          Disjoint (T0 i).bits (T0 j).bits := by
        intro i hi j hj hne
        have hi' := hwin_sub hi
        have hj' := hwin_sub hj
        rw [Finset.mem_insert] at hi' hj'
        rcases hi' with hit | hi' <;> rcases hj' with hjt | hj'
        · exact False.elim (hne (by rw [hit, hjt]))
        · rw [hit]; exact (hwin_t_disj_t j hj').symm
        · rw [hjt]; exact hwin_t_disj_t i hi'
        · exact ih.windowDisj i hi' j hj' hne
      have hdisj_wnext_half : Disjoint (windowBits (t + 1)) (T0 (t / 2)).bits := by
        unfold windowBits
        rw [disjoint_biUnion_left_iff]
        intro j hj
        have hj_not : j ≠ t / 2 := by
          rw [windowIdx_succ_even ht heven, Finset.mem_erase] at hj
          exact hj.1
        have hj' := hwin_sub hj
        rw [Finset.mem_insert] at hj'
        rcases hj' with hjt | hj'
        · rw [hjt]; exact (hwin_t_disj_t (t / 2) hhalf_in).symm
        · exact ih.windowDisj j hj' (t / 2) hhalf_in hj_not
      have hdisj_wnext_F : Disjoint (windowBits (t + 1)) F := by
        unfold windowBits
        rw [disjoint_biUnion_left_iff]
        intro j hj
        have hj' := hwin_sub hj
        rw [Finset.mem_insert] at hj'
        rcases hj' with hjt | hj'
        · rw [hjt]; exact hdisj_t_F
        · exact disjoint_biUnion_left_iff.mp ih.partDisj j hj'
      rw [hF_next]
      refine ⟨hdisj_win_next, ?_, Finset.disjoint_union_right.mpr ⟨hdisj_wnext_F, hdisj_wnext_half⟩⟩
      calc windowBits (t + 1) ∪ (F ∪ (T0 (t / 2)).bits)
          = (windowBits (t + 1) ∪ (T0 (t / 2)).bits) ∪ F := by ac_rfl
        _ = (windowBits t ∪ (T0 t).bits) ∪ F := by rw [windowBits_succ_even_union ht heven]
        _ = (windowBits t ∪ F) ∪ (T0 t).bits := by ac_rfl
        _ = Finset.range z ∪ {z} := by rw [ih.partUnion, hTbits]
        _ = Finset.range (z + 1) := by
          rw [Finset.range_add_one, Finset.insert_eq, Finset.union_comm]
  have hleast_next : ∀ k < t + 1, IsLeast
      {m : ℕ | (∀ j < k, m ≠ (T0 j).val) ∧ ∀ j, (k + 1) / 2 ≤ j → j < k → m &&& (T0 j).val = 0}
      (T0 k).val := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkt
    · exact ih.least k hlt
    · rw [hkt]
      have hval : (T0 t).val = 2 ^ z := by rw [hT, Term.val]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro j hj
        have h1 : (T0 j).val = toNat (T0 j).bits := (T0 j).val_eq_toNat (ih.wf j hj)
        have h2 : toNat (T0 j).bits < 2 ^ z := toNat_lt_two_pow (ih.bitsLt j hj)
        omega
      · intro j hj1 hj2
        have hwin : j ∈ windowIdx t := Finset.mem_Ico.mpr ⟨hj1, hj2⟩
        rw [hval, (T0 j).val_eq_toNat (ih.wf j hj2)]
        have h2z : 2 ^ z = toNat ({z} : Finset ℕ) := by simp [toNat]
        rw [h2z, toNat_land_eq_zero, Finset.disjoint_singleton_left]
        exact fun hmem => hz_not_w (Finset.mem_biUnion.mpr ⟨j, hwin, hmem⟩)
      · intro m ⟨hm_ne, hm_perp⟩
        by_contra hlt
        have hm_lt : m < 2 ^ z := by omega
        have hsub := subset_sdiff_of_window_land hm_lt ih.wf
          (Widx := windowIdx t) (fun j hj => (Finset.mem_Ico.mp hj).2)
          (fun j hj => hm_perp j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
        rcases hsub with ⟨B, hB_val, hB_sub⟩
        change B ⊆ Finset.range (stateBefore t).1 \ windowBits t at hB_sub
        rw [range_sdiff_windowBits ih] at hB_sub
        rcases hF B hB_sub (by rw [hB_val]; exact hm_lt) with ⟨j, hj, hj_val⟩
        exact hm_ne j hj (by rw [← hB_val, hj_val])
  exact ⟨hwf_next, hbitsLt_next, hones_next, honeVal_next, hperp_next,
    hpart_and_win.1, hpart_and_win.2.1, hpart_and_win.2.2, hleast_next⟩

lemma step_two {t : ℕ} (ih : InvUpTo t) (ht : 1 ≤ t) {x y : ℕ}
    (hT : T0 t = .two x y) (hxy : x < y)
    (hxF : x ∈ (stateBefore t).2) (hyF : y ∈ (stateBefore t).2)
    (hunused : ∀ j < t, (T0 j).val ≠ 2 ^ x + 2 ^ y)
    (hF : ∀ B ⊆ (stateBefore t).2, toNat B < 2 ^ x + 2 ^ y →
      ∃ j < t, (T0 j).val = toNat B) :
    InvUpTo (t + 1) := by
  set z := (stateBefore t).1 with hz_def
  set F := (stateBefore t).2 with hf_def
  have hTwf : (T0 t).wf := by rw [hT, Term.wf]; exact hxy
  have hTbits : (T0 t).bits = {x, y} := by rw [hT]; rfl
  have hy_lt_z : y < z := Finset.mem_range.mp (stateBefore_F_subset_range ih hyF)
  have hx_lt_z : x < z := lt_trans hxy hy_lt_z
  have hsub_F : {x, y} ⊆ F := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hxF
    · rw [Finset.mem_singleton.mp hb]; exact hyF
  have hdisj_t_w : Disjoint (T0 t).bits (windowBits t) := by
    rw [hTbits]
    exact Finset.disjoint_of_subset_left hsub_F ih.partDisj.symm
  have hwin_t_disj_t : ∀ i ∈ windowIdx t, Disjoint (T0 i).bits (T0 t).bits := by
    have hw := hdisj_t_w.symm
    unfold windowBits at hw
    exact disjoint_biUnion_left_iff.mp hw
  have hz_next : (stateBefore (t + 1)).1 = z := by
    rw [stateBefore, nextState]; dsimp only; rw [hT]
  have hwf_next : ∀ k < t + 1, (T0 k).wf := fun k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkt
    · exact ih.wf k hlt
    · rw [hkt]; exact hTwf
  have hbitsLt_next : ∀ k < t + 1, ∀ b ∈ (T0 k).bits, b < (stateBefore (t + 1)).1 := by
    rw [hz_next]
    intro k hk b hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkt
    · exact ih.bitsLt k hlt b hb
    · rw [hkt, hTbits] at hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hx_lt_z
      · rw [Finset.mem_singleton.mp hb]; exact hy_lt_z
  have hones_next : ∀ e < (stateBefore (t + 1)).1, ∃ k < t + 1, T0 k = .one e := by
    rw [hz_next]
    intro e he
    rcases ih.onesCover e he with ⟨k, hk, hke⟩
    exact ⟨k, Nat.lt_succ_of_lt hk, hke⟩
  have honeVal_next : ∀ s < t + 1, ∀ y', T0 s = .one y' → ∀ j < s, ∀ b ∈ (T0 j).bits, b < y' := by
    intro s hs y' hsy' j hj b hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | hst
    · exact ih.oneValLt s hlt y' hsy' j hj b hb
    · rw [hst, hT] at hsy'; cases hsy'
  have hperp_next : ∀ k < t + 1, ∀ s ∈ windowIdx k, Disjoint (T0 s).bits (T0 k).bits := by
    intro k hk s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkt
    · exact ih.windowPerp k hlt s hs
    · rw [hkt] at hs ⊢
      exact hwin_t_disj_t s hs
  have hFsdiff_union : (T0 t).bits ∪ (F \ {x, y}) = F := by
    rw [hTbits]; exact Finset.union_sdiff_of_subset hsub_F
  have hdisj_t_Fsdiff : Disjoint (T0 t).bits (F \ {x, y}) := by
    rw [hTbits, Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 ha
  have hpart_and_win :
      (∀ i ∈ windowIdx (t + 1), ∀ j ∈ windowIdx (t + 1), i ≠ j → Disjoint (T0 i).bits (T0 j).bits) ∧
      (windowBits (t + 1) ∪ (stateBefore (t + 1)).2 = Finset.range (stateBefore (t + 1)).1) ∧
      Disjoint (windowBits (t + 1)) (stateBefore (t + 1)).2 := by
    rw [hz_next]
    by_cases hodd : t % 2 = 1
    · have hF_next : (stateBefore (t + 1)).2 = F \ {x, y} := by
        rw [stateBefore, nextState]; dsimp only; rw [hT, if_neg (by omega)]
      rw [hF_next, windowBits_succ_odd ht hodd]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi j hj hne
        rw [windowIdx_succ_odd ht hodd, Finset.mem_insert] at hi hj
        rcases hi with hit | hi <;> rcases hj with hjt | hj
        · exact False.elim (hne (by rw [hit, hjt]))
        · rw [hit]; exact (hwin_t_disj_t j hj).symm
        · rw [hjt]; exact hwin_t_disj_t i hi
        · exact ih.windowDisj i hi j hj hne
      · calc (windowBits t ∪ (T0 t).bits) ∪ (F \ {x, y})
            = windowBits t ∪ ((T0 t).bits ∪ (F \ {x, y})) := by ac_rfl
          _ = windowBits t ∪ F := by rw [hFsdiff_union]
          _ = Finset.range z := ih.partUnion
      · rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset ih.partDisj, hdisj_t_Fsdiff⟩
    · have heven : t % 2 = 0 := by omega
      have hF_next : (stateBefore (t + 1)).2 = (F \ {x, y}) ∪ (T0 (t / 2)).bits := by
        rw [stateBefore, nextState]; dsimp only; rw [hT, if_pos ⟨ht, heven⟩]
      have hhalf_in : t / 2 ∈ windowIdx t := by
        simp only [windowIdx, Finset.mem_Ico]; omega
      have hdisj_half_F : Disjoint (T0 (t / 2)).bits (F \ {x, y}) :=
        Finset.disjoint_of_subset_right Finset.sdiff_subset
          (disjoint_biUnion_left_iff.mp ih.partDisj (t / 2) hhalf_in)
      have hwin_sub : windowIdx (t + 1) ⊆ insert t (windowIdx t) := by
        rw [windowIdx_succ_even ht heven]
        exact Finset.erase_subset _ _
      have hdisj_win_next : ∀ i ∈ windowIdx (t + 1), ∀ j ∈ windowIdx (t + 1), i ≠ j →
          Disjoint (T0 i).bits (T0 j).bits := by
        intro i hi j hj hne
        have hi' := hwin_sub hi
        have hj' := hwin_sub hj
        rw [Finset.mem_insert] at hi' hj'
        rcases hi' with hit | hi' <;> rcases hj' with hjt | hj'
        · exact False.elim (hne (by rw [hit, hjt]))
        · rw [hit]; exact (hwin_t_disj_t j hj').symm
        · rw [hjt]; exact hwin_t_disj_t i hi'
        · exact ih.windowDisj i hi' j hj' hne
      have hdisj_wnext_half : Disjoint (windowBits (t + 1)) (T0 (t / 2)).bits := by
        unfold windowBits
        rw [disjoint_biUnion_left_iff]
        intro j hj
        have hj_not : j ≠ t / 2 := by
          rw [windowIdx_succ_even ht heven, Finset.mem_erase] at hj
          exact hj.1
        have hj' := hwin_sub hj
        rw [Finset.mem_insert] at hj'
        rcases hj' with hjt | hj'
        · rw [hjt]; exact (hwin_t_disj_t (t / 2) hhalf_in).symm
        · exact ih.windowDisj j hj' (t / 2) hhalf_in hj_not
      have hdisj_wnext_F : Disjoint (windowBits (t + 1)) (F \ {x, y}) := by
        unfold windowBits
        rw [disjoint_biUnion_left_iff]
        intro j hj
        have hj' := hwin_sub hj
        rw [Finset.mem_insert] at hj'
        rcases hj' with hjt | hj'
        · rw [hjt]; exact hdisj_t_Fsdiff
        · exact Finset.disjoint_of_subset_right Finset.sdiff_subset
            (disjoint_biUnion_left_iff.mp ih.partDisj j hj')
      rw [hF_next]
      refine ⟨hdisj_win_next, ?_, Finset.disjoint_union_right.mpr ⟨hdisj_wnext_F, hdisj_wnext_half⟩⟩
      calc windowBits (t + 1) ∪ ((F \ {x, y}) ∪ (T0 (t / 2)).bits)
          = (windowBits (t + 1) ∪ (T0 (t / 2)).bits) ∪ (F \ {x, y}) := by ac_rfl
        _ = (windowBits t ∪ (T0 t).bits) ∪ (F \ {x, y}) := by rw [windowBits_succ_even_union ht heven]
        _ = windowBits t ∪ ((T0 t).bits ∪ (F \ {x, y})) := by ac_rfl
        _ = windowBits t ∪ F := by rw [hFsdiff_union]
        _ = Finset.range z := ih.partUnion
  have hleast_next : ∀ k < t + 1, IsLeast
      {m : ℕ | (∀ j < k, m ≠ (T0 j).val) ∧ ∀ j, (k + 1) / 2 ≤ j → j < k → m &&& (T0 j).val = 0}
      (T0 k).val := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkt
    · exact ih.least k hlt
    · rw [hkt]
      have hval : (T0 t).val = 2 ^ x + 2 ^ y := by rw [hT, Term.val]
      have hval_lt : (T0 t).val < 2 ^ z := by
        rw [(T0 t).val_eq_toNat hTwf]
        exact toNat_lt_two_pow (fun b hb => by
          rw [hTbits] at hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hx_lt_z
          · rw [Finset.mem_singleton.mp hb]; exact hy_lt_z)
      refine ⟨⟨fun j hj => hval ▸ (hunused j hj).symm, ?_⟩, ?_⟩
      · intro j hj1 hj2
        have hwin : j ∈ windowIdx t := Finset.mem_Ico.mpr ⟨hj1, hj2⟩
        rw [(T0 t).val_eq_toNat hTwf, (T0 j).val_eq_toNat (ih.wf j hj2), toNat_land_eq_zero]
        exact (hwin_t_disj_t j hwin).symm
      · intro m ⟨hm_ne, hm_perp⟩
        by_contra hlt
        have hm_lt : m < 2 ^ x + 2 ^ y := by omega
        have hm_lt_z : m < 2 ^ z := by omega
        have hsub := subset_sdiff_of_window_land hm_lt_z ih.wf
          (Widx := windowIdx t) (fun j hj => (Finset.mem_Ico.mp hj).2)
          (fun j hj => hm_perp j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
        rcases hsub with ⟨B, hB_val, hB_sub⟩
        change B ⊆ Finset.range (stateBefore t).1 \ windowBits t at hB_sub
        rw [range_sdiff_windowBits ih] at hB_sub
        rcases hF B hB_sub (by rw [hB_val]; exact hm_lt) with ⟨j, hj, hj_val⟩
        exact hm_ne j hj (by rw [← hB_val, hj_val])
  exact ⟨hwf_next, hbitsLt_next, hones_next, honeVal_next, hperp_next,
    hpart_and_win.1, hpart_and_win.2.1, hpart_and_win.2.2, hleast_next⟩

def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: t => if x < a then x :: a :: t else if x = a then a :: t else a :: insertSorted x t

lemma toFinset_insertSorted (x : ℕ) (l : List ℕ) :
    (insertSorted x l).toFinset = insert x l.toFinset := by
  induction l with
  | nil => simp [insertSorted]
  | cons a t ih =>
    unfold insertSorted
    split_ifs with h1 h2
    · simp
    · subst h2; ext y; simp only [List.mem_toFinset, List.mem_cons, Finset.mem_insert]; tauto
    · rw [List.toFinset_cons, ih, List.toFinset_cons]
      exact (Finset.insert_comm x a t.toFinset).symm

lemma toFinset_foldl_insertSorted (L init : List ℕ) :
    (L.foldl (fun acc x => insertSorted x acc) init).toFinset = init.toFinset ∪ L.toFinset := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, toFinset_insertSorted, List.toFinset_cons]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

lemma exists_sublist_toFinset (L : List ℕ) :
    ∀ B : Finset ℕ, B ⊆ L.toFinset → ∃ B_L ∈ L.sublists, B_L.toFinset = B := by
  induction L with
  | nil =>
    intro B hB
    simp only [List.toFinset_nil, Finset.subset_empty] at hB
    subst hB
    exact ⟨[], by simp, rfl⟩
  | cons a t ih =>
    intro B hB
    have hsub : B.erase a ⊆ t.toFinset := by
      intro y hy
      rw [Finset.mem_erase] at hy
      have := List.mem_toFinset.mp (hB hy.2)
      rw [List.mem_cons] at this
      exact List.mem_toFinset.mpr (this.resolve_left hy.1)
    rcases ih (B.erase a) hsub with ⟨B'_L, hB'_mem, hB'_fin⟩
    by_cases ha : a ∈ B
    · refine ⟨a :: B'_L, ?_, ?_⟩
      · exact List.mem_sublists.mpr (List.Sublist.cons_cons a (List.mem_sublists.mp hB'_mem))
      · rw [List.toFinset_cons, hB'_fin, Finset.insert_erase ha]
    · refine ⟨B'_L, ?_, ?_⟩
      · exact List.mem_sublists.mpr (List.Sublist.cons a (List.mem_sublists.mp hB'_mem))
      · rw [hB'_fin, Finset.erase_eq_self.mpr ha]

def bitsListLt (B1 B2 : List ℕ) : Bool :=
  let d1 := B1.filter (fun x => !B2.contains x)
  let d2 := B2.filter (fun x => !B1.contains x)
  match d2.isEmpty with
  | true => false
  | false =>
    let m2 := d2.foldr max 0
    d1.all (fun x => x < m2)

private lemma le_foldr_max {l : List ℕ} {y : ℕ} (hy : y ∈ l) : y ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hy
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hy with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private lemma foldr_max_le {l : List ℕ} {m : ℕ} (hl : ∀ y ∈ l, y ≤ m) : l.foldr max 0 ≤ m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (hl a List.mem_cons_self) (ih (fun y hy => hl y (List.mem_cons_of_mem a hy)))

lemma bitsListLt_of_toNat_lt {B1 B2 : List ℕ}
    (hlt : toNat B1.toFinset < toNat B2.toFinset) :
    bitsListLt B1 B2 = true := by
  classical
  set S1 := B1.toFinset
  set S2 := B2.toFinset
  have hne : S1 ≠ S2 := fun h => by rw [h] at hlt; omega
  have hne2 : (S2 \ S1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle : toNat S2 ≤ toNat S1 := Finset.sum_le_sum_of_subset hemp
    omega
  set m := (S2 \ S1).max' hne2
  have hm_mem : m ∈ S2 \ S1 := Finset.max'_mem _ _
  have hm_lt : ∀ x ∈ S1 \ S2, x < m := by
    intro x hx
    by_contra hge
    have hm_lt_x : m < x := lt_of_le_of_ne (not_lt.mp hge) (fun heq => by
      subst heq
      rw [Finset.mem_sdiff] at hx hm_mem
      exact hm_mem.2 hx.1)
    have hle1 : toNat (S1 ∩ S2) + 2 ^ x ≤ toNat S1 := by
      have hx1 : x ∈ S1 \ S2 := hx
      have hx_in : x ∈ S1 := (Finset.mem_sdiff.mp hx1).1
      have hdisj : Disjoint (S1 ∩ S2) {x} := by
        rw [Finset.disjoint_singleton_right]
        exact fun h => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp h).2
      have hsub : (S1 ∩ S2) ∪ {x} ⊆ S1 := by
        intro y hy
        rcases Finset.mem_union.mp hy with h | h
        · exact (Finset.mem_inter.mp h).1
        · rw [Finset.mem_singleton.mp h]; exact hx_in
      have hu : toNat ((S1 ∩ S2) ∪ {x}) = toNat (S1 ∩ S2) + toNat {x} :=
        Finset.sum_union hdisj
      have hs : toNat ({x} : Finset ℕ) = 2 ^ x := by simp [toNat]
      calc toNat (S1 ∩ S2) + 2 ^ x
          = toNat ((S1 ∩ S2) ∪ {x}) := by rw [hu, hs]
        _ ≤ toNat S1 := Finset.sum_le_sum_of_subset hsub
    have hlt2 : toNat S2 < toNat (S1 ∩ S2) + 2 ^ x := by
      have hsplit : S2 = (S1 ∩ S2) ∪ (S2 \ S1) := by
        ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (S1 ∩ S2) (S2 \ S1) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_inter.mp hy1).1
      have hsdiff_lt : toNat (S2 \ S1) < 2 ^ x := by
        apply toNat_lt_two_pow
        intro y hy
        have hle : y ≤ m := Finset.le_max' _ _ hy
        omega
      calc toNat S2 = toNat (S1 ∩ S2) + toNat (S2 \ S1) := by
            conv_lhs => rw [hsplit]
            exact Finset.sum_union hdisj
        _ < toNat (S1 ∩ S2) + 2 ^ x := by omega
    omega
  let d1 := B1.filter (fun x => !B2.contains x)
  let d2 := B2.filter (fun x => !B1.contains x)
  have hd2_mem : ∀ y, y ∈ d2 ↔ y ∈ S2 \ S1 := by
    intro y; simp [d2, S1, S2, Finset.mem_sdiff]
  have hd1_mem : ∀ y, y ∈ d1 ↔ y ∈ S1 \ S2 := by
    intro y; simp [d1, S1, S2, Finset.mem_sdiff]
  have hd2_ne : d2.isEmpty = false := by
    cases hd2 : d2 with
    | nil =>
      rcases hne2 with ⟨y, hy⟩
      have := (hd2_mem y).mpr hy
      rw [hd2] at this; simp at this
    | cons _ _ => rfl
  have hfold_eq : d2.foldr max 0 = m :=
    le_antisymm
      (foldr_max_le (fun y hy => Finset.le_max' _ _ ((hd2_mem y).mp hy)))
      (le_foldr_max ((hd2_mem m).mpr hm_mem))
  change (match d2.isEmpty with | true => false | false => d1.all (fun x => decide (x < d2.foldr max 0))) = true
  rw [hd2_ne]
  dsimp only
  rw [hfold_eq, List.all_eq_true]
  intro x hx
  simp only [decide_eq_true_eq]
  exact hm_lt x ((hd1_mem x).mp hx)

def nextBaseL (n : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  let t := baseTerms.getD n .zero
  let z := st.1
  let F := st.2
  let z' := match t with | .one _ => z + 1 | _ => z
  let F' := match t with | .two x y => F.filter (fun b => b != x && b != y) | _ => F
  let F'' :=
    if 0 < n ∧ n % 2 = 0 then
      (baseTerms.getD (n / 2) .zero).bitsList.foldl (fun acc x => insertSorted x acc) F'
    else F'
  (z', F'')

def checkBaseAux : ℕ → ℕ × List ℕ → List (List ℕ) → Bool
  | 0, st, _ => decide (st.1 = 66 ∧ st.2 = [32, 33])
  | k + 1, st, prev =>
    let n := 97 - (k + 1)
    let t := baseTerms.getD n .zero
    let z := st.1
    let F := st.2
    let tOk := match t with
      | .zero => decide (n = 0)
      | .one e => decide (0 < n ∧ e = z)
      | .two x y => decide (0 < n ∧ n % 2 = 1 ∧ x < y ∧ x ∈ F ∧ y ∈ F ∧ y < z)
    let evenOk := if 0 < n ∧ n % 2 = 0 then match t with | .one _ => true | _ => false else true
    let unusedOk := if 0 < n then !prev.contains t.bitsList else true
    let minOk :=
      if 0 < n then
        F.sublists.all (fun B => !bitsListLt B t.bitsList || prev.contains B)
      else true
    tOk && evenOk && unusedOk && minOk &&
      checkBaseAux k (nextBaseL n st) (prev ++ [t.bitsList])

lemma checkAllBase_ok : checkBaseAux 97 (0, []) [] = true := by decide

lemma checkBaseAux_sound : ∀ (k n : ℕ) (st : ℕ × List ℕ) (prev : List (List ℕ)),
    n + k = 97 →
    st.1 = (stateBefore n).1 →
    st.2.toFinset = (stateBefore n).2 →
    prev = (List.range n).map (fun j => (T0 j).bitsList) →
    checkBaseAux k st prev = true →
    InvUpTo n →
    InvUpTo 97 ∧ stateBefore 97 = (66, {32, 33})
  | 0, n, st, prev, hnk, hst1, hst2, _, hchk, ih => by
    have hn : n = 97 := by omega
    subst hn
    simp only [checkBaseAux, decide_eq_true_eq] at hchk
    refine ⟨ih, ?_⟩
    ext1
    · rw [← hst1, hchk.1]
    · rw [← hst2, hchk.2]; simp
  | k + 1, n, st, prev, hnk, hst1, hst2, hprev, hchk, ih => by
    have hn_lt : n < 97 := by omega
    have hidx : 97 - (k + 1) = n := by omega
    have hTn : T0 n = baseTerms.getD n .zero := T0_base (by omega)
    simp only [checkBaseAux, hidx, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨htOk, _⟩, hunused⟩, hmin⟩, hrec⟩
    have hnext_st : (nextBaseL n st).1 = (stateBefore (n + 1)).1 ∧
        (nextBaseL n st).2.toFinset = (stateBefore (n + 1)).2 := by
      simp only [nextBaseL, stateBefore, nextState, hTn]
      have hhalf_eq : baseTerms.getD (n / 2) .zero = T0 (n / 2) := (T0_base (by omega)).symm
      refine ⟨?_, ?_⟩
      · cases baseTerms.getD n .zero <;> simp [hst1]
      · have hF' : (match baseTerms.getD n .zero with
            | .two x y => st.2.filter (fun b => b != x && b != y)
            | _ => st.2).toFinset =
            match baseTerms.getD n .zero with
            | .two x y => (stateBefore n).2 \ {x, y}
            | _ => (stateBefore n).2 := by
          cases baseTerms.getD n .zero with
          | zero => exact hst2
          | one _ => exact hst2
          | two x y =>
            ext b
            simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, Bool.and_eq_true,
              Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            rw [← List.mem_toFinset, hst2]
        split_ifs with hev
        · rw [toFinset_foldl_insertSorted, hF', hhalf_eq, Term.bits_eq_toFinset]
        · exact hF'
    have hnext_prev : prev ++ [(baseTerms.getD n .zero).bitsList] =
        (List.range (n + 1)).map (fun j => (T0 j).bitsList) := by
      rw [hprev, List.range_succ, List.map_append, List.map_singleton, ← hTn]
    have ih_next : InvUpTo (n + 1) := by
      by_cases hn0 : n = 0
      · subst hn0
        have hT0 : T0 0 = .zero := by rw [hTn]; rfl
        have hst_1 : (stateBefore 1).1 = 0 := by simp [stateBefore, nextState, hT0]
        have hst_2 : (stateBefore 1).2 = ∅ := by simp [stateBefore, nextState, hT0]
        refine ⟨fun m hm => ?_, fun m hm b hb => ?_, fun e he => ?_, fun s hs => ?_,
          fun m hm s hs => ?_, fun i hi => ?_, ?_, ?_, fun m hm => ?_⟩
        · have : m = 0 := by omega
          subst this; rw [hT0]; trivial
        · have : m = 0 := by omega
          subst this; rw [hT0] at hb; simp [Term.bits] at hb
        · rw [hst_1] at he; omega
        · have : s = 0 := by omega
          subst this; intro y hy j hj; omega
        · have : m = 0 := by omega
          subst this; simp [windowIdx] at hs
        · simp [windowIdx] at hi
        · rw [hst_1, hst_2]; simp [windowBits, windowIdx]
        · rw [hst_2]; simp
        · have : m = 0 := by omega
          subst this; rw [hT0]
          refine ⟨⟨fun j hj => by omega, fun j hj1 hj2 => by omega⟩, fun x _ => Nat.zero_le x⟩
      · have hn_pos : 0 < n := by omega
        have hmin' : ∀ B_L ∈ st.2.sublists,
            bitsListLt B_L (T0 n).bitsList = true → B_L ∈ prev := by
          rw [if_pos hn_pos] at hmin
          intro B_L hBL hlt
          rw [hTn] at hlt
          have := (List.all_eq_true.mp hmin) B_L hBL
          simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_true_eq] at this
          rcases this with h | h
          · rw [hlt] at h; cases h
          · exact h
        have hF_helper : ∀ B ⊆ (stateBefore n).2, toNat B < (T0 n).val →
            ∃ j < n, (T0 j).val = toNat B := by
          intro B hB hBlt
          rw [← hst2] at hB
          rcases exists_sublist_toFinset st.2 B hB with ⟨B_L, hBL_mem, hBL_fin⟩
          have hwf_n : (T0 n).wf := by
            rw [← hTn] at htOk
            cases hTn_eq : T0 n with
            | zero => simp [hTn_eq] at htOk; omega
            | one _ => trivial
            | two x y => simp [hTn_eq] at htOk; exact htOk.2.2.1
          have hlt_list : bitsListLt B_L (T0 n).bitsList = true := by
            apply bitsListLt_of_toNat_lt
            rw [hBL_fin, ← Term.bits_eq_toFinset, ← Term.val_eq_toNat hwf_n]
            exact hBlt
          have hBL_prev := hmin' B_L hBL_mem hlt_list
          rw [hprev, List.mem_map] at hBL_prev
          rcases hBL_prev with ⟨j, hj, hj_eq⟩
          rw [List.mem_range] at hj
          refine ⟨j, hj, ?_⟩
          rw [(T0 j).val_eq_toNat (ih.wf j hj), Term.bits_eq_toFinset, hj_eq, hBL_fin]
        cases hTn_eq : T0 n with
        | zero =>
          rw [← hTn, hTn_eq] at htOk
          simp at htOk
          omega
        | one e =>
          rw [← hTn, hTn_eq] at htOk
          simp only [decide_eq_true_eq] at htOk
          have he_eq : e = (stateBefore n).1 := by rw [← hst1]; exact htOk.2
          subst he_eq
          apply step_one ih hn_pos hTn_eq
          intro B hB hBlt
          apply hF_helper B hB
          rw [hTn_eq, Term.val]; exact hBlt
        | two x y =>
          rw [← hTn, hTn_eq] at htOk hunused
          simp only [decide_eq_true_eq] at htOk
          rw [if_pos hn_pos] at hunused
          simp only [Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at hunused
          have hxy : x < y := htOk.2.2.1
          have hxF : x ∈ (stateBefore n).2 := by rw [← hst2, List.mem_toFinset]; exact htOk.2.2.2.1
          have hyF : y ∈ (stateBefore n).2 := by rw [← hst2, List.mem_toFinset]; exact htOk.2.2.2.2.1
          have hunused_val : ∀ j < n, (T0 j).val ≠ 2 ^ x + 2 ^ y := by
            intro j hj heq
            have hbits : (T0 j).bits = {x, y} := by
              have h1 := (T0 j).val_eq_toNat (ih.wf j hj)
              have h2 : 2 ^ x + 2 ^ y = toNat ({x, y} : Finset ℕ) := by
                simp only [toNat, Finset.sum_pair (Nat.ne_of_lt hxy)]
              exact toNat_inj.mp (by rw [← h1, heq, h2])
            cases hTj : T0 j with
            | zero =>
              rw [hTj, Term.bits] at hbits
              have hx_mem : x ∈ (∅ : Finset ℕ) := by rw [hbits]; simp
              exact False.elim (Finset.notMem_empty x hx_mem)
            | one e =>
              rw [hTj, Term.bits] at hbits
              have hx_eq : x ∈ ({e} : Finset ℕ) := by rw [hbits]; simp
              have hy_eq : y ∈ ({e} : Finset ℕ) := by rw [hbits]; simp
              rw [Finset.mem_singleton] at hx_eq hy_eq
              omega
            | two a b =>
              have hwfj := ih.wf j hj
              rw [hTj, Term.wf] at hwfj
              rw [hTj, Term.bits] at hbits
              have ha : a ∈ ({x, y} : Finset ℕ) := by rw [← hbits]; simp
              have hb : b ∈ ({x, y} : Finset ℕ) := by rw [← hbits]; simp
              have hx : x ∈ ({a, b} : Finset ℕ) := by rw [hbits]; simp
              have hy : y ∈ ({a, b} : Finset ℕ) := by rw [hbits]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hx hy
              have hab : a = x ∧ b = y := by omega
              apply hunused
              rw [hprev, List.mem_map]
              refine ⟨j, List.mem_range.mpr hj, ?_⟩
              rw [hTj, Term.bitsList, Term.bitsList, hab.1, hab.2]
          apply step_two ih hn_pos hTn_eq hxy hxF hyF hunused_val
          intro B hB hBlt
          apply hF_helper B hB
          rw [hTn_eq, Term.val]; exact hBlt
    exact checkBaseAux_sound k (n + 1) (nextBaseL n st)
      (prev ++ [(baseTerms.getD n .zero).bitsList]) (by omega)
      hnext_st.1 hnext_st.2 hnext_prev hrec ih_next

lemma inv_base_97 : InvUpTo 97 :=
  (checkBaseAux_sound 97 0 (0, []) [] rfl rfl (by simp [stateBefore]) rfl checkAllBase_ok InvUpTo_zero).1

lemma stateBefore_97 : stateBefore 97 = (66, {32, 33}) :=
  (checkBaseAux_sound 97 0 (0, []) [] rfl rfl (by simp [stateBefore]) rfl checkAllBase_ok InvUpTo_zero).2

private lemma two_of_not_isOne {t : Term} (hwf : t.wf) (hne : t ≠ .zero) (hno : t.isOne = false) :
    ∃ a b, t = .two a b ∧ a < b := by
  cases t with
  | zero => exact False.elim (hne rfl)
  | one _ => simp [Term.isOne] at hno
  | two a b => exact ⟨a, b, rfl, hwf⟩

private lemma toNat_pair_eq {a b : ℕ} (hne : a ≠ b) :
    toNat ({a, b} : Finset ℕ) = 2 ^ a + 2 ^ b := by
  simp only [toNat, Finset.sum_pair hne]

private lemma toNat_triple_eq {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    toNat ({a, b, c} : Finset ℕ) = 2 ^ a + 2 ^ b + 2 ^ c := by
  have ha : a ∉ ({b, c} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hac⟩
  rw [toNat, Finset.sum_insert ha, Finset.sum_pair hbc, add_assoc]

private lemma used_of_sub_empty {t : ℕ} (ht : 0 < t) {F : Finset ℕ} (hF : F = ∅) :
    ∀ B ⊆ F, ∀ lim : ℕ, toNat B < lim → ∃ j < t, (T0 j).val = toNat B := by
  intro B hB _ _
  rw [hF, Finset.subset_empty] at hB
  subst hB
  refine ⟨0, ht, ?_⟩
  rw [T0_base (by omega)]; rfl

private lemma used_of_sub_singleton {t a : ℕ} (inv : InvUpTo t) (ht : 0 < t)
    (ha : a < (stateBefore t).1) {F : Finset ℕ} (hF : F ⊆ {a}) :
    ∀ B ⊆ F, ∀ lim : ℕ, toNat B < lim → ∃ j < t, (T0 j).val = toNat B := by
  intro B hB _ _
  have hBa : B ⊆ {a} := Finset.Subset.trans hB hF
  by_cases ham : a ∈ B
  · have hBeq : B = {a} := by
      ext q; simp only [Finset.mem_singleton]
      exact ⟨fun hq => Finset.mem_singleton.mp (hBa hq), fun hq => hq ▸ ham⟩
    subst hBeq
    rcases inv.onesCover a ha with ⟨j, hj, hj_eq⟩
    refine ⟨j, hj, ?_⟩
    rw [hj_eq, Term.val, toNat, Finset.sum_singleton]
  · have hBemp : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have hqa := Finset.mem_singleton.mp (hBa hq)
      rw [hqa] at hq; exact ham hq
    subst hBemp
    refine ⟨0, ht, ?_⟩
    rw [T0_base (by omega)]; rfl

private lemma used_of_sub_pair_lt {t x y : ℕ} (inv : InvUpTo t) (ht : 0 < t)
    (hxy : x < y) (hy : y < (stateBefore t).1) {F : Finset ℕ} (hF : F ⊆ {x, y}) :
    ∀ B ⊆ F, toNat B < 2 ^ x + 2 ^ y → ∃ j < t, (T0 j).val = toNat B := by
  intro B hB hBlt
  have hBxy : B ⊆ {x, y} := Finset.Subset.trans hB hF
  by_cases hxm : x ∈ B <;> by_cases hym : y ∈ B
  · have hBeq : B = {x, y} := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hq => Finset.mem_insert.mp (hBxy hq) |>.imp id Finset.mem_singleton.mp,
        fun hq => by rcases hq with rfl | rfl <;> assumption⟩
    rw [hBeq, toNat_pair_eq (Nat.ne_of_lt hxy)] at hBlt
    omega
  · have hBx : B ⊆ {x} := fun q hq => by
      rcases Finset.mem_insert.mp (hBxy hq) with hqx | hq'
      · exact Finset.mem_singleton.mpr hqx
      · rw [Finset.mem_singleton.mp hq'] at hq; exact False.elim (hym hq)
    exact used_of_sub_singleton inv ht (lt_trans hxy hy) hBx B (Finset.Subset.refl B) _ hBlt
  · have hBy : B ⊆ {y} := fun q hq => by
      rcases Finset.mem_insert.mp (hBxy hq) with hqx | hq'
      · rw [hqx] at hq; exact False.elim (hxm hq)
      · exact hq'
    exact used_of_sub_singleton inv ht hy hBy B (Finset.Subset.refl B) _ hBlt
  · have hBemp : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rcases Finset.mem_insert.mp (hBxy hq) with hqx | hq'
      · rw [hqx] at hq; exact hxm hq
      · rw [Finset.mem_singleton.mp hq'] at hq; exact hym hq
    exact used_of_sub_empty ht hBemp B (Finset.Subset.refl B) _ hBlt

private lemma used_of_sub_pair_used {t a b j0 : ℕ} (inv : InvUpTo t) (ht : 0 < t)
    (hab : a < b) (hb : b < (stateBefore t).1) (hj0 : j0 < t) (hTj0 : T0 j0 = .two a b)
    {F : Finset ℕ} (hF : F ⊆ {a, b}) :
    ∀ B ⊆ F, ∀ lim : ℕ, toNat B < lim → ∃ j < t, (T0 j).val = toNat B := by
  intro B hB _ _
  have hBab : B ⊆ {a, b} := Finset.Subset.trans hB hF
  by_cases ham : a ∈ B <;> by_cases hbm : b ∈ B
  · have hBeq : B = {a, b} := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hq => Finset.mem_insert.mp (hBab hq) |>.imp id Finset.mem_singleton.mp,
        fun hq => by rcases hq with rfl | rfl <;> assumption⟩
    rw [hBeq]
    refine ⟨j0, hj0, ?_⟩
    rw [hTj0, Term.val, toNat_pair_eq (Nat.ne_of_lt hab)]
  · have hBa : B ⊆ {a} := fun q hq => by
      rcases Finset.mem_insert.mp (hBab hq) with hqa | hq'
      · exact Finset.mem_singleton.mpr hqa
      · rw [Finset.mem_singleton.mp hq'] at hq; exact False.elim (hbm hq)
    exact used_of_sub_singleton inv ht (lt_trans hab hb) hBa B (Finset.Subset.refl B) (toNat B + 1)
      (Nat.lt_succ_self _)
  · have hBb : B ⊆ {b} := fun q hq => by
      rcases Finset.mem_insert.mp (hBab hq) with hqa | hq'
      · rw [hqa] at hq; exact False.elim (ham hq)
      · exact hq'
    exact used_of_sub_singleton inv ht hb hBb B (Finset.Subset.refl B) (toNat B + 1)
      (Nat.lt_succ_self _)
  · have hBemp : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rcases Finset.mem_insert.mp (hBab hq) with hqa | hq'
      · rw [hqa] at hq; exact ham hq
      · rw [Finset.mem_singleton.mp hq'] at hq; exact hbm hq
    exact used_of_sub_empty ht hBemp B (Finset.Subset.refl B) (toNat B + 1) (Nat.lt_succ_self _)

private lemma used_of_sub_triple_mid {t x w y j0 : ℕ} (inv : InvUpTo t) (ht : 0 < t)
    (hxw : x < w) (hwy : w < y) (hy : y < (stateBefore t).1)
    (hj0 : j0 < t) (hTj0 : T0 j0 = .two x w) {F : Finset ℕ} (hF : F ⊆ {x, w, y}) :
    ∀ B ⊆ F, toNat B < 2 ^ x + 2 ^ y → ∃ j < t, (T0 j).val = toNat B := by
  intro B hB hBlt
  have hB3 : B ⊆ {x, w, y} := Finset.Subset.trans hB hF
  by_cases hym : y ∈ B
  · have hnot_x : x ∉ B := fun hxm => by
      have hsub : {x, y} ⊆ B := fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hxm
        · rw [Finset.mem_singleton.mp hq']; exact hym
      have hle : toNat ({x, y} : Finset ℕ) ≤ toNat B := Finset.sum_le_sum_of_subset hsub
      rw [toNat_pair_eq (by omega)] at hle
      omega
    have hnot_w : w ∉ B := fun hwm => by
      have hsub : {w, y} ⊆ B := fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hwm
        · rw [Finset.mem_singleton.mp hq']; exact hym
      have hle : toNat ({w, y} : Finset ℕ) ≤ toNat B := Finset.sum_le_sum_of_subset hsub
      rw [toNat_pair_eq (by omega)] at hle
      have hpow : 2 ^ x < 2 ^ w := Nat.pow_lt_pow_right (by decide) hxw
      omega
    have hBy : B ⊆ {y} := fun q hq => by
      have := hB3 hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hqx | hqw | hqy
      · rw [hqx] at hq; exact False.elim (hnot_x hq)
      · rw [hqw] at hq; exact False.elim (hnot_w hq)
      · exact Finset.mem_singleton.mpr hqy
    exact used_of_sub_singleton inv ht hy hBy B (Finset.Subset.refl B) _ hBlt
  · have hBxw : B ⊆ {x, w} := fun q hq => by
      have := hB3 hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with hqx | hqw | hqy
      · exact Or.inl hqx
      · exact Or.inr hqw
      · rw [hqy] at hq; exact False.elim (hym hq)
    exact used_of_sub_pair_used inv ht hxw (lt_trans hwy hy) hj0 hTj0 hBxw B (Finset.Subset.refl B) _ hBlt

private lemma used_of_sub_triple_both {t h k l j1 j2 : ℕ} (inv : InvUpTo t) (ht : 0 < t)
    (hhl : h < l) (hkl : k < l) (hhk : h ≠ k) (hl : l < (stateBefore t).1)
    (hj1 : j1 < t) (hbits1 : (T0 j1).bits = {h, k})
    (hj2 : j2 < t) (hTj2 : T0 j2 = .two k l)
    {F : Finset ℕ} (hF : F ⊆ {h, k, l}) :
    ∀ B ⊆ F, toNat B < 2 ^ h + 2 ^ l → ∃ j < t, (T0 j).val = toNat B := by
  intro B hB hBlt
  have hB3 : B ⊆ {h, k, l} := Finset.Subset.trans hB hF
  by_cases hhm : h ∈ B <;> by_cases hkm : k ∈ B <;> by_cases hlm : l ∈ B
  · have hsub : {h, l, k} ⊆ B := fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hle : toNat ({h, l, k} : Finset ℕ) ≤ toNat B := Finset.sum_le_sum_of_subset hsub
    rw [toNat_triple_eq (by omega) hhk (by omega)] at hle
    have hpos : 0 < 2 ^ k := by positivity
    omega
  · have hBeq : B = {h, k} := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hq
        rcases Finset.mem_insert.mp (hB3 hq) with hqh | hq'
        · exact Or.inl hqh
        · rcases Finset.mem_insert.mp hq' with hqk | hql
          · exact Or.inr hqk
          · rw [Finset.mem_singleton.mp hql] at hq; exact False.elim (hlm hq)
      · rintro (rfl | rfl) <;> assumption
    rw [hBeq]
    refine ⟨j1, hj1, ?_⟩
    rw [(T0 j1).val_eq_toNat (inv.wf j1 hj1), hbits1]
  · have hsub : {h, l} ⊆ B := fun q hq => by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hhm
      · rw [Finset.mem_singleton.mp hq']; exact hlm
    have hle : toNat ({h, l} : Finset ℕ) ≤ toNat B := Finset.sum_le_sum_of_subset hsub
    rw [toNat_pair_eq (by omega)] at hle
    omega
  · have hBh : B ⊆ {h} := fun q hq => by
      have := hB3 hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hqh | hqk | hql
      · exact Finset.mem_singleton.mpr hqh
      · rw [hqk] at hq; exact False.elim (hkm hq)
      · rw [hql] at hq; exact False.elim (hlm hq)
    exact used_of_sub_singleton inv ht (lt_trans hhl hl) hBh B (Finset.Subset.refl B) _ hBlt
  · have hBkl : B ⊆ {k, l} := fun q hq => by
      have := hB3 hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with hqh | hqk | hql
      · rw [hqh] at hq; exact False.elim (hhm hq)
      · exact Or.inl hqk
      · exact Or.inr hql
    exact used_of_sub_pair_used inv ht hkl hl hj2 hTj2 hBkl B (Finset.Subset.refl B) _ hBlt
  · have hBk : B ⊆ {k} := fun q hq => by
      have := hB3 hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hqh | hqk | hql
      · rw [hqh] at hq; exact False.elim (hhm hq)
      · exact Finset.mem_singleton.mpr hqk
      · rw [hql] at hq; exact False.elim (hlm hq)
    exact used_of_sub_singleton inv ht (lt_trans hkl hl) hBk B (Finset.Subset.refl B) _ hBlt
  · have hBl : B ⊆ {l} := fun q hq => by
      have := hB3 hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hqh | hqk | hql
      · rw [hqh] at hq; exact False.elim (hhm hq)
      · rw [hqk] at hq; exact False.elim (hkm hq)
      · exact Finset.mem_singleton.mpr hql
    exact used_of_sub_singleton inv ht hl hBl B (Finset.Subset.refl B) _ hBlt
  · have hBemp : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have := hB3 hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hqh | hqk | hql
      · rw [hqh] at hq; exact hhm hq
      · rw [hqk] at hq; exact hkm hq
      · rw [hql] at hq; exact hlm hq
    exact used_of_sub_empty ht hBemp B (Finset.Subset.refl B) _ hBlt

private lemma not_used_one_hop {s t x y : ℕ} (inv : InvUpTo t) (hs : s < t)
    (hTs : T0 s = .one y) (hxy : x < y)
    (hgap : ∀ k, 2 * s < k → k < t → (T0 k).isOne = true) :
    ∀ j < t, (T0 j).val ≠ 2 ^ x + 2 ^ y := by
  intro j hj heq
  have hbits : (T0 j).bits = {x, y} := by
    have h1 := (T0 j).val_eq_toNat (inv.wf j hj)
    have h2 : 2 ^ x + 2 ^ y = toNat ({x, y} : Finset ℕ) := (toNat_pair_eq (Nat.ne_of_lt hxy)).symm
    exact toNat_inj.mp (by rw [← h1, heq, h2])
  have hy_mem : y ∈ (T0 j).bits := by rw [hbits]; simp
  rcases lt_trichotomy j s with hlt | rfl | hgt
  · have := inv.oneValLt s hs y hTs j hlt y hy_mem; omega
  · rw [hTs, Term.bits] at hbits
    have hx_mem : x ∈ ({y} : Finset ℕ) := by rw [hbits]; simp
    rw [Finset.mem_singleton] at hx_mem; omega
  · by_cases hle : j ≤ 2 * s
    · have hwin : s ∈ windowIdx j := by simp only [windowIdx, Finset.mem_Ico]; omega
      have hdisj := inv.windowPerp j hj s hwin
      have hy_s : y ∈ (T0 s).bits := by rw [hTs, Term.bits, Finset.mem_singleton]
      exact Finset.disjoint_left.mp hdisj hy_s hy_mem
    · have h1 := hgap j (by omega) hj
      cases hTj : T0 j with
      | zero => simp only [hTj, Term.isOne] at h1; exact Bool.false_ne_true h1
      | one e =>
        rw [hTj, Term.bits] at hbits
        have hx_m : x ∈ ({e} : Finset ℕ) := by rw [hbits]; simp
        have hy_m : y ∈ ({e} : Finset ℕ) := by rw [hbits]; simp
        rw [Finset.mem_singleton] at hx_m hy_m; omega
      | two _ _ => simp only [hTj, Term.isOne] at h1; exact Bool.false_ne_true h1

private lemma not_used_two_hop {s₁ s₂ t x k' y : ℕ} (inv : InvUpTo t)
    (hs2_lt : s₂ < t) (hs2_eq : s₂ = 2 * s₁ + 1)
    (hTs1 : T0 s₁ = .one y) (hTs2 : T0 s₂ = .two k' y)
    (hxy : x < y) (hxk' : x ≠ k') (ht_le : t ≤ 2 * s₂ + 1) :
    ∀ j < t, (T0 j).val ≠ 2 ^ x + 2 ^ y := by
  intro j hj heq
  have hs1_lt : s₁ < t := by omega
  have hbits : (T0 j).bits = {x, y} := by
    have h1 := (T0 j).val_eq_toNat (inv.wf j hj)
    have h2 : 2 ^ x + 2 ^ y = toNat ({x, y} : Finset ℕ) := (toNat_pair_eq (Nat.ne_of_lt hxy)).symm
    exact toNat_inj.mp (by rw [← h1, heq, h2])
  have hy_mem : y ∈ (T0 j).bits := by rw [hbits]; simp
  rcases lt_trichotomy j s₁ with h1 | rfl | h1
  · have := inv.oneValLt s₁ hs1_lt y hTs1 j h1 y hy_mem; omega
  · rw [hTs1, Term.bits] at hbits
    have hx_mem : x ∈ ({y} : Finset ℕ) := by rw [hbits]; simp
    rw [Finset.mem_singleton] at hx_mem; omega
  · by_cases hle1 : j ≤ 2 * s₁
    · have hwin : s₁ ∈ windowIdx j := by simp only [windowIdx, Finset.mem_Ico]; omega
      have hdisj := inv.windowPerp j hj s₁ hwin
      have hy_s1 : y ∈ (T0 s₁).bits := by rw [hTs1, Term.bits, Finset.mem_singleton]
      exact Finset.disjoint_left.mp hdisj hy_s1 hy_mem
    · by_cases hj2 : j = s₂
      · rw [hj2, hTs2, Term.bits] at hbits
        have hx_mem : x ∈ ({k', y} : Finset ℕ) := by rw [hbits]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
        omega
      · have hwin2 : s₂ ∈ windowIdx j := by simp only [windowIdx, Finset.mem_Ico]; omega
        have hdisj2 := inv.windowPerp j hj s₂ hwin2
        have hy_s2 : y ∈ (T0 s₂).bits := by rw [hTs2, Term.bits]; simp
        exact Finset.disjoint_left.mp hdisj2 hy_s2 hy_mem

private lemma stateBefore_one_odd {t z : ℕ} {F : Finset ℕ}
    (hodd : t % 2 = 1) (hT : T0 t = .one z) (hst : stateBefore t = (z, F)) :
    stateBefore (t + 1) = (z + 1, F) := by
  rw [stateBefore, nextState, hst]; dsimp only; rw [hT, if_neg (by omega)]

private lemma stateBefore_one_even {t z : ℕ} {F : Finset ℕ} (ht : 0 < t)
    (heven : t % 2 = 0) (hT : T0 t = .one z) (hst : stateBefore t = (z, F)) :
    stateBefore (t + 1) = (z + 1, F ∪ (T0 (t / 2)).bits) := by
  rw [stateBefore, nextState, hst]; dsimp only; rw [hT, if_pos ⟨ht, heven⟩]

private lemma stateBefore_two_odd {t z x y : ℕ} {F : Finset ℕ}
    (hodd : t % 2 = 1) (hT : T0 t = .two x y) (hst : stateBefore t = (z, F)) :
    stateBefore (t + 1) = (z, F \ {x, y}) := by
  rw [stateBefore, nextState, hst]; dsimp only; rw [hT, if_neg (by omega)]

private lemma run_step6 {s0 u v r d b c0 e f : ℕ} (hs0 : 1 ≤ s0)
    (inv0 : InvUpTo (2 * s0 + 1)) (hst0 : stateBefore (2 * s0 + 1) = (r, {u, v}))
    (huv : u < v) (hb : b < c0) (hc0 : c0 < d) (hd : d + 3 < r) (he : e < f) (hf : f < d)
    (hs0_T : T0 s0 = .one v)
    (hi1 : T0 (s0 + 1) = .two b c0)
    (hi2 : T0 (s0 + 2) = .one d)
    (hi3 : T0 (s0 + 3) = .one (d + 1))
    (hi4 : T0 (s0 + 4) = .one (d + 2))
    (hi5 : T0 (s0 + 5) = .two e f)
    (hi6 : T0 (s0 + 6) = .one (d + 3))
    (ho : ∀ i : Fin 12, T0 (2 * s0 + 1 + i.1) = step6 u v r (.two b c0) (.two e f) d i) :
    InvUpTo (2 * s0 + 13) ∧ stateBefore (2 * s0 + 13) = (r + 8, {f, d + 3}) := by
  have ht_pos : 1 ≤ 2 * s0 + 1 := by omega
  have hT0 : T0 (2 * s0 + 1) = .two u v := by simpa [step6] using ho 0
  have hT1 : T0 (2 * s0 + 2) = .one r := by simpa [step6] using ho 1
  have hT2 : T0 (2 * s0 + 3) = .one (r + 1) := by simpa [step6] using ho 2
  have hT3 : T0 (2 * s0 + 4) = .one (r + 2) := by simpa [step6] using ho 3
  have hT4 : T0 (2 * s0 + 5) = .two b d := by simpa [step6, Term.fstBit] using ho 4
  have hT5 : T0 (2 * s0 + 6) = .one (r + 3) := by simpa [step6] using ho 5
  have hT6 : T0 (2 * s0 + 7) = .two c0 (d + 1) := by simpa [step6, Term.maxBit] using ho 6
  have hT7 : T0 (2 * s0 + 8) = .one (r + 4) := by simpa [step6] using ho 7
  have hT8 : T0 (2 * s0 + 9) = .one (r + 5) := by simpa [step6] using ho 8
  have hT9 : T0 (2 * s0 + 10) = .one (r + 6) := by simpa [step6] using ho 9
  have hT10 : T0 (2 * s0 + 11) = .two e (d + 2) := by simpa [step6, Term.fstBit] using ho 10
  have hT11 : T0 (2 * s0 + 12) = .one (r + 7) := by simpa [step6] using ho 11
  have hv_r : v < r := by
    have hvF : v ∈ (stateBefore (2 * s0 + 1)).2 := by rw [hst0]; simp
    have h1 := Finset.mem_range.mp (stateBefore_F_subset_range inv0 hvF)
    rw [hst0] at h1; exact h1
  -- step 0
  have inv1 : InvUpTo (2 * s0 + 2) := by
    refine step_two inv0 ht_pos hT0 huv (by rw [hst0]; simp) (by rw [hst0]; simp) ?_ ?_
    · exact not_used_one_hop inv0 (by omega) hs0_T huv (fun k hk1 hk2 => by omega)
    · rw [hst0]
      exact used_of_sub_pair_lt inv0 ht_pos huv (by rw [hst0]; exact hv_r) (Finset.Subset.refl _)
  have hst1 : stateBefore (2 * s0 + 2) = (r, ∅) := by
    rw [stateBefore_two_odd (by omega) hT0 hst0]
    exact Prod.ext rfl (by simp)
  -- step 1
  have inv2 : InvUpTo (2 * s0 + 3) := by
    refine step_one inv1 (by omega) (by rw [hst1]; exact hT1) ?_
    rw [hst1]
    exact fun B hB => used_of_sub_empty (by omega) rfl B hB _
  have hst2 : stateBefore (2 * s0 + 3) = (r + 1, {b, c0}) := by
    have := stateBefore_one_even (by omega) (by omega) hT1 hst1
    have hhalf : (2 * s0 + 2) / 2 = s0 + 1 := by omega
    rw [hhalf, hi1, Term.bits, Finset.empty_union] at this
    exact this
  -- step 2
  have inv3 : InvUpTo (2 * s0 + 4) := by
    refine step_one inv2 (by omega) (by rw [hst2]; exact hT2) ?_
    rw [hst2]
    exact fun B hB => used_of_sub_pair_used inv2 (by omega) hb (by rw [hst2]; dsimp only; omega)
      (by omega) hi1 (Finset.Subset.refl _) B hB _
  have hst3 : stateBefore (2 * s0 + 4) = (r + 2, {b, c0}) :=
    stateBefore_one_odd (by omega) hT2 hst2
  -- step 3
  have inv4 : InvUpTo (2 * s0 + 5) := by
    refine step_one inv3 (by omega) (by rw [hst3]; exact hT3) ?_
    rw [hst3]
    exact fun B hB => used_of_sub_pair_used inv3 (by omega) hb (by rw [hst3]; dsimp only; omega)
      (by omega) hi1 (Finset.Subset.refl _) B hB _
  have hst4 : stateBefore (2 * s0 + 5) = (r + 3, {b, c0, d}) := by
    have := stateBefore_one_even (by omega) (by omega) hT3 hst3
    have hhalf : (2 * s0 + 4) / 2 = s0 + 2 := by omega
    rw [hhalf, hi2, Term.bits] at this
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  -- step 4
  have inv5 : InvUpTo (2 * s0 + 6) := by
    refine step_two inv4 (by omega) hT4 (by omega) (by rw [hst4]; simp) (by rw [hst4]; simp) ?_ ?_
    · exact not_used_one_hop inv4 (by omega) hi2 (by omega) (fun k hk1 hk2 => by omega)
    · rw [hst4]
      exact used_of_sub_triple_mid inv4 (by omega) hb hc0 (by rw [hst4]; dsimp only; omega)
        (by omega) hi1 (Finset.Subset.refl _)
  have hst5 : stateBefore (2 * s0 + 6) = (r + 3, {c0}) := by
    have := stateBefore_two_odd (by omega) hT4 hst4
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
  -- step 5
  have inv6 : InvUpTo (2 * s0 + 7) := by
    refine step_one inv5 (by omega) (by rw [hst5]; exact hT5) ?_
    rw [hst5]
    exact fun B hB => used_of_sub_singleton inv5 (by omega) (by rw [hst5]; dsimp only; omega)
      (Finset.Subset.refl _) B hB _
  have hst6 : stateBefore (2 * s0 + 7) = (r + 4, {c0, d + 1}) := by
    have := stateBefore_one_even (by omega) (by omega) hT5 hst5
    have hhalf : (2 * s0 + 6) / 2 = s0 + 3 := by omega
    rw [hhalf, hi3, Term.bits] at this
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  -- step 6
  have inv7 : InvUpTo (2 * s0 + 8) := by
    refine step_two inv6 (by omega) hT6 (by omega) (by rw [hst6]; simp) (by rw [hst6]; simp) ?_ ?_
    · exact not_used_one_hop inv6 (by omega) hi3 (by omega) (fun k hk1 hk2 => by omega)
    · rw [hst6]
      exact used_of_sub_pair_lt inv6 (by omega) (by omega) (by rw [hst6]; dsimp only; omega)
        (Finset.Subset.refl _)
  have hst7 : stateBefore (2 * s0 + 8) = (r + 4, ∅) := by
    rw [stateBefore_two_odd (by omega) hT6 hst6]
    exact Prod.ext rfl (by simp)
  -- step 7
  have inv8 : InvUpTo (2 * s0 + 9) := by
    refine step_one inv7 (by omega) (by rw [hst7]; exact hT7) ?_
    rw [hst7]
    exact fun B hB => used_of_sub_empty (by omega) rfl B hB _
  have hst8 : stateBefore (2 * s0 + 9) = (r + 5, {d + 2}) := by
    have := stateBefore_one_even (by omega) (by omega) hT7 hst7
    have hhalf : (2 * s0 + 8) / 2 = s0 + 4 := by omega
    rw [hhalf, hi4, Term.bits, Finset.empty_union] at this
    exact this
  -- step 8
  have inv9 : InvUpTo (2 * s0 + 10) := by
    refine step_one inv8 (by omega) (by rw [hst8]; exact hT8) ?_
    rw [hst8]
    exact fun B hB => used_of_sub_singleton inv8 (by omega) (by rw [hst8]; dsimp only; omega)
      (Finset.Subset.refl _) B hB _
  have hst9 : stateBefore (2 * s0 + 10) = (r + 6, {d + 2}) :=
    stateBefore_one_odd (by omega) hT8 hst8
  -- step 9
  have inv10 : InvUpTo (2 * s0 + 11) := by
    refine step_one inv9 (by omega) (by rw [hst9]; exact hT9) ?_
    rw [hst9]
    exact fun B hB => used_of_sub_singleton inv9 (by omega) (by rw [hst9]; dsimp only; omega)
      (Finset.Subset.refl _) B hB _
  have hst10 : stateBefore (2 * s0 + 11) = (r + 7, {e, f, d + 2}) := by
    have := stateBefore_one_even (by omega) (by omega) hT9 hst9
    have hhalf : (2 * s0 + 10) / 2 = s0 + 5 := by omega
    rw [hhalf, hi5, Term.bits] at this
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  -- step 10
  have inv11 : InvUpTo (2 * s0 + 12) := by
    refine step_two inv10 (by omega) hT10 (by omega) (by rw [hst10]; simp) (by rw [hst10]; simp) ?_ ?_
    · refine not_used_one_hop inv10 (by omega) hi4 (by omega) (fun k hk1 hk2 => ?_)
      have hk_cases : k = 2 * s0 + 9 ∨ k = 2 * s0 + 10 := by omega
      rcases hk_cases with rfl | rfl
      · rw [hT8, Term.isOne]
      · rw [hT9, Term.isOne]
    · rw [hst10]
      exact used_of_sub_triple_mid inv10 (by omega) he (by omega) (by rw [hst10]; dsimp only; omega)
        (by omega) hi5 (Finset.Subset.refl _)
  have hst11 : stateBefore (2 * s0 + 12) = (r + 7, {f}) := by
    have := stateBefore_two_odd (by omega) hT10 hst10
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
  -- step 11
  have inv12 : InvUpTo (2 * s0 + 13) := by
    refine step_one inv11 (by omega) (by rw [hst11]; exact hT11) ?_
    rw [hst11]
    exact fun B hB => used_of_sub_singleton inv11 (by omega) (by rw [hst11]; dsimp only; omega)
      (Finset.Subset.refl _) B hB _
  have hst12 : stateBefore (2 * s0 + 13) = (r + 8, {f, d + 3}) := by
    have := stateBefore_one_even (by omega) (by omega) hT11 hst11
    have hhalf : (2 * s0 + 12) / 2 = s0 + 6 := by omega
    rw [hhalf, hi6, Term.bits] at this
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨inv12, hst12⟩

private lemma run_xu_half2 {s0 u2 r2 d2 g h k l m_anc s₁ : ℕ} (hs0 : 1 ≤ s0)
    (inv0 : InvUpTo (2 * s0 + 1)) (hst0 : stateBefore (2 * s0 + 1) = (r2, {u2, d2 - 1}))
    (hu2 : u2 < d2 - 1) (hg : g < h) (hhd : h < d2) (hkl : k < l) (hld : l < d2)
    (hd2_pos : 1 ≤ d2) (hd2_lt : d2 + 3 < r2)
    (hhl : h < l) (hhk : h ≠ k)
    (hm_lt : m_anc < s0 + 1) (hm_bits : (T0 m_anc).bits = {h, k})
    (hs1_eq : 2 * s₁ + 1 = s0 + 3) (hs1_T : T0 s₁ = .one l)
    (hs0_T : T0 s0 = .one (d2 - 1))
    (hi1 : T0 (s0 + 1) = .two g h)
    (hi2 : T0 (s0 + 2) = .one d2)
    (hi3 : T0 (s0 + 3) = .two k l)
    (hi4 : T0 (s0 + 4) = .one (d2 + 1))
    (hi5 : T0 (s0 + 5) = .one (d2 + 2))
    (hi6 : T0 (s0 + 6) = .one (d2 + 3))
    (hT0 : T0 (2 * s0 + 1) = .two u2 (d2 - 1))
    (hT1 : T0 (2 * s0 + 2) = .one r2)
    (hT2 : T0 (2 * s0 + 3) = .one (r2 + 1))
    (hT3 : T0 (2 * s0 + 4) = .one (r2 + 2))
    (hT4 : T0 (2 * s0 + 5) = .two g d2)
    (hT5 : T0 (2 * s0 + 6) = .one (r2 + 3))
    (hT6 : T0 (2 * s0 + 7) = .two h l)
    (hT7 : T0 (2 * s0 + 8) = .one (r2 + 4))
    (hT8 : T0 (2 * s0 + 9) = .two k (d2 + 1))
    (hT9 : T0 (2 * s0 + 10) = .one (r2 + 5))
    (hT10 : T0 (2 * s0 + 11) = .one (r2 + 6))
    (hT11 : T0 (2 * s0 + 12) = .one (r2 + 7)) :
    InvUpTo (2 * s0 + 13) ∧ stateBefore (2 * s0 + 13) = (r2 + 8, {d2 + 2, d2 + 3}) := by
  have ht_pos : 1 ≤ 2 * s0 + 1 := by omega
  have hd_lt_r : d2 - 1 < r2 := by omega
  -- step 0
  have inv1 : InvUpTo (2 * s0 + 2) := by
    refine step_two inv0 ht_pos hT0 hu2 (by rw [hst0]; simp) (by rw [hst0]; simp) ?_ ?_
    · exact not_used_one_hop inv0 (by omega) hs0_T hu2 (fun _ h1 h2 => by omega)
    · rw [hst0]
      exact used_of_sub_pair_lt inv0 ht_pos hu2 (by rw [hst0]; exact hd_lt_r) (Finset.Subset.refl _)
  have hst1 : stateBefore (2 * s0 + 2) = (r2, ∅) := by
    rw [stateBefore_two_odd (by omega) hT0 hst0]
    exact Prod.ext rfl (by simp)
  -- step 1
  have inv2 : InvUpTo (2 * s0 + 3) := by
    refine step_one inv1 (by omega) (by rw [hst1]; exact hT1) ?_
    rw [hst1]; exact fun B hB => used_of_sub_empty (by omega) rfl B hB _
  have hst2 : stateBefore (2 * s0 + 3) = (r2 + 1, {g, h}) := by
    have := stateBefore_one_even (by omega) (by omega) hT1 hst1
    have hhalf : (2 * s0 + 2) / 2 = s0 + 1 := by omega
    rw [hhalf, hi1, Term.bits, Finset.empty_union] at this
    exact this
  -- step 2
  have inv3 : InvUpTo (2 * s0 + 4) := by
    refine step_one inv2 (by omega) (by rw [hst2]; exact hT2) ?_
    rw [hst2]
    exact fun B hB => used_of_sub_pair_used inv2 (by omega) hg (by rw [hst2]; dsimp only; omega)
      (by omega) hi1 (Finset.Subset.refl _) B hB _
  have hst3 : stateBefore (2 * s0 + 4) = (r2 + 2, {g, h}) :=
    stateBefore_one_odd (by omega) hT2 hst2
  -- step 3
  have inv4 : InvUpTo (2 * s0 + 5) := by
    refine step_one inv3 (by omega) (by rw [hst3]; exact hT3) ?_
    rw [hst3]
    exact fun B hB => used_of_sub_pair_used inv3 (by omega) hg (by rw [hst3]; dsimp only; omega)
      (by omega) hi1 (Finset.Subset.refl _) B hB _
  have hst4 : stateBefore (2 * s0 + 5) = (r2 + 3, {g, h, d2}) := by
    have := stateBefore_one_even (by omega) (by omega) hT3 hst3
    have hhalf : (2 * s0 + 4) / 2 = s0 + 2 := by omega
    rw [hhalf, hi2, Term.bits] at this
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  -- step 4
  have inv5 : InvUpTo (2 * s0 + 6) := by
    refine step_two inv4 (by omega) hT4 (by omega) (by rw [hst4]; simp) (by rw [hst4]; simp) ?_ ?_
    · exact not_used_one_hop inv4 (by omega) hi2 (by omega) (fun _ h1 h2 => by omega)
    · rw [hst4]
      exact used_of_sub_triple_mid inv4 (by omega) hg hhd (by rw [hst4]; dsimp only; omega)
        (by omega) hi1 (Finset.Subset.refl _)
  have hst5 : stateBefore (2 * s0 + 6) = (r2 + 3, {h}) := by
    have := stateBefore_two_odd (by omega) hT4 hst4
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
  -- step 5
  have inv6 : InvUpTo (2 * s0 + 7) := by
    refine step_one inv5 (by omega) (by rw [hst5]; exact hT5) ?_
    rw [hst5]
    exact fun B hB => used_of_sub_singleton inv5 (by omega) (by rw [hst5]; dsimp only; omega)
      (Finset.Subset.refl _) B hB _
  have hst6 : stateBefore (2 * s0 + 7) = (r2 + 4, {h, k, l}) := by
    have := stateBefore_one_even (by omega) (by omega) hT5 hst5
    have hhalf : (2 * s0 + 6) / 2 = s0 + 3 := by omega
    rw [hhalf, hi3, Term.bits] at this
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  -- step 6
  have inv7 : InvUpTo (2 * s0 + 8) := by
    refine step_two inv6 (by omega) hT6 hhl (by rw [hst6]; simp) (by rw [hst6]; simp) ?_ ?_
    · exact not_used_two_hop inv6 (by omega) hs1_eq.symm hs1_T hi3 hhl hhk (by omega)
    · rw [hst6]
      exact used_of_sub_triple_both inv6 (by omega) hhl hkl hhk (by rw [hst6]; dsimp only; omega)
        (by omega) hm_bits (by omega) hi3 (Finset.Subset.refl _)
  have hst7 : stateBefore (2 * s0 + 8) = (r2 + 4, {k}) := by
    have := stateBefore_two_odd (by omega) hT6 hst6
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
  -- step 7
  have inv8 : InvUpTo (2 * s0 + 9) := by
    refine step_one inv7 (by omega) (by rw [hst7]; exact hT7) ?_
    rw [hst7]
    exact fun B hB => used_of_sub_singleton inv7 (by omega) (by rw [hst7]; dsimp only; omega)
      (Finset.Subset.refl _) B hB _
  have hst8 : stateBefore (2 * s0 + 9) = (r2 + 5, {k, d2 + 1}) := by
    have := stateBefore_one_even (by omega) (by omega) hT7 hst7
    have hhalf : (2 * s0 + 8) / 2 = s0 + 4 := by omega
    rw [hhalf, hi4, Term.bits] at this
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  -- step 8
  have inv9 : InvUpTo (2 * s0 + 10) := by
    refine step_two inv8 (by omega) hT8 (by omega) (by rw [hst8]; simp) (by rw [hst8]; simp) ?_ ?_
    · exact not_used_one_hop inv8 (by omega) hi4 (by omega) (fun _ h1 h2 => by omega)
    · rw [hst8]
      exact used_of_sub_pair_lt inv8 (by omega) (by omega) (by rw [hst8]; dsimp only; omega)
        (Finset.Subset.refl _)
  have hst9 : stateBefore (2 * s0 + 10) = (r2 + 5, ∅) := by
    rw [stateBefore_two_odd (by omega) hT8 hst8]
    exact Prod.ext rfl (by simp)
  -- step 9
  have inv10 : InvUpTo (2 * s0 + 11) := by
    refine step_one inv9 (by omega) (by rw [hst9]; exact hT9) ?_
    rw [hst9]; exact fun B hB => used_of_sub_empty (by omega) rfl B hB _
  have hst10 : stateBefore (2 * s0 + 11) = (r2 + 6, {d2 + 2}) := by
    have := stateBefore_one_even (by omega) (by omega) hT9 hst9
    have hhalf : (2 * s0 + 10) / 2 = s0 + 5 := by omega
    rw [hhalf, hi5, Term.bits, Finset.empty_union] at this
    exact this
  -- step 10
  have inv11 : InvUpTo (2 * s0 + 12) := by
    refine step_one inv10 (by omega) (by rw [hst10]; exact hT10) ?_
    rw [hst10]
    exact fun B hB => used_of_sub_singleton inv10 (by omega) (by rw [hst10]; dsimp only; omega)
      (Finset.Subset.refl _) B hB _
  have hst11 : stateBefore (2 * s0 + 12) = (r2 + 7, {d2 + 2}) :=
    stateBefore_one_odd (by omega) hT10 hst10
  -- step 11
  have inv12 : InvUpTo (2 * s0 + 13) := by
    refine step_one inv11 (by omega) (by rw [hst11]; exact hT11) ?_
    rw [hst11]
    exact fun B hB => used_of_sub_singleton inv11 (by omega) (by rw [hst11]; dsimp only; omega)
      (Finset.Subset.refl _) B hB _
  have hst12 : stateBefore (2 * s0 + 13) = (r2 + 8, {d2 + 2, d2 + 3}) := by
    have := stateBefore_one_even (by omega) (by omega) hT11 hst11
    have hhalf : (2 * s0 + 12) / 2 = s0 + 6 := by omega
    rw [hhalf, hi6, Term.bits] at this
    rw [this]
    refine Prod.ext rfl ?_
    ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨inv12, hst12⟩

private lemma T0_chunk_at (c : ℕ) (i : Fin 12) {t : ℕ} (ht : t = 12 * c + 1 + i.1) :
    T0 t = chunk c i := ht ▸ T0_chunk_eq c i

lemma inv_even_chunks : ∀ q : ℕ, 4 ≤ q →
    InvUpTo (12 * (2 * q) + 1) ∧
    stateBefore (12 * (2 * q) + 1) =
      (zStart (2 * q), {(chunk (q - 1) 10).maxBit, (chunk (q - 1) 11).maxBit})
  | 0, hq => by omega
  | 1, hq => by omega
  | 2, hq => by omega
  | 3, hq => by omega
  | 4, _ => by
    refine ⟨inv_base_97, ?_⟩
    rw [stateBefore_97]
    have hc3_10 : chunk 3 10 = .one 32 := by rw [chunk_lt_eight (by omega)]; decide
    have hc3_11 : chunk 3 11 = .one 33 := by rw [chunk_lt_eight (by omega)]; decide
    have hz8 : zStart 8 = 66 := by decide
    rw [hc3_10, hc3_11, hz8]
    rfl
  | m + 5, _ => by
    let q := m + 4
    have hq4 : 4 ≤ q := by omega
    change InvUpTo (12 * (2 * (q + 1)) + 1) ∧
      stateBefore (12 * (2 * (q + 1)) + 1) =
        (zStart (2 * (q + 1)), {(chunk (q + 1 - 1) 10).maxBit, (chunk (q + 1 - 1) 11).maxBit})
    obtain ⟨ih_inv, ih_st⟩ := inv_even_chunks q hq4
    rcases chunkStruct_all (q - 1) (by omega) with ⟨hp_wf, hp_lt, hp_shape, _⟩
    rcases chunkStruct_all q (by omega) with ⟨hc_wf, hc_lt, hc_shape, hc_anc⟩
    set u := (chunk (q - 1) 10).maxBit
    set v := (chunk (q - 1) 11).maxBit
    have hprev_11 : chunk (q - 1) 11 = .one (zStart (q - 1) + 7) := by
      by_cases hxp : isXU (q - 1) = true
      · simp only [hxp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp_shape
        exact hp_shape.2.2.2.2.2.2.2.1
      · simp only [Bool.eq_false_iff.mpr hxp, Bool.not_false, ↓reduceIte] at hp_shape
        exact hp_shape.2.2.2.2.2.2.2.1
    have hprev_10_lt : u < zStart (q - 1) + 7 := by
      by_cases hxp : isXU (q - 1) = true
      · simp only [hxp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp_shape
        have h10 := hp_shape.2.2.2.2.2.2.1
        change (chunk (q - 1) 10).maxBit < zStart (q - 1) + 7
        rw [h10, Term.maxBit]; omega
      · simp only [Bool.eq_false_iff.mpr hxp, Bool.not_false, ↓reduceIte] at hp_shape
        have h10_no := hp_shape.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨a', b', h10eq, _⟩ := two_of_not_isOne (hp_wf 10).1 (hp_wf 10).2 h10_no
        have hb'_lt := hp_lt 10 b' (by rw [h10eq, Term.bits]; simp) h10_no
        change (chunk (q - 1) 10).maxBit < zStart (q - 1) + 7
        rw [h10eq, Term.maxBit]; omega
    have hv_eq : v = zStart (q - 1) + 7 := by
      change (chunk (q - 1) 11).maxBit = zStart (q - 1) + 7
      rw [hprev_11, Term.maxBit]
    have huv : u < v := by omega
    have hs0_T : T0 (12 * q) = .one v := by
      rw [T0_chunk_at (q - 1) 11 (by omega), hprev_11, hv_eq]
    have h0_no : (chunk q 0).isOne = false := by
      by_cases hxu : isXU q = true
      · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_shape
        exact hc_shape.2.2.2.2.2.2.2.2.1
      · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hc_shape
        exact hc_shape.2.2.2.2.2.2.2.2.1
    have h4_no : (chunk q 4).isOne = false := by
      by_cases hxu : isXU q = true
      · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_shape
        exact hc_shape.2.2.2.2.2.2.2.2.2.1
      · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hc_shape
        exact hc_shape.2.2.2.2.2.2.2.2.2.1
    obtain ⟨b, c0, h0eq, hb⟩ := two_of_not_isOne (hc_wf 0).1 (hc_wf 0).2 h0_no
    obtain ⟨e, f, h4eq, he⟩ := two_of_not_isOne (hc_wf 4).1 (hc_wf 4).2 h4_no
    have hc0 : c0 < zStart q := hc_lt 0 c0 (by rw [h0eq, Term.bits]; simp) h0_no
    have hf : f < zStart q := hc_lt 4 f (by rw [h4eq, Term.bits]; simp) h4_no
    have h1 : chunk q 1 = .one (zStart q) := by
      by_cases hxu : isXU q = true
      · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_shape; exact hc_shape.1
      · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hc_shape; exact hc_shape.1
    have h2 : chunk q 2 = .one (zStart q + 1) := by
      by_cases hxu : isXU q = true
      · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_shape; exact hc_shape.2.1
      · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hc_shape; exact hc_shape.2.1
    have h3 : chunk q 3 = .one (zStart q + 2) := by
      by_cases hxu : isXU q = true
      · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_shape; exact hc_shape.2.2.1
      · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hc_shape; exact hc_shape.2.2.1
    have h5 : chunk q 5 = .one (zStart q + 3) := by
      by_cases hxu : isXU q = true
      · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_shape; exact hc_shape.2.2.2.1
      · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hc_shape; exact hc_shape.2.2.2.1
    have h6_no : (chunk q 6).isOne = false := by
      by_cases hxu : isXU q = true
      · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_shape
        exact hc_shape.2.2.2.2.2.2.2.2.2.2.1
      · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hc_shape
        exact hc_shape.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨g, h, h6eq, hg⟩ := two_of_not_isOne (hc_wf 6).1 (hc_wf 6).2 h6_no
    have hhd : h < zStart q := hc_lt 6 h (by rw [h6eq, Term.bits]; simp) h6_no
    have h7 : chunk q 7 = .one (zStart q + 4) := by
      by_cases hxu : isXU q = true
      · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_shape
        exact hc_shape.2.2.2.2.1
      · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hc_shape
        exact hc_shape.2.2.2.2.1
    have h11 : chunk q 11 = .one (zStart q + 7) := by
      by_cases hxu : isXU q = true
      · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_shape
        exact hc_shape.2.2.2.2.2.2.2.1
      · simp only [Bool.eq_false_iff.mpr hxu, Bool.not_false, ↓reduceIte] at hc_shape
        exact hc_shape.2.2.2.2.2.2.2.1
    have hd_lt : zStart q + 3 < zStart (2 * q) := by unfold zStart; omega
    have h24 : 12 * (2 * q) + 1 = 2 * (12 * q) + 1 := by omega
    have h_half1 := run_step6 (s0 := 12 * q) (u := u) (v := v) (r := zStart (2 * q))
      (d := zStart q) (b := b) (c0 := c0) (e := e) (f := f)
      (by omega) (h24 ▸ ih_inv) (h24 ▸ ih_st)
      huv hb hc0 hd_lt he hf hs0_T
      (by rw [T0_chunk_at q 0 (by omega), h0eq])
      (by rw [T0_chunk_at q 1 (by omega), h1])
      (by rw [T0_chunk_at q 2 (by omega), h2])
      (by rw [T0_chunk_at q 3 (by omega), h3])
      (by rw [T0_chunk_at q 4 (by omega), h4eq])
      (by rw [T0_chunk_at q 5 (by omega), h5])
      (fun i => by
        rw [show 2 * (12 * q) + 1 + i.1 = 12 * (2 * q) + 1 + i.1 by omega, T0_chunk_eq,
          stepChunk_even hq4, stepChunk]
        dsimp only
        have h1f : (chunk q 1).fstBit = zStart q := by rw [h1]; rfl
        rw [h0eq, h4eq, h1f])
    have hmid_eq : 2 * (12 * q) + 13 = 2 * (12 * q + 6) + 1 := by omega
    have hend_eq : 2 * (12 * q + 6) + 13 = 12 * (2 * (q + 1)) + 1 := by omega
    have hz_step : zStart (2 * q) + 8 + 8 = zStart (2 * (q + 1)) := by unfold zStart; omega
    have h4max : (chunk q 4).maxBit = f := by rw [h4eq]; rfl
    have h5fst : (chunk q 5).fstBit = zStart q + 3 := by rw [h5]; rfl
    have h6fst : (chunk q 6).fstBit = g := by rw [h6eq]; rfl
    have h6max : (chunk q 6).maxBit = h := by rw [h6eq]; rfl
    have h7fst : (chunk q 7).fstBit = zStart q + 4 := by rw [h7]; rfl
    have hq_idx : 12 * (2 * q + 1) + 1 = 2 * (12 * q + 6) + 1 := by omega
    by_cases hxu : isXU q = true
    · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_shape
      have h8_no : (chunk q 8).isOne = false := hc_shape.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨k, l, h8eq, hk⟩ := two_of_not_isOne (hc_wf 8).1 (hc_wf 8).2 h8_no
      have hld : l < zStart q := hc_lt 8 l (by rw [h8eq, Term.bits]; simp) h8_no
      have h9 := hc_shape.2.2.2.2.2.1
      have h10 := hc_shape.2.2.2.2.2.2.1
      obtain ⟨hhl_raw, hhk_raw, ⟨m_anc, hm_lt, hm_bits⟩, ⟨s₁, hs1_eq, hs1_T⟩⟩ := hc_anc hq4 hxu
      have h8fst : (chunk q 8).fstBit = k := by rw [h8eq]; rfl
      have h8max : (chunk q 8).maxBit = l := by rw [h8eq]; rfl
      have h9fst : (chunk q 9).fstBit = zStart q + 5 := by rw [h9]; rfl
      have hhl : h < l := by rw [← h6max, ← h8max]; exact hhl_raw
      have hhk : h ≠ k := by rw [← h6max, ← h8fst]; exact hhk_raw
      have hm_bits' : (T0 m_anc).bits = {h, k} := by rw [← h6max, ← h8fst]; exact hm_bits
      have hs1_T' : T0 s₁ = .one l := by rw [← h8max]; exact hs1_T
      have hodd_c : ∀ i : Fin 12,
          T0 (2 * (12 * q + 6) + 1 + i.1) =
            (stepChunk true (zStart (2 * q)) (chunk (q - 1)) (chunk q)).2 i := by
        intro i
        rw [← hq_idx, T0_chunk_eq, stepChunk_odd hq4, hxu]
      have h_half2 := run_xu_half2 (s0 := 12 * q + 6) (u2 := f) (r2 := zStart (2 * q) + 8)
        (d2 := zStart q + 4) (g := g) (h := h) (k := k) (l := l) (m_anc := m_anc) (s₁ := s₁)
        (by omega) (hmid_eq ▸ h_half1.1)
        (by rw [← hmid_eq, h_half1.2, show zStart q + 4 - 1 = zStart q + 3 by omega])
        (by omega) hg (by omega) hk (by omega) (by omega) (by unfold zStart; omega)
        hhl hhk hm_lt hm_bits' hs1_eq hs1_T'
        (by rw [T0_chunk_at q 5 (by omega), h5]; congr 1)
        (by rw [T0_chunk_at q 6 (by omega), h6eq])
        (by rw [T0_chunk_at q 7 (by omega), h7])
        (by rw [T0_chunk_at q 8 (by omega), h8eq])
        (by rw [T0_chunk_at q 9 (by omega), h9])
        (by rw [T0_chunk_at q 10 (by omega), h10])
        (by rw [T0_chunk_at q 11 (by omega), h11])
        (by simpa [stepChunk, h4max, h5fst] using hodd_c 0)
        (by simpa [stepChunk] using hodd_c 1)
        (by simpa [stepChunk] using hodd_c 2)
        (by simpa [stepChunk] using hodd_c 3)
        (by simpa [stepChunk, h6fst, h7fst] using hodd_c 4)
        (by simpa [stepChunk] using hodd_c 5)
        (by simpa [stepChunk, h6max, h8max] using hodd_c 6)
        (by simpa [stepChunk] using hodd_c 7)
        (by simpa [stepChunk, h8fst, h9fst] using hodd_c 8)
        (by simpa [stepChunk] using hodd_c 9)
        (by simpa [stepChunk] using hodd_c 10)
        (by simpa [stepChunk] using hodd_c 11)
      refine ⟨hend_eq ▸ h_half2.1, ?_⟩
      rw [← hend_eq, h_half2.2, hz_step]
      have hqsub : q + 1 - 1 = q := by omega
      rw [hqsub, h10, h11]
      simp only [Term.maxBit]
    · have hxu_f : isXU q = false := Bool.eq_false_iff.mpr hxu
      simp only [hxu_f, Bool.not_false, ↓reduceIte] at hc_shape
      have h10_no : (chunk q 10).isOne = false := hc_shape.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨k, l, h10eq, hk⟩ := two_of_not_isOne (hc_wf 10).1 (hc_wf 10).2 h10_no
      have hl : l < zStart q := hc_lt 10 l (by rw [h10eq, Term.bits]; simp) h10_no
      have h8 := hc_shape.2.2.2.2.2.1
      have h9 := hc_shape.2.2.2.2.2.2.1
      have h_half2 := run_step6 (s0 := 12 * q + 6) (u := f) (v := zStart q + 3)
        (r := zStart (2 * q) + 8) (d := zStart q + 4) (b := g) (c0 := h) (e := k) (f := l)
        (by omega) (hmid_eq ▸ h_half1.1) (by rw [← hmid_eq, h_half1.2])
        (by omega) hg (by omega) (by unfold zStart; omega) hk (by omega)
        (by rw [T0_chunk_at q 5 (by omega), h5])
        (by rw [T0_chunk_at q 6 (by omega), h6eq])
        (by rw [T0_chunk_at q 7 (by omega), h7])
        (by rw [T0_chunk_at q 8 (by omega), h8])
        (by rw [T0_chunk_at q 9 (by omega), h9])
        (by rw [T0_chunk_at q 10 (by omega), h10eq])
        (by rw [T0_chunk_at q 11 (by omega), h11])
        (fun i => by
          rw [← hq_idx, T0_chunk_eq, stepChunk_odd hq4, hxu_f]
          simp only [stepChunk, Bool.not_false, ↓reduceIte, h4max, h5fst, h6eq, h10eq, h7fst])
      refine ⟨hend_eq ▸ h_half2.1, ?_⟩
      rw [← hend_eq, h_half2.2, hz_step]
      have hqsub : q + 1 - 1 = q := by omega
      rw [hqsub, h10eq, h11]
      simp only [Term.maxBit]

lemma T0_wf_all (n : ℕ) : (T0 n).wf :=
  (inv_even_chunks (n + 4) (by omega)).1.wf n (by omega)

lemma T0_least_all (n : ℕ) : IsLeast
    {m : ℕ | (∀ k < n, m ≠ (T0 k).val) ∧ ∀ k, (n + 1) / 2 ≤ k → k < n → m &&& (T0 k).val = 0}
    (T0 n).val :=
  (inv_even_chunks (n + 4) (by omega)).1.least n (by omega)

def IsXUSet (c : ℕ) : Prop :=
  c = 2 ∨ ∃ k ≥ 1, c = 2 ^ (k + 1) - 1 ∨ c = 3 * 2 ^ k - 1

lemma isXU_iff_IsXUSet (c : ℕ) (hc : 2 ≤ c) : isXU c = true ↔ IsXUSet c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hc4 : c < 4
    · have hc23 : c = 2 ∨ c = 3 := by omega
      rcases hc23 with rfl | rfl
      · constructor
        · intro _; exact Or.inl rfl
        · intro _; decide
      · constructor
        · intro _; exact Or.inr ⟨1, by decide, Or.inl (by decide)⟩
        · intro _; decide
    · by_cases hev : c % 2 = 0
      · have hp2 : 2 ≤ c / 2 := by omega
        have hce : c = 2 * (c / 2) := by omega
        have hfalse : isXU c = false := by rw [hce]; exact isXU_even hp2
        constructor
        · intro h; rw [hfalse] at h; cases h
        · rintro (rfl | ⟨k, hk, h1 | h2⟩)
          · omega
          · have hge : 4 ≤ 2 ^ (k + 1) := by
              have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have hdiv : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
            omega
          · have hge : 2 ≤ 2 ^ k := by
              have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
              omega
            have hdiv : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            omega
      · have hodd : c % 2 = 1 := by omega
        have hp2 : 2 ≤ c / 2 := by omega
        have hlt : c / 2 < c := by omega
        have hco : c = 2 * (c / 2) + 1 := by omega
        have hrec : isXU c = isXU (c / 2) := by conv_lhs => rw [hco]; exact isXU_odd hp2
        rw [hrec, ih (c / 2) hlt hp2]
        constructor
        · rintro (hp | ⟨k, hk, hp1 | hp2'⟩)
          · exact Or.inr ⟨1, by decide, Or.inr (by omega)⟩
          · refine Or.inr ⟨k + 1, by omega, Or.inl ?_⟩
            have hge : 2 ≤ 2 ^ (k + 1) := by
              have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
            omega
          · refine Or.inr ⟨k + 1, by omega, Or.inr ?_⟩
            have hge : 2 ≤ 2 ^ k := by
              have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
              omega
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
            omega
        · rintro (rfl | ⟨k, hk, hc1 | hc2⟩)
          · omega
          · have hk2 : 2 ≤ k := by
              by_contra hlt2
              have hk1 : k = 1 := by omega
              rw [hk1] at hc1
              omega
            refine Or.inr ⟨k - 1, by omega, Or.inl ?_⟩
            have hkeq : (k - 1) + 1 = k := by omega
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
            have hge : 2 ≤ 2 ^ k := by
              have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
              omega
            rw [hkeq]; omega
          · by_cases hk1 : k = 1
            · rw [hk1] at hc2
              left; omega
            · refine Or.inr ⟨k - 1, by omega, Or.inr ?_⟩
              have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
                have hk_succ : k = (k - 1) + 1 := by omega
                conv_lhs => rw [hk_succ, pow_succ']
              have hge : 2 ≤ 2 ^ (k - 1) := by
                have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              omega

lemma T0_not_pow2_iff (k : ℕ) :
    (¬ ∃ r : ℕ, (T0 k).val = 2 ^ r) ↔ (T0 k).isOne = false := by
  cases hTk : T0 k with
  | zero =>
    simp only [Term.val, Term.isOne, iff_true]
    rintro ⟨r, hr⟩
    have : 0 < 2 ^ r := by positivity
    omega
  | one e =>
    simp only [Term.val, Term.isOne, Bool.true_eq_false, iff_false, not_not]
    exact ⟨e, rfl⟩
  | two x y =>
    have hwf := T0_wf_all k
    rw [hTk, Term.wf] at hwf
    simp only [Term.isOne, iff_true]
    rintro ⟨r, hr⟩
    have h1 : (Term.two x y).val = toNat ({x, y} : Finset ℕ) := by
      simp only [Term.val, toNat_pair_eq (Nat.ne_of_lt hwf)]
    rw [h1, toNat_eq_pow_iff] at hr
    have hx : x ∈ ({r} : Finset ℕ) := by rw [← hr]; simp
    have hy : y ∈ ({r} : Finset ℕ) := by rw [← hr]; simp
    rw [Finset.mem_singleton] at hx hy
    omega

lemma a354169_spec_unique (A B : ℕ → ℕ)
    (hA : ∀ n : ℕ, IsLeast
      {m : ℕ | (∀ k < n, m ≠ A k) ∧ ∀ k, (n + 1) / 2 ≤ k → k < n → m &&& A k = 0} (A n))
    (hB : ∀ n : ℕ, IsLeast
      {m : ℕ | (∀ k < n, m ≠ B k) ∧ ∀ k, (n + 1) / 2 ≤ k → k < n → m &&& B k = 0} (B n)) :
    ∀ n : ℕ, A n = B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hset :
        {m : ℕ | (∀ k < n, m ≠ A k) ∧ ∀ k, (n + 1) / 2 ≤ k → k < n → m &&& A k = 0} =
        {m : ℕ | (∀ k < n, m ≠ B k) ∧ ∀ k, (n + 1) / 2 ≤ k → k < n → m &&& B k = 0} := by
      ext m
      exact and_congr
        (forall₂_congr fun k hk => by rw [ih k hk])
        (forall₃_congr fun k _ hk => by rw [ih k hk])
    exact (hA n).unique (hset ▸ hB n)

end BinaryTwoUp

namespace ProofA354798

open OMA.S_oeis_a354798
open BinaryTwoUp

private lemma lt_two_pow_self_aux : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow_self_aux n
    rw [pow_succ']
    omega

private lemma a354169_eq_T0_val (n : ℕ) : a354169 n = (T0 n).val := by
  refine a354169_spec_unique a354169 (fun k => (T0 k).val) ?_ T0_least_all n
  intro k
  let S : Set ℕ := {m : ℕ | (∀ j < k, m ≠ a354169 j) ∧
    ∀ j, (k + 1) / 2 ≤ j → j < k → m &&& a354169 j = 0}
  have hne : S.Nonempty := by
    let K := (Finset.range k).sup a354169 + 1
    refine ⟨2 ^ K, fun j hj => ?_, fun j _ hj => ?_⟩
    · have hsup : a354169 j < K := by
        have := Finset.le_sup (f := a354169) (Finset.mem_range.mpr hj)
        omega
      have hpow : K < 2 ^ K := lt_two_pow_self_aux K
      omega
    · have hsup : a354169 j < K := by
        have := Finset.le_sup (f := a354169) (Finset.mem_range.mpr hj)
        omega
      have hlt : a354169 j < 2 ^ K := lt_trans hsup (lt_two_pow_self_aux K)
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_two_pow]
      by_cases hb : b = K
      · subst hb
        rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
      · simp only [decide_eq_false (Ne.symm hb), Bool.false_and]
  have heq : a354169 k = sInf S := by
    conv_lhs => unfold a354169; rw [WellFounded.fix_eq]
    congr 1
    ext m
    simp only [S, a354169, Set.mem_ofPred_eq]
    exact and_congr Iff.rfl ⟨fun h j h1 h2 => h j h2 h1, fun h j h1 h2 => h j h2 h1⟩
  rw [heq]
  exact ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩

def xuOffset (xu : Bool) : Fin 4 → ℕ
  | 0 => 0
  | 1 => 4
  | 2 => 6
  | 3 => if xu then 8 else 10

def tau (k : ℕ) : ℕ :=
  if k < 7 then [0, 5, 9, 13, 15, 19, 21].getD k 0
  else
    let c := (k - 7) / 4 + 2
    let r : Fin 4 := ⟨(k - 7) % 4, Nat.mod_lt _ (by decide)⟩
    12 * c + 1 + xuOffset (isXU c) r

private lemma tau_lt_succ (k : ℕ) : tau k < tau (k + 1) := by
  by_cases hk6 : k < 6
  · interval_cases k <;> decide
  · by_cases hk7 : k = 6
    · subst hk7; decide
    · have hk_ge : 7 ≤ k := by omega
      have h1 : ¬ (k < 7) := by omega
      have h2 : ¬ (k + 1 < 7) := by omega
      simp only [tau, if_neg h1, if_neg h2]
      by_cases hr3 : (k - 7) % 4 = 3
      · have hc : (k + 1 - 7) / 4 + 2 = (k - 7) / 4 + 2 + 1 := by omega
        have hsub : (⟨(k + 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 :=
          Fin.ext (by dsimp; omega)
        rw [hc, hsub]
        have hle : xuOffset (isXU ((k - 7) / 4 + 2)) ⟨(k - 7) % 4, Nat.mod_lt _ (by decide)⟩ ≤ 10 := by
          have hfin : (⟨(k - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 3 := by ext; exact hr3
          rw [hfin]
          cases isXU ((k - 7) / 4 + 2) <;> decide
        have h0 : xuOffset (isXU ((k - 7) / 4 + 2 + 1)) 0 = 0 := rfl
        omega
      · have hc : (k + 1 - 7) / 4 + 2 = (k - 7) / 4 + 2 := by omega
        rw [hc]
        have hm : (k - 7) % 4 = 0 ∨ (k - 7) % 4 = 1 ∨ (k - 7) % 4 = 2 := by omega
        rcases hm with h | h | h
        · have h1' : (⟨(k - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := by ext; exact h
          have h2' : (⟨(k + 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 1 :=
            Fin.ext (by dsimp; omega)
          rw [h1', h2']
          cases isXU ((k - 7) / 4 + 2) <;> simp [xuOffset]
        · have h1' : (⟨(k - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 1 := by ext; exact h
          have h2' : (⟨(k + 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 2 :=
            Fin.ext (by dsimp; omega)
          rw [h1', h2']
          cases isXU ((k - 7) / 4 + 2) <;> simp [xuOffset]
        · have h1' : (⟨(k - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 2 := by ext; exact h
          have h2' : (⟨(k + 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 3 :=
            Fin.ext (by dsimp; omega)
          rw [h1', h2']
          cases isXU ((k - 7) / 4 + 2) <;> simp [xuOffset]

private lemma tau_strictMono : StrictMono tau :=
  strictMono_nat_of_lt_succ tau_lt_succ

private lemma xuOffset_lt (xu : Bool) (r : Fin 4) : xuOffset xu r < 12 := by
  rcases r with ⟨rv, hrv⟩
  cases xu <;> interval_cases rv <;> (dsimp [xuOffset]; omega)

private lemma chunk_xuOffset_isOne_false {c : ℕ} (hc : 2 ≤ c) (r : Fin 4) :
    (chunk c ⟨xuOffset (isXU c) r, xuOffset_lt (isXU c) r⟩).isOne = false := by
  have hc_struct := (chunkStruct_all c hc).2.2.1
  rcases r with ⟨rv, hrv⟩
  by_cases hxu : isXU c = true
  · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_struct
    interval_cases rv <;> simp only [xuOffset, hxu, ↓reduceIte]
    · exact hc_struct.2.2.2.2.2.2.2.2.1
    · exact hc_struct.2.2.2.2.2.2.2.2.2.1
    · exact hc_struct.2.2.2.2.2.2.2.2.2.2.1
    · exact hc_struct.2.2.2.2.2.2.2.2.2.2.2
  · have hxuf : isXU c = false := Bool.eq_false_iff.mpr hxu
    simp only [hxuf, Bool.not_false, ↓reduceIte] at hc_struct
    interval_cases rv <;> simp only [xuOffset, hxuf, Bool.false_eq_true, ↓reduceIte]
    · exact hc_struct.2.2.2.2.2.2.2.2.1
    · exact hc_struct.2.2.2.2.2.2.2.2.2.1
    · exact hc_struct.2.2.2.2.2.2.2.2.2.2.1
    · exact hc_struct.2.2.2.2.2.2.2.2.2.2.2

private lemma T0_tau_isOne_false (k : ℕ) : (T0 (tau k)).isOne = false := by
  by_cases hk7 : k < 7
  · interval_cases k <;> (rw [T0_base (by decide)]; decide)
  · simp only [tau, if_neg hk7]
    set c := (k - 7) / 4 + 2
    have hc2 : 2 ≤ c := by omega
    rw [T0_chunk_eq c ⟨xuOffset (isXU c) ⟨(k - 7) % 4, Nat.mod_lt _ (by decide)⟩,
      xuOffset_lt (isXU c) _⟩]
    exact chunk_xuOffset_isOne_false hc2 ⟨(k - 7) % 4, Nat.mod_lt _ (by decide)⟩

private def baseNonPow2 : List ℕ := [0, 5, 9, 13, 15, 19, 21]

private lemma check_lt25 :
    (List.range 25).all
      (fun m => (!(baseTerms.getD m .zero).isOne) == baseNonPow2.contains m) = true := by
  decide

private lemma chunk_isOne_false_mem {c : ℕ} (hc : 2 ≤ c) (j : Fin 12)
    (hj : (chunk c j).isOne = false) :
    ∃ r : Fin 4, xuOffset (isXU c) r = j.1 := by
  have hc_struct := (chunkStruct_all c hc).2.2.1
  rcases j with ⟨jv, hjv⟩
  by_cases hxu : isXU c = true
  · simp only [hxu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_struct
    interval_cases jv
    · exact ⟨0, by simp [xuOffset]⟩
    · have hj' : (chunk c 1).isOne = false := hj
      rw [hc_struct.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · have hj' : (chunk c 2).isOne = false := hj
      rw [hc_struct.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · have hj' : (chunk c 3).isOne = false := hj
      rw [hc_struct.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · exact ⟨1, by simp [xuOffset]⟩
    · have hj' : (chunk c 5).isOne = false := hj
      rw [hc_struct.2.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · exact ⟨2, by simp [xuOffset]⟩
    · have hj' : (chunk c 7).isOne = false := hj
      rw [hc_struct.2.2.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · exact ⟨3, by simp [xuOffset, hxu]⟩
    · have hj' : (chunk c 9).isOne = false := hj
      rw [hc_struct.2.2.2.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · have hj' : (chunk c 10).isOne = false := hj
      rw [hc_struct.2.2.2.2.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · have hj' : (chunk c 11).isOne = false := hj
      rw [hc_struct.2.2.2.2.2.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
  · have hxuf : isXU c = false := Bool.eq_false_iff.mpr hxu
    simp only [hxuf, Bool.not_false, ↓reduceIte] at hc_struct
    interval_cases jv
    · exact ⟨0, by simp [xuOffset]⟩
    · have hj' : (chunk c 1).isOne = false := hj
      rw [hc_struct.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · have hj' : (chunk c 2).isOne = false := hj
      rw [hc_struct.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · have hj' : (chunk c 3).isOne = false := hj
      rw [hc_struct.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · exact ⟨1, by simp [xuOffset]⟩
    · have hj' : (chunk c 5).isOne = false := hj
      rw [hc_struct.2.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · exact ⟨2, by simp [xuOffset]⟩
    · have hj' : (chunk c 7).isOne = false := hj
      rw [hc_struct.2.2.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · have hj' : (chunk c 8).isOne = false := hj
      rw [hc_struct.2.2.2.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · have hj' : (chunk c 9).isOne = false := hj
      rw [hc_struct.2.2.2.2.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)
    · exact ⟨3, by simp [xuOffset, hxuf]⟩
    · have hj' : (chunk c 11).isOne = false := hj
      rw [hc_struct.2.2.2.2.2.2.2.1] at hj'; exact False.elim (Bool.false_ne_true hj'.symm)

private lemma mem_baseNonPow2_of_chk {m : ℕ}
    (h : ((!false) == baseNonPow2.contains m) = true) : m ∈ baseNonPow2 := by
  simpa [List.contains_eq_mem] using h

private lemma tau_surj_of_isOne_false (m : ℕ) (hm : (T0 m).isOne = false) :
    ∃ k, tau k = m := by
  by_cases hm25 : m < 25
  · have hchk := (List.all_eq_true.mp check_lt25) m (List.mem_range.mpr hm25)
    rw [T0_base (by omega)] at hm
    rw [hm] at hchk
    have hmem := mem_baseNonPow2_of_chk hchk
    simp only [baseNonPow2, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  · have hm_ge : 25 ≤ m := by omega
    let c := (m - 1) / 12
    have hc2 : 2 ≤ c := by omega
    have hm_eq : m = 12 * c + 1 + (m - 1) % 12 := by omega
    rw [hm_eq, T0_chunk_eq c ⟨(m - 1) % 12, Nat.mod_lt _ (by decide)⟩] at hm
    rcases chunk_isOne_false_mem hc2 ⟨(m - 1) % 12, Nat.mod_lt _ (by decide)⟩ hm with ⟨r, hr⟩
    refine ⟨4 * (c - 2) + 7 + r.1, ?_⟩
    simp only [tau, if_neg (by omega : ¬ 4 * (c - 2) + 7 + r.1 < 7)]
    have hc' : (4 * (c - 2) + 7 + r.1 - 7) / 4 + 2 = c := by omega
    have hr' : (⟨(4 * (c - 2) + 7 + r.1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r :=
      Fin.ext (by dsimp; omega)
    rw [hc', hr', hr]
    exact hm_eq.symm

private lemma count_add_of_not (P : ℕ → Prop) [DecidablePred P] (a d : ℕ)
    (h : ∀ x, a ≤ x → x < a + d → ¬ P x) :
    Nat.count P (a + d) = Nat.count P a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, if_neg (h (a + d) (by omega) (by omega)), add_zero]
    exact ih (fun x hx1 hx2 => h x hx1 (by omega))

private lemma a_eq_tau (n : ℕ) : a n = tau (n - 1) := by
  classical
  let P : ℕ → Prop := fun m => ¬ ∃ r : ℕ, a354169 m = 2 ^ r
  have hP_iff : ∀ m, P m ↔ (T0 m).isOne = false := by
    intro m
    simp only [P, a354169_eq_T0_val, T0_not_pow2_iff]
  have hP_tau : ∀ k, P (tau k) := fun k => (hP_iff _).mpr (T0_tau_isOne_false k)
  have hcount : ∀ k, Nat.count P (tau k) = k := by
    intro k
    induction k with
    | zero =>
      have h0 : tau 0 = 0 := rfl
      rw [h0, Nat.count_zero]
    | succ k ih =>
      have hlt : tau k < tau (k + 1) := tau_lt_succ k
      have hs : Nat.count P (tau k + 1) = k + 1 := by
        rw [Nat.count_succ, if_pos (hP_tau k), ih]
      have hmid : ∀ x, tau k + 1 ≤ x → x < tau (k + 1) → ¬ P x := by
        intro x hx1 hx2 hPx
        rcases tau_surj_of_isOne_false x ((hP_iff x).mp hPx) with ⟨j, rfl⟩
        have h1 : k < j := tau_strictMono.lt_iff_lt.mp (by omega)
        have h2 : j < k + 1 := tau_strictMono.lt_iff_lt.mp hx2
        omega
      have hadd := count_add_of_not P (tau k + 1) (tau (k + 1) - (tau k + 1)) (fun x hx1 hx2 =>
        hmid x hx1 (by omega))
      have heq : tau k + 1 + (tau (k + 1) - (tau k + 1)) = tau (k + 1) := by omega
      rw [heq, hs] at hadd
      exact hadd
  unfold a
  change Nat.nth P (n - 1) = tau (n - 1)
  conv_lhs => rw [← hcount (n - 1)]
  exact Nat.nth_count (hP_tau (n - 1))

private def cStart (i : ℕ) : ℕ := (F i - 1) / 4

private lemma F_spec {i : ℕ} (hi : 1 ≤ i) :
    (F i % 4 = 1 ∧ 13 ≤ F i ∧ 3 ≤ cStart i ∧ 4 * cStart i + 1 = F i ∧ isXU (cStart i) = true) ∧
    (∀ c, cStart i < c → c < cStart (i + 1) → isXU c = false) ∧
    (F i + 4 * (cStart (i + 1) - cStart i) = F (i + 1)) ∧
    V i = 12 * cStart i + 5 := by
  have hF_eval : ∀ r : ℕ, 1 ≤ r →
      F r % 4 = 1 ∧ 13 ≤ F r ∧ IsXUSet (cStart r) ∧
      ((r % 2 = 1 → cStart r = 2 ^ ((r - 1) / 2 + 2) - 1 ∧ cStart (r + 1) = 3 * 2 ^ ((r - 1) / 2 + 1) - 1) ∧
       (r % 2 = 0 → cStart r = 3 * 2 ^ (r / 2) - 1 ∧ cStart (r + 1) = 2 ^ (r / 2 + 2) - 1)) := by
    intro r hr
    rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm1 : 1 ≤ m := by omega
      have hr_eq : r = (r - 1) + 1 := by omega
      have hFr : F r = 3 * 2 ^ (m + 2) - 3 := by
        conv_lhs => rw [hr_eq, F]
        have hmod : (r - 1 + 1) % 2 = 0 := by omega
        have hdiv : (r - 1 + 1) / 2 + 2 = m + 2 := by omega
        simp only [hmod, hdiv, if_neg (by decide : ¬ (0 : ℕ) = 1)]
      have hFr1 : F (r + 1) = 2 ^ (m + 4) - 3 := by
        rw [F]
        have hmod : (r + 1) % 2 = 1 := by omega
        have hdiv : r / 2 + 4 = m + 4 := by omega
        simp only [hmod, hdiv, ↓reduceIte]
      have h2m : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm1
      have h2m2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
      have h2m4 : 2 ^ (m + 4) = 4 * 2 ^ (m + 2) := by rw [pow_add]; ring
      have hc_eq : cStart r = 3 * 2 ^ m - 1 := by
        unfold cStart; rw [hFr, h2m2]; omega
      have hc1_eq : cStart (r + 1) = 2 ^ (m + 2) - 1 := by
        unfold cStart; rw [hFr1, h2m4]; omega
      have hrmod0 : r / 2 = m := by rw [hm]; omega
      refine ⟨by rw [hFr, h2m2]; omega, by rw [hFr, h2m2]; omega,
        Or.inr ⟨m, hm1, Or.inr hc_eq⟩,
        ⟨fun h => by omega, fun _ => ⟨by rw [hc_eq, hrmod0], by rw [hc1_eq, hrmod0]⟩⟩⟩
    · have hr_eq : r = 2 * m + 1 := hm
      have hFr : F r = 2 ^ (m + 4) - 3 := by
        conv_lhs => rw [hr_eq, F]
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hdiv : (2 * m) / 2 + 4 = m + 4 := by omega
        simp only [hmod, hdiv, ↓reduceIte]
      have hFr1 : F (r + 1) = 3 * 2 ^ (m + 3) - 3 := by
        rw [F]
        have hmod : (r + 1) % 2 = 0 := by omega
        have hdiv : (r + 1) / 2 + 2 = m + 3 := by omega
        simp only [hmod, hdiv, if_neg (by decide : ¬ (0 : ℕ) = 1)]
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have h2m2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
      have h2m4 : 2 ^ (m + 4) = 4 * 2 ^ (m + 2) := by rw [pow_add]; ring
      have h2m3 : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by rw [pow_add]; ring
      have hc_eq : cStart r = 2 ^ (m + 2) - 1 := by
        unfold cStart; rw [hFr, h2m4]; omega
      have hc1_eq : cStart (r + 1) = 3 * 2 ^ (m + 1) - 1 := by
        unfold cStart; rw [hFr1, h2m3]; omega
      have hrmod1 : (r - 1) / 2 = m := by rw [hr_eq]; omega
      refine ⟨by rw [hFr, h2m4, h2m2]; omega, by rw [hFr, h2m4, h2m2]; omega,
        Or.inr ⟨m + 1, by omega, Or.inl hc_eq⟩,
        ⟨fun _ => ⟨by rw [hc_eq, hrmod1], by rw [hc1_eq, hrmod1]⟩, fun h => by omega⟩⟩
  obtain ⟨hmod, h13, hXUSet, hpar1, hpar0⟩ := hF_eval i hi
  obtain ⟨hmod1, h13_1, _, _⟩ := hF_eval (i + 1) (by omega)
  have hc3 : 3 ≤ cStart i := by unfold cStart; omega
  have h4c : 4 * cStart i + 1 = F i := by unfold cStart; omega
  have h4c1 : 4 * cStart (i + 1) + 1 = F (i + 1) := by unfold cStart; omega
  have hxu : isXU (cStart i) = true := (isXU_iff_IsXUSet (cStart i) (by omega)).mpr hXUSet
  have hV : V i = 12 * cStart i + 5 := by
    have hi_eq : i = (i - 1) + 1 := by omega
    rw [hi_eq, V, ← hi_eq, ← h4c]
    omega
  have hdiff : F i + 4 * (cStart (i + 1) - cStart i) = F (i + 1) := by
    have hle : cStart i ≤ cStart (i + 1) := by
      unfold cStart
      rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
      · obtain ⟨hc0, hc1⟩ := hpar0 (by omega)
        have hci : i / 2 = m := by omega
        rw [hci] at hc0 hc1
        have hm1 : 1 ≤ m := by omega
        have h1 : 2 ^ m ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
        unfold cStart at hc0 hc1
        omega
      · obtain ⟨hc0, hc1⟩ := hpar1 (by omega)
        have hci : (i - 1) / 2 = m := by omega
        rw [hci] at hc0 hc1
        have h1 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
        have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
        unfold cStart at hc0 hc1
        omega
    omega
  have hgap : ∀ c, cStart i < c → c < cStart (i + 1) → isXU c = false := by
    intro c hc_lo hc_hi
    by_contra hne
    have hct : isXU c = true := by cases hc_b : isXU c <;> simp_all
    have hset := (isXU_iff_IsXUSet c (by omega)).mp hct
    rcases hset with rfl | ⟨k, hk, hc_pow | hc_3pow⟩
    · omega
    · rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
      · obtain ⟨hc0, hc1⟩ := hpar0 (by omega)
        have hci : i / 2 = m := by omega
        rw [hci] at hc0 hc1
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have h2m2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
        by_cases hkm : k ≤ m
        · have hk_le : 2 ^ (k + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · have hk_ge : 2 ^ (m + 2) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      · obtain ⟨hc0, hc1⟩ := hpar1 (by omega)
        have hci : (i - 1) / 2 = m := by omega
        rw [hci] at hc0 hc1
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        have h2m2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
        have h2m3 : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by rw [pow_add]; ring
        by_cases hkm : k + 1 ≤ m + 2
        · have hk_le : 2 ^ (k + 1) ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) hkm
          omega
        · have hk_ge : 2 ^ (m + 3) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
    · rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
      · obtain ⟨hc0, hc1⟩ := hpar0 (by omega)
        have hci : i / 2 = m := by omega
        rw [hci] at hc0 hc1
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have h2m2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
        by_cases hkm : k ≤ m
        · have hk_le : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hkm
          omega
        · have hk_ge : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      · obtain ⟨hc0, hc1⟩ := hpar1 (by omega)
        have hci : (i - 1) / 2 = m := by omega
        rw [hci] at hc0 hc1
        have h2m1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
        have h2m2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
        by_cases hkm : k ≤ m
        · have hk_le : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hkm
          have h2m_p : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
          omega
        · have hk_ge : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          omega
  exact ⟨⟨hmod, h13, hc3, h4c, hxu⟩, hgap, hdiff, hV⟩

lemma main_proved :
    (∀ n, 1 ≤ n → n ≤ 12 → a n = [0, 5, 9, 13, 15, 19, 21, 25, 29, 31, 33, 37].getD (n - 1) 0) ∧
    (∀ n i j : ℕ, 13 ≤ n → F i ≤ n → n < F (i + 1) → n = F i + j →
      a n = V i + f j) := by
  refine ⟨?_, ?_⟩
  · intro n hn1 hn12
    rw [a_eq_tau n]
    interval_cases n <;> decide
  · intro n i j hn13 hlo hhi hadd
    have hi1 : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      rw [hi0] at hhi
      have hF1 : F (0 + 1) = 13 := by decide
      omega
    obtain ⟨⟨_, hFi13, hc3, h4c, hxu_i⟩, hgap, hdiff, hVi⟩ := F_spec hi1
    rw [a_eq_tau n]
    have hn_ge : 7 ≤ n - 1 := by omega
    simp only [tau, if_neg (by omega : ¬ n - 1 < 7)]
    by_cases hj3 : j ≤ 3
    · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl
      · have hc : (n - 1 - 7) / 4 + 2 = cStart i := by omega
        have hr : (⟨(n - 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 1 := by
          ext; simp only [Fin.val_one]; omega
        rw [hc, hr, xuOffset, hVi]; rfl
      · have hc : (n - 1 - 7) / 4 + 2 = cStart i := by omega
        have hr : (⟨(n - 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 2 := by
          ext; simp only [Fin.val_two]; omega
        rw [hc, hr, xuOffset, hVi]; rfl
      · have hc : (n - 1 - 7) / 4 + 2 = cStart i := by omega
        have hr : (⟨(n - 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 3 :=
          Fin.ext (by dsimp; omega)
        rw [hc, hr, xuOffset, hxu_i, if_pos rfl, hVi]; rfl
      · have hc : (n - 1 - 7) / 4 + 2 = cStart i + 1 := by omega
        have hr : (⟨(n - 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := by
          ext; simp only [Fin.val_zero]; omega
        rw [hc, hr, xuOffset, hVi]; rfl
    · have hj4 : 4 ≤ j := by omega
      set q := (j - 3) / 4
      set r := (j - 3) % 4
      have hc : (n - 1 - 7) / 4 + 2 = cStart i + 1 + q := by omega
      have hr_mod : (n - 1 - 7) % 4 = r := by omega
      have hf_not3 : ¬ j ≤ 3 := by omega
      simp only [f, if_neg hf_not3]
      have hrm : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hrm with h0 | h1 | h2 | h3
      · have hr_fin : (⟨(n - 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := by
          ext; simp [hr_mod, h0]
        have hodd_j : ¬ Even j := by
          rw [Nat.even_iff]; omega
        rw [hc, hr_fin, xuOffset, if_neg hodd_j, hVi]
        omega
      · have hlt_next : cStart i + 1 + q < cStart (i + 1) := by omega
        have hlo_prev : cStart i < cStart i + 1 + q := by omega
        have hxuf := hgap _ hlo_prev hlt_next
        have hr_fin : (⟨(n - 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 1 := by
          ext; simp only [Fin.val_one]; omega
        have heven_j : Even j := by
          rw [Nat.even_iff]; omega
        rw [hc, hr_fin, hxuf, xuOffset, if_pos heven_j, hVi]
        omega
      · have hlt_next : cStart i + 1 + q < cStart (i + 1) := by omega
        have hlo_prev : cStart i < cStart i + 1 + q := by omega
        have hxuf := hgap _ hlo_prev hlt_next
        have hr_fin : (⟨(n - 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 2 := by
          ext; simp only [Fin.val_two]; omega
        have hodd_j : ¬ Even j := by
          rw [Nat.even_iff]; omega
        rw [hc, hr_fin, hxuf, xuOffset, if_neg hodd_j, hVi]
        omega
      · have hlt_next : cStart i + 1 + q < cStart (i + 1) := by omega
        have hlo_prev : cStart i < cStart i + 1 + q := by omega
        have hxuf := hgap _ hlo_prev hlt_next
        have hr_fin : (⟨(n - 1 - 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 3 :=
          Fin.ext (by dsimp; omega)
        have heven_j : Even j := by
          rw [Nat.even_iff]; omega
        rw [hc, hr_fin, hxuf, xuOffset, if_pos heven_j, hVi]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

end ProofA354798

theorem OMA.solution : type_of% @OMA.S_oeis_a354798.main :=
  ProofA354798.main_proved
