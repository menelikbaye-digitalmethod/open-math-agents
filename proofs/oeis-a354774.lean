import OMAStatements.S_oeis_a354774
import Mathlib

namespace A354774Proof

inductive Term : Type
  | zero : Term
  | one : ℕ → Term
  | two : ℕ → ℕ → Term
  deriving DecidableEq

def Term.val : Term → ℕ
  | .zero => 0
  | .one e => 2 ^ e
  | .two a b => 2 ^ a + 2 ^ b

def Term.wf : Term → Bool
  | .zero => true
  | .one _ => true
  | .two a b => decide (a < b)

def Term.hasBit : Term → ℕ → Bool
  | .zero, _ => false
  | .one e, k => decide (e = k)
  | .two a b, k => decide (a = k) || decide (b = k)

def Term.e1 : Term → ℕ
  | .zero => 0
  | .one e => e
  | .two _ b => b

def Term.e0 : Term → ℕ
  | .two a _ => a
  | _ => 0

def Term.isTwo : Term → Bool
  | .two _ _ => true
  | _ => false

def Term.isOne : Term → Bool
  | .one _ => true
  | _ => false

def Term.bits : Term → List ℕ
  | .zero => []
  | .one e => [e]
  | .two a b => [a, b]

def Term.disjoint : Term → Term → Bool
  | .zero, _ => true
  | _, .zero => true
  | .one e, .one f => decide (e ≠ f)
  | .one e, .two a b => decide (e ≠ a) && decide (e ≠ b)
  | .two a b, .one e => decide (a ≠ e) && decide (b ≠ e)
  | .two a b, .two c d =>
    decide (a ≠ c) && decide (a ≠ d) && decide (b ≠ c) && decide (b ≠ d)

lemma hasBit_iff_mem_bits (t : Term) (k : ℕ) : t.hasBit k = true ↔ k ∈ t.bits := by
  cases t <;> simp [Term.hasBit, Term.bits] <;> omega

lemma disjoint_iff_hasBit (t1 t2 : Term) :
    t1.disjoint t2 = true ↔ ∀ k, ¬ (t1.hasBit k = true ∧ t2.hasBit k = true) := by
  cases t1 <;> cases t2 <;> simp [Term.disjoint, Term.hasBit] <;> grind

lemma testBit_val (t : Term) (ht : t.wf = true) (k : ℕ) :
    t.val.testBit k = t.hasBit k := by
  cases t with
  | zero => simp [Term.val, Term.hasBit]
  | one e => simp [Term.val, Term.hasBit, Nat.testBit_two_pow]
  | two a b =>
    have hab : a < b := by simpa [Term.wf] using ht
    have hlt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hab
    have hadd : 2 ^ a + 2 ^ b = 2 ^ b * 1 + 2 ^ a := by omega
    rw [Term.val, hadd, Nat.two_pow_add_eq_or_of_lt hlt, Nat.testBit_lor]
    simp [Nat.testBit_two_pow, Term.hasBit, Bool.or_comm]

lemma val_lt_pow_succ_e1 (t : Term) (ht : t.wf = true) (ht0 : t ≠ .zero) :
    t.val < 2 ^ (t.e1 + 1) := by
  cases t with
  | zero => exact absurd rfl ht0
  | one e =>
    simpa [Term.val, Term.e1] using Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self e)
  | two a b =>
    have hab : a < b := by simpa [Term.wf] using ht
    have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hab
    have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    simp [Term.val, Term.e1]
    omega

lemma pow_e1_le_val (t : Term) (ht0 : t ≠ .zero) : 2 ^ t.e1 ≤ t.val := by
  cases t with
  | zero => exact absurd rfl ht0
  | one e => simp [Term.val, Term.e1]
  | two a b => simp [Term.val, Term.e1]

lemma log2_val_eq_e1 (t : Term) (ht : t.wf = true) (ht0 : t ≠ .zero) :
    Nat.log 2 t.val = t.e1 := by
  rw [Nat.log_eq_iff (Or.inr ⟨by omega, by
    cases t with
    | zero => exact absurd rfl ht0
    | one e => simp [Term.val]
    | two a b => simp [Term.val]⟩)]
  exact ⟨pow_e1_le_val t ht0, val_lt_pow_succ_e1 t ht ht0⟩

lemma val_inj {t1 t2 : Term} (h1 : t1.wf = true) (h2 : t2.wf = true)
    (heq : t1.val = t2.val) : t1 = t2 := by
  cases t1 with
  | zero =>
    cases t2 with
    | zero => rfl
    | one f => have := Nat.pow_pos (a := 2) (n := f) (by omega); simp [Term.val] at heq; omega
    | two c d =>
      have := Nat.pow_pos (a := 2) (n := c) (by omega)
      have := Nat.pow_pos (a := 2) (n := d) (by omega)
      simp [Term.val] at heq; omega
  | one e =>
    cases t2 with
    | zero => simp [Term.val] at heq
    | one f =>
      have hl : Nat.log 2 (Term.one e).val = Nat.log 2 (Term.one f).val := congrArg (Nat.log 2) heq
      rw [log2_val_eq_e1 _ h1 (by simp), log2_val_eq_e1 _ h2 (by simp)] at hl
      simp [Term.e1] at hl
      subst hl; rfl
    | two c d =>
      exfalso
      have hl : Nat.log 2 (Term.one e).val = Nat.log 2 (Term.two c d).val := congrArg (Nat.log 2) heq
      rw [log2_val_eq_e1 _ h1 (by simp), log2_val_eq_e1 _ h2 (by simp)] at hl
      simp [Term.e1] at hl
      subst hl
      simp [Term.val] at heq
  | two a b =>
    cases t2 with
    | zero => simp [Term.val] at heq
    | one f =>
      exfalso
      have hl : Nat.log 2 (Term.two a b).val = Nat.log 2 (Term.one f).val := congrArg (Nat.log 2) heq
      rw [log2_val_eq_e1 _ h1 (by simp), log2_val_eq_e1 _ h2 (by simp)] at hl
      simp [Term.e1] at hl
      subst hl
      simp [Term.val] at heq
    | two c d =>
      have hl : Nat.log 2 (Term.two a b).val = Nat.log 2 (Term.two c d).val := congrArg (Nat.log 2) heq
      rw [log2_val_eq_e1 _ h1 (by simp), log2_val_eq_e1 _ h2 (by simp)] at hl
      simp [Term.e1] at hl
      subst hl
      simp [Term.val] at heq
      subst heq; rfl

lemma disjoint_iff_land {t1 t2 : Term} (h1 : t1.wf = true) (h2 : t2.wf = true) :
    t1.val &&& t2.val = 0 ↔ t1.disjoint t2 = true := by
  rw [disjoint_iff_hasBit]
  constructor
  · intro h k ⟨hk1, hk2⟩
    have hk := congrArg (fun x => Nat.testBit x k) h
    rw [Nat.testBit_land, testBit_val t1 h1 k, testBit_val t2 h2 k, hk1, hk2] at hk
    simp at hk
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, Nat.testBit_land, testBit_val t1 h1 k, testBit_val t2 h2 k]
    by_cases hk1 : t1.hasBit k = true
    · by_cases hk2 : t2.hasBit k = true
      · exact absurd ⟨hk1, hk2⟩ (h k)
      · simp [hk1, Bool.eq_false_iff.mpr hk2]
    · simp [Bool.eq_false_iff.mpr hk1]

lemma land_hasBit_eq_false {m : ℕ} {t : Term} (ht : t.wf = true)
    (hland : m &&& t.val = 0) {k : ℕ} (hm : m.testBit k = true) : t.hasBit k = false := by
  have hk := congrArg (fun x => Nat.testBit x k) hland
  rw [Nat.testBit_land, Nat.zero_testBit, testBit_val t ht k, hm, Bool.true_and] at hk
  exact hk

lemma isSumTwoPow2_iff_isTwo (t : Term) (ht : t.wf = true) :
    OMA.S_oeis_a354774.isSumTwoPow2 t.val ↔ t.isTwo = true := by
  constructor
  · rintro ⟨i, j, hij, hm⟩
    have htwf : (Term.two i j).wf = true := by simpa [Term.wf] using hij
    have heq : t = Term.two i j := val_inj ht htwf hm
    subst heq; rfl
  · intro h
    cases t with
    | zero => simp [Term.isTwo] at h
    | one _ => simp [Term.isTwo] at h
    | two a b =>
      have hab : a < b := by simpa [Term.wf] using ht
      exact ⟨a, b, hab, rfl⟩

lemma bits_subset_list :
    ∀ m (S : List ℕ), (∀ k, m.testBit k = true → k ∈ S) →
      ∃ T : List ℕ, T.Nodup ∧ (∀ x ∈ T, x ∈ S) ∧ m = (T.map (2 ^ ·)).sum := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hm
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨[], List.nodup_nil, by simp, by simp⟩
    · set b := Nat.log 2 m
      have hb_le : 2 ^ b ≤ m := Nat.pow_log_le_self 2 hm0
      have q13 : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) m
      set m' := m - 2 ^ b
      have hm'_lt_pow : m' < 2 ^ b := by
        have : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
        omega
      have hm_eq : m = 2 ^ b * 1 + m' := by omega
      have hbit_m : ∀ k, m.testBit k = (decide (b = k) || m'.testBit k) := by
        intro k
        conv_lhs => rw [hm_eq, Nat.two_pow_add_eq_or_of_lt hm'_lt_pow, Nat.testBit_lor, mul_one,
          Nat.testBit_two_pow]
      have hb_in : b ∈ S := hm b (by rw [hbit_m b]; simp)
      have hm'_lt : m' < m := by
        have := Nat.pow_pos (a := 2) (n := b) (by omega)
        omega
      have hm'_bits : ∀ k, m'.testBit k = true → k ∈ S := by
        intro k hk
        exact hm k (by rw [hbit_m k, hk]; simp)
      obtain ⟨T, hT_nodup, hT_sub, hT_sum⟩ := ih m' hm'_lt S hm'_bits
      have hb_not_T : b ∉ T := by
        intro hbT
        have hpow_le : 2 ^ b ≤ (T.map (2 ^ ·)).sum := by
          exact List.single_le_sum (by simp) (2 ^ b) (List.mem_map.mpr ⟨b, hbT, rfl⟩)
        omega
      refine ⟨b :: T, List.nodup_cons.mpr ⟨hb_not_T, hT_nodup⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxT
        · exact hb_in
        · exact hT_sub x hxT
      · rw [List.map_cons, List.sum_cons, ← hT_sum]
        omega

lemma sum_mem_nil {m : ℕ} (hm : ∀ k, m.testBit k = true → k ∈ ([] : List ℕ)) : m = 0 := by
  obtain ⟨T, _, hsub, hsum⟩ := bits_subset_list m [] hm
  cases T with
  | nil => simp [hsum]
  | cons x _ => exact absurd (hsub x (by simp)) (by simp)

lemma sum_mem_one {m a : ℕ} (hm : ∀ k, m.testBit k = true → k ∈ [a]) :
    m = 0 ∨ m = 2 ^ a := by
  obtain ⟨T, hnd, hsub, hsum⟩ := bits_subset_list m [a] hm
  match T with
  | [] => left; simp [hsum]
  | [x] =>
    have hx : x = a := by simpa using hsub x (by simp)
    right; subst hx; simp [hsum]
  | x :: y :: _ =>
    exfalso
    have hx : x = a := by simpa using hsub x (by simp)
    have hy : y = a := by simpa using hsub y (by simp)
    rw [List.nodup_cons] at hnd
    exact hnd.1 (by simp [hx, hy])

lemma sum_mem_two {m a b : ℕ} (hm : ∀ k, m.testBit k = true → k ∈ [a, b]) :
    m = 0 ∨ m = 2 ^ a ∨ m = 2 ^ b ∨ m = 2 ^ a + 2 ^ b := by
  obtain ⟨T, hnd, hsub, hsum⟩ := bits_subset_list m [a, b] hm
  match T with
  | [] => left; simp [hsum]
  | [x] =>
    have hx : x = a ∨ x = b := by simpa using hsub x (by simp)
    rcases hx with rfl | rfl <;> simp [hsum]
  | [x, y] =>
    have hx : x = a ∨ x = b := by simpa using hsub x (by simp)
    have hy : y = a ∨ y = b := by simpa using hsub y (by simp)
    have hxy : x ≠ y := by rw [List.nodup_cons] at hnd; intro h; exact hnd.1 (by simp [h])
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · right; right; right; simp [hsum]
    · right; right; right; simp [hsum, Nat.add_comm]
    · exact absurd rfl hxy
  | x :: y :: z :: _ =>
    exfalso
    have hx := hsub x (by simp); have hy := hsub y (by simp); have hz := hsub z (by simp)
    simp at hx hy hz hnd
    omega

lemma sum_mem_three {m a b c : ℕ} (hm : ∀ k, m.testBit k = true → k ∈ [a, b, c]) :
    m = 0 ∨ m = 2 ^ a ∨ m = 2 ^ b ∨ m = 2 ^ c ∨
    m = 2 ^ a + 2 ^ b ∨ m = 2 ^ a + 2 ^ c ∨ m = 2 ^ b + 2 ^ c ∨
    m = 2 ^ a + 2 ^ b + 2 ^ c := by
  obtain ⟨T, hnd, hsub, hsum⟩ := bits_subset_list m [a, b, c] hm
  match T with
  | [] => left; simp [hsum]
  | [x] =>
    have hx := hsub x (by simp); simp at hx
    rcases hx with rfl | rfl | rfl <;> simp [hsum]
  | [x, y] =>
    have hx := hsub x (by simp); have hy := hsub y (by simp)
    simp at hx hy hnd
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · omega
    · right; right; right; right; left; simp [hsum]
    · right; right; right; right; right; left; simp [hsum]
    · right; right; right; right; left; simp [hsum, Nat.add_comm]
    · omega
    · right; right; right; right; right; right; left; simp [hsum]
    · right; right; right; right; right; left; simp [hsum, Nat.add_comm]
    · right; right; right; right; right; right; left; simp [hsum, Nat.add_comm]
    · omega
  | [x, y, z] =>
    have hx := hsub x (by simp); have hy := hsub y (by simp); have hz := hsub z (by simp)
    simp at hx hy hz hnd
    right; right; right; right; right; right; right
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> first | omega | (simp [hsum]; try omega)
  | x :: y :: z :: w :: _ =>
    exfalso
    have hx := hsub x (by simp); have hy := hsub y (by simp)
    have hz := hsub z (by simp); have hw := hsub w (by simp)
    simp at hx hy hz hw hnd
    omega

def isPow2or3Pow2Aux : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    if x = 1 ∨ x = 3 then true
    else if x % 2 = 0 ∧ 0 < x then isPow2or3Pow2Aux fuel (x / 2)
    else false

def q9 (x : ℕ) : Bool := isPow2or3Pow2Aux x x

def isXu (q : ℕ) : Bool := q9 (q + 1)

lemma isPow2or3Pow2Aux_iff : ∀ fuel x : ℕ, x ≤ fuel →
    (isPow2or3Pow2Aux fuel x = true ↔ (∃ a : ℕ, x = 2 ^ a) ∨ (∃ a : ℕ, x = 3 * 2 ^ a)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this
    simp only [isPow2or3Pow2Aux, Bool.false_eq_true, false_iff]
    rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · have := Nat.pow_pos (a := 2) (n := a) (by omega); omega
    · have := Nat.pow_pos (a := 2) (n := a) (by omega); omega
  | succ fuel ih =>
    intro x hx
    simp only [isPow2or3Pow2Aux]
    split_ifs with h13 hev
    · simp only [true_iff]
      rcases h13 with rfl | rfl
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
    · have hle : x / 2 ≤ fuel := by omega
      rw [ih (x / 2) hle]
      constructor
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · exact Or.inl ⟨a + 1, by rw [pow_succ']; omega⟩
        · exact Or.inr ⟨a + 1, by rw [pow_succ']; omega⟩
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · cases a with
          | zero => simp at ha; omega
          | succ a' => exact Or.inl ⟨a', by rw [pow_succ'] at ha; omega⟩
        · cases a with
          | zero => simp at ha; omega
          | succ a' => exact Or.inr ⟨a', by rw [pow_succ'] at ha; omega⟩
    · simp only [false_iff]
      rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · cases a with
        | zero => simp at ha; omega
        | succ a' =>
          have hp := Nat.pow_pos (a := 2) (n := a') (by omega)
          have hmul : 2 ^ (a' + 1) = 2 * 2 ^ a' := by ring
          rw [hmul] at ha; omega
      · cases a with
        | zero => simp at ha; omega
        | succ a' =>
          have hp := Nat.pow_pos (a := 2) (n := a') (by omega)
          have hmul : 2 ^ (a' + 1) = 2 * 2 ^ a' := by ring
          rw [hmul] at ha; omega

lemma isPow2or3Pow2_iff (x : ℕ) :
    q9 x = true ↔ (∃ a : ℕ, x = 2 ^ a) ∨ (∃ a : ℕ, x = 3 * 2 ^ a) :=
  isPow2or3Pow2Aux_iff x x le_rfl

lemma isPow2or3Pow2_four_mul (x : ℕ) : q9 (4 * x) = q9 x := by
  apply Bool.eq_iff_iff.mpr
  rw [isPow2or3Pow2_iff, isPow2or3Pow2_iff]
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | ha2
      · simp at ha; try omega
      · simp at ha; try omega
      · refine Or.inl ⟨a - 2, ?_⟩
        rw [show a = (a - 2) + 2 by omega, pow_add] at ha
        norm_num at ha; omega
    · rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | ha2
      · simp at ha; try omega
      · simp at ha; try omega
      · refine Or.inr ⟨a - 2, ?_⟩
        rw [show a = (a - 2) + 2 by omega, pow_add] at ha
        norm_num at ha; omega
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact Or.inl ⟨a + 2, by rw [pow_add]; norm_num; omega⟩
    · exact Or.inr ⟨a + 2, by rw [pow_add]; norm_num; omega⟩

lemma isXu_iff (q : ℕ) :
    isXu q = true ↔ (∃ a : ℕ, q + 1 = 2 ^ a) ∨ (∃ a : ℕ, q + 1 = 3 * 2 ^ a) :=
  isPow2or3Pow2_iff (q + 1)

lemma isXu_two_mul (m : ℕ) (hm : 2 ≤ m) : isXu (2 * m) = false := by
  by_contra h
  rw [Bool.not_eq_false, isXu_iff] at h
  rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
  · cases a with
    | zero => simp at ha; omega
    | succ a' => rw [pow_succ'] at ha; omega
  · cases a with
    | zero => simp at ha; omega
    | succ a' => rw [pow_succ'] at ha; omega

lemma isXu_two_mul_add_one (m : ℕ) : isXu (2 * m + 1) = isXu m := by
  apply Bool.eq_iff_iff.mpr
  rw [isXu_iff, isXu_iff]
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · cases a with
      | zero => simp at ha
      | succ a' => exact Or.inl ⟨a', by rw [pow_succ'] at ha; omega⟩
    · cases a with
      | zero => simp at ha
      | succ a' => exact Or.inr ⟨a', by rw [pow_succ'] at ha; omega⟩
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact Or.inl ⟨a + 1, by rw [pow_succ']; omega⟩
    · exact Or.inr ⟨a + 1, by rw [pow_succ']; omega⟩

lemma isXu_ge_eight {q : ℕ} (hq : 8 ≤ q) (hx : isXu q = true) : q % 2 = 1 ∧ 11 ≤ q := by
  have hmod : q % 2 = 1 := by
    by_contra hne
    have hq2 : q = 2 * (q / 2) := by omega
    have hf : isXu q = false := by rw [hq2]; exact isXu_two_mul (q / 2) (by omega)
    rw [hf] at hx; simp at hx
  refine ⟨hmod, ?_⟩
  by_contra hlt
  have hq9 : q = 9 := by omega
  subst hq9
  have hf : isXu 9 = false := by decide
  rw [hf] at hx; simp at hx

def q11 : ℕ → Term
  | 0 => .zero | 1 => .one 0 | 2 => .one 1 | 3 => .one 2 | 4 => .one 3 | 5 => .two 0 1 
  | 6 => .one 4 | 7 => .one 5 | 8 => .one 6 | 9 => .two 2 3 | 10 => .one 7 | 11 => .one 8 
  | 12 => .one 9 | 13 => .two 0 4 | 14 => .one 10 | 15 => .two 1 5 | 16 => .one 11 | 17 => .one 12 
  | 18 => .one 13 | 19 => .two 2 6 | 20 => .one 14 | 21 => .two 3 7 | 22 => .one 15 | 23 => .one 16 
  | 24 => .one 17 | 25 => .two 8 9 | 26 => .one 18 | 27 => .one 19 | 28 => .one 20 | 29 => .two 0 10 
  | 30 => .one 21 | 31 => .two 1 4 | 32 => .one 22 | 33 => .two 5 11 | 34 => .one 23 | 35 => .one 24 
  | 36 => .one 25 | 37 => .two 12 13 | 38 => .one 26 | 39 => .one 27 | 40 => .one 28 | 41 => .two 2 14 
  | 42 => .one 29 | 43 => .two 3 6 | 44 => .one 30 | 45 => .two 7 15 | 46 => .one 31 | 47 => .one 32 
  | 48 => .one 33 | 49 => .two 16 17 | 50 => .one 34 | 51 => .one 35 | 52 => .one 36 | 53 => .two 8 18 
  | 54 => .one 37 | 55 => .two 9 19 | 56 => .one 38 | 57 => .one 39 | 58 => .one 40 | 59 => .two 0 20 
  | 60 => .one 41 | 61 => .two 10 21 | 62 => .one 42 | 63 => .one 43 | 64 => .one 44 | 65 => .two 1 22 
  | 66 => .one 45 | 67 => .two 4 5 | 68 => .one 46 | 69 => .two 11 23 | 70 => .one 47 | 71 => .one 48 
  | 72 => .one 49 | 73 => .two 24 25 | 74 => .one 50 | 75 => .one 51 | 76 => .one 52 | 77 => .two 12 26 
  | 78 => .one 53 | 79 => .two 13 27 | 80 => .one 54 | 81 => .one 55 | 82 => .one 56 | 83 => .two 2 28 
  | 84 => .one 57 | 85 => .two 14 29 | 86 => .one 58 | 87 => .one 59 | 88 => .one 60 | 89 => .two 3 30 
  | 90 => .one 61 | 91 => .two 6 7 | 92 => .one 62 | 93 => .two 15 31 | 94 => .one 63 | 95 => .one 64 
  | 96 => .one 65 
  | _ => .zero

def initE : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 4 | 7 => 5 | 8 => 6 | 9 => 7 
  | 10 => 7 | 11 => 8 | 12 => 9 | 13 => 10 | 14 => 10 | 15 => 11 | 16 => 11 | 17 => 12 | 18 => 13 | 19 => 14 
  | 20 => 14 | 21 => 15 | 22 => 15 | 23 => 16 | 24 => 17 | 25 => 18 | 26 => 18 | 27 => 19 | 28 => 20 | 29 => 21 
  | 30 => 21 | 31 => 22 | 32 => 22 | 33 => 23 | 34 => 23 | 35 => 24 | 36 => 25 | 37 => 26 | 38 => 26 | 39 => 27 
  | 40 => 28 | 41 => 29 | 42 => 29 | 43 => 30 | 44 => 30 | 45 => 31 | 46 => 31 | 47 => 32 | 48 => 33 | 49 => 34 
  | 50 => 34 | 51 => 35 | 52 => 36 | 53 => 37 | 54 => 37 | 55 => 38 | 56 => 38 | 57 => 39 | 58 => 40 | 59 => 41 
  | 60 => 41 | 61 => 42 | 62 => 42 | 63 => 43 | 64 => 44 | 65 => 45 | 66 => 45 | 67 => 46 | 68 => 46 | 69 => 47 
  | 70 => 47 | 71 => 48 | 72 => 49 | 73 => 50 | 74 => 50 | 75 => 51 | 76 => 52 | 77 => 53 | 78 => 53 | 79 => 54 
  | 80 => 54 | 81 => 55 | 82 => 56 | 83 => 57 | 84 => 57 | 85 => 58 | 86 => 58 | 87 => 59 | 88 => 60 | 89 => 61 
  | 90 => 61 | 91 => 62 | 92 => 62 | 93 => 63 | 94 => 63 | 95 => 64 | 96 => 65 
  | _ => 66

def initFree : ℕ → List ℕ
  | 0 => [] | 1 => [] | 2 => [] | 3 => [0] | 4 => [0] 
  | 5 => [0, 1] | 6 => [] | 7 => [2] | 8 => [2] | 9 => [2, 3] 
  | 10 => [] | 11 => [0, 1] | 12 => [0, 1] | 13 => [0, 1, 4] | 14 => [1] 
  | 15 => [1, 5] | 16 => [] | 17 => [6] | 18 => [6] | 19 => [2, 3, 6] 
  | 20 => [3] | 21 => [3, 7] | 22 => [] | 23 => [8] | 24 => [8] 
  | 25 => [8, 9] | 26 => [] | 27 => [0, 4] | 28 => [0, 4] | 29 => [0, 4, 10] 
  | 30 => [4] | 31 => [1, 4, 5] | 32 => [5] | 33 => [5, 11] | 34 => [] 
  | 35 => [12] | 36 => [12] | 37 => [12, 13] | 38 => [] | 39 => [2, 6] 
  | 40 => [2, 6] | 41 => [2, 6, 14] | 42 => [6] | 43 => [3, 6, 7] | 44 => [7] 
  | 45 => [7, 15] | 46 => [] | 47 => [16] | 48 => [16] | 49 => [16, 17] 
  | 50 => [] | 51 => [8, 9] | 52 => [8, 9] | 53 => [8, 9, 18] | 54 => [9] 
  | 55 => [9, 19] | 56 => [] | 57 => [20] | 58 => [20] | 59 => [0, 10, 20] 
  | 60 => [10] | 61 => [10, 21] | 62 => [] | 63 => [1, 4] | 64 => [1, 4] 
  | 65 => [1, 4, 22] | 66 => [4] | 67 => [4, 5, 11] | 68 => [11] | 69 => [11, 23] 
  | 70 => [] | 71 => [24] | 72 => [24] | 73 => [24, 25] | 74 => [] 
  | 75 => [12, 13] | 76 => [12, 13] | 77 => [12, 13, 26] | 78 => [13] | 79 => [13, 27] 
  | 80 => [] | 81 => [28] | 82 => [28] | 83 => [2, 14, 28] | 84 => [14] 
  | 85 => [14, 29] | 86 => [] | 87 => [3, 6] | 88 => [3, 6] | 89 => [3, 6, 30] 
  | 90 => [6] | 91 => [6, 7, 15] | 92 => [15] | 93 => [15, 31] | 94 => [] 
  | 95 => [32] | 96 => [32] 
  | _ => []

def checkInitFast : Bool :=
  (List.range 97).all (fun i =>
    let ti := q11 i
    let ei := initE i
    let fi := initFree i
    ti.wf &&
    fi.all (fun b => decide (b < ei)) &&
    (i == 0 || (if ti.isOne then decide (ti.e1 = ei) else decide (ti.e1 < ei))) &&
    ((List.range i).all (fun j => decide (ti ≠ q11 j))) &&
    (if i == 0 then decide (ti = .zero && ei = 0 && fi = [])
     else if i % 2 == 1 then
       match ti with
       | .one e => decide (e = ei && initE (i + 1) = ei + 1 && initFree (i + 1) = fi)
       | .two a b =>
         decide (a ∈ fi && b ∈ fi && a < b && initE (i + 1) = ei) &&
         (if i == 95 then true else
           fi.all (fun x => decide ((x ∈ initFree (i + 1)) ↔ (x ∈ fi ∧ x ≠ a ∧ x ≠ b))) &&
           (initFree (i + 1)).all (fun x => decide (x ∈ fi && x ≠ a && x ≠ b)))
       | .zero => false
     else
       match ti with
       | .one e =>
         decide (e = ei && initE (i + 1) = ei + 1) &&
         (if i == 96 then true else
           (initFree (i + 1)).all (fun x => decide (x ∈ fi ∨ x ∈ (q11 (i / 2)).bits)) &&
           fi.all (fun x => decide (x ∈ initFree (i + 1))) &&
           (q11 (i / 2)).bits.all (fun x => decide (x ∈ initFree (i + 1))))
       | _ => false) &&
    (if i == 0 then true else
      match fi with
      | [] => true
      | [_] => true
      | [a, b] =>
        decide (a < b) &&
        (decide (ti = .two a b) ||
          (ti.isOne && (List.range i).any (fun j => decide (q11 j = .two a b))))
      | [a, b, c] =>
        decide (a < b && b < c) &&
        (decide (ti = .two a b) ||
          (decide (ti = .two a c) && (List.range i).any (fun j => decide (q11 j = .two a b))))
      | _ => false))

lemma check_init_fast : checkInitFast = true := by decide

def seq (n : ℕ) : Term :=
  if _h : n < 97 then q11 n
  else
    let q := (n - 1) / 12
    let r := (n - 1) % 12
    let m := q / 2
    if q % 2 = 0 then
      match r with
      | 0 => .two (if isXu (m - 1) then 8 * m else 4 * m) (8 * m + 1)
      | 1 => .one (16 * m + 2)
      | 2 => .one (16 * m + 3)
      | 3 => .one (16 * m + 4)
      | 4 => .two (seq (12 * m + 1)).e0 (8 * m + 2)
      | 5 => .one (16 * m + 5)
      | 6 => .two (seq (12 * m + 1)).e1 (8 * m + 3)
      | 7 => .one (16 * m + 6)
      | 8 => .one (16 * m + 7)
      | 9 => .one (16 * m + 8)
      | 10 => .two (seq (12 * m + 5)).e0 (8 * m + 4)
      | _ => .one (16 * m + 9)
    else if ! isXu q then
      match r with
      | 0 => .two (seq (12 * m + 5)).e1 (8 * m + 5)
      | 1 => .one (16 * m + 10)
      | 2 => .one (16 * m + 11)
      | 3 => .one (16 * m + 12)
      | 4 => .two (seq (12 * m + 7)).e0 (8 * m + 6)
      | 5 => .one (16 * m + 13)
      | 6 => .two (seq (12 * m + 7)).e1 (8 * m + 7)
      | 7 => .one (16 * m + 14)
      | 8 => .one (16 * m + 15)
      | 9 => .one (16 * m + 16)
      | 10 => .two (seq (12 * m + 11)).e0 (8 * m + 8)
      | _ => .one (16 * m + 17)
    else
      match r with
      | 0 => .two (seq (12 * m + 5)).e1 (8 * m + 5)
      | 1 => .one (16 * m + 10)
      | 2 => .one (16 * m + 11)
      | 3 => .one (16 * m + 12)
      | 4 => .two (seq (12 * m + 7)).e0 (8 * m + 6)
      | 5 => .one (16 * m + 13)
      | 6 => .two (seq (12 * m + 7)).e1 (seq (12 * m + 9)).e1
      | 7 => .one (16 * m + 14)
      | 8 => .two (seq (12 * m + 9)).e0 (8 * m + 7)
      | 9 => .one (16 * m + 15)
      | 10 => .one (16 * m + 16)
      | _ => .one (16 * m + 17)
termination_by n
decreasing_by all_goals omega

def xuW1Offset : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3
  | 6 => 4 | 7 => 4 | 8 => 5 | 9 => 5 | 10 => 6 | _ => 7

def vwW1Offset : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3
  | 6 => 4 | 7 => 4 | 8 => 5 | 9 => 6 | 10 => 7 | _ => 7

def q12 (n : ℕ) : ℕ :=
  if n < 97 then initE n
  else
    let q := (n - 1) / 12
    let r := (n - 1) % 12
    8 * q + 2 + (if isXu q then xuW1Offset r else vwW1Offset r)

def q6 (n : ℕ) : List ℕ :=
  if n < 97 then initFree n
  else
    let q := (n - 1) / 12
    let r := (n - 1) % 12
    let m := q / 2
    if q % 2 = 0 then
      match r with
      | 0 => [if isXu (m - 1) then 8 * m else 4 * m, 8 * m + 1]
      | 1 => []
      | 2 => [(seq (12 * m + 1)).e0, (seq (12 * m + 1)).e1]
      | 3 => [(seq (12 * m + 1)).e0, (seq (12 * m + 1)).e1]
      | 4 => [(seq (12 * m + 1)).e0, (seq (12 * m + 1)).e1, 8 * m + 2]
      | 5 => [(seq (12 * m + 1)).e1]
      | 6 => [(seq (12 * m + 1)).e1, 8 * m + 3]
      | 7 => []
      | 8 => [8 * m + 4]
      | 9 => [8 * m + 4]
      | 10 => [(seq (12 * m + 5)).e0, (seq (12 * m + 5)).e1, 8 * m + 4]
      | _ => [(seq (12 * m + 5)).e1]
    else if ! isXu q then
      match r with
      | 0 => [(seq (12 * m + 5)).e1, 8 * m + 5]
      | 1 => []
      | 2 => [(seq (12 * m + 7)).e0, (seq (12 * m + 7)).e1]
      | 3 => [(seq (12 * m + 7)).e0, (seq (12 * m + 7)).e1]
      | 4 => [(seq (12 * m + 7)).e0, (seq (12 * m + 7)).e1, 8 * m + 6]
      | 5 => [(seq (12 * m + 7)).e1]
      | 6 => [(seq (12 * m + 7)).e1, 8 * m + 7]
      | 7 => []
      | 8 => [8 * m + 8]
      | 9 => [8 * m + 8]
      | 10 => [(seq (12 * m + 11)).e0, (seq (12 * m + 11)).e1, 8 * m + 8]
      | _ => [(seq (12 * m + 11)).e1]
    else
      match r with
      | 0 => [(seq (12 * m + 5)).e1, 8 * m + 5]
      | 1 => []
      | 2 => [(seq (12 * m + 7)).e0, (seq (12 * m + 7)).e1]
      | 3 => [(seq (12 * m + 7)).e0, (seq (12 * m + 7)).e1]
      | 4 => [(seq (12 * m + 7)).e0, (seq (12 * m + 7)).e1, 8 * m + 6]
      | 5 => [(seq (12 * m + 7)).e1]
      | 6 => [(seq (12 * m + 7)).e1, (seq (12 * m + 9)).e0, (seq (12 * m + 9)).e1]
      | 7 => [(seq (12 * m + 9)).e0]
      | 8 => [(seq (12 * m + 9)).e0, 8 * m + 7]
      | 9 => []
      | 10 => [8 * m + 8]
      | _ => [8 * m + 8]

def q0 (q r : ℕ) : Bool :=
  r == 0 || r == 4 || r == 6 || r == (if isXu q then 8 else 10)

def q8 (q r : ℕ) : ℕ :=
  if ! q0 q r then
    8 * q + 2 + (if isXu q then xuW1Offset r else vwW1Offset r)
  else if ! isXu q then
    if r = 0 then 4 * q + 1
    else if r = 4 then 4 * q + 2
    else if r = 6 then 4 * q + 3
    else 4 * q + 4
  else
    if r = 0 then 4 * q + 1
    else if r = 4 then 4 * q + 2
    else if r = 8 then 4 * q + 3
    else if q = 5 then 5 else if q = 7 then 7 else 2 * q + 1

lemma check_mid_spec_all :
    ([4, 5, 6, 7].all (fun q =>
      (List.range 12).all (fun r =>
        let n := 12 * q + r + 1
        let tn := q11 n
        decide (tn.isTwo = q0 q r) &&
        decide (tn.isOne = ! q0 q r) &&
        decide (tn.e1 = q8 q r) &&
        (if isXu q && r == 8 then decide (tn.e0 = 11 ∨ tn.e0 = 15) else true)))) = true := by
  decide

lemma q5 {n : ℕ} (hn : n < 97) : seq n = q11 n := by
  rw [seq.eq_def, dif_pos hn]

lemma nextE_eq_init {n : ℕ} (hn : n < 97) : q12 n = initE n := by
  simp [q12, hn]

lemma freeList_eq_init {n : ℕ} (hn : n < 97) : q6 n = initFree n := by
  simp [q6, hn]

lemma q2 : ∀ q r : ℕ, 4 ≤ q → r < 12 →
    let n := 12 * q + r + 1
    (seq n).isTwo = q0 q r ∧
    (seq n).isOne = ! q0 q r ∧
    (seq n).e1 = q8 q r ∧
    (isXu q = true → r = 8 → (seq n).e0 = 11 ∨ (seq n).e0 = 15) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro r hq4 hr12
    by_cases hq8 : q < 8
    · have hqmem : q ∈ [4, 5, 6, 7] := by simp; omega
      have hrmem : r ∈ List.range 12 := by rw [List.mem_range]; exact hr12
      have hc := List.all_eq_true.mp ((List.all_eq_true.mp check_mid_spec_all) q hqmem) r hrmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hn97 : 12 * q + r + 1 < 97 := by omega
      dsimp only
      rw [q5 hn97]
      refine ⟨h1, h2, h3, ?_⟩
      intro hxu hr8
      subst hr8
      simp [hxu] at h4
      exact h4
    · have hqge8 : 8 ≤ q := by omega
      dsimp only
      have hn97 : ¬ (12 * q + r + 1 < 97) := by omega
      have hqdiv : (12 * q + r + 1 - 1) / 12 = q := by omega
      have hrmod : (12 * q + r + 1 - 1) % 12 = r := by omega
      set m := q / 2
      have hm4 : 4 ≤ m := by omega
      have hmq : m < q := by omega
      rw [seq.eq_def, dif_neg hn97]; dsimp only; rw [hqdiv, hrmod]
      by_cases hq2 : q % 2 = 0
      · have hxuf : isXu q = false := by
          rw [show q = 2 * m by omega]; exact isXu_two_mul m (by omega)
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
            r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hq2, hxuf, q0, q8, vwW1Offset, Term.isTwo, Term.isOne, Term.e1] <;>
          omega
      · have hqodd : q = 2 * m + 1 := by omega
        by_cases hxu : isXu q = true
        · have hxum : isXu m = true := by rw [hqodd, isXu_two_mul_add_one] at hxu; exact hxu
          have hq11 : 11 ≤ q := (isXu_ge_eight hqge8 hxu).2
          have hm5 : 5 ≤ m := by omega
          have hm8 := ih m hmq 8 hm4 (by omega)
          rcases hm8 with ⟨_, _, hm8_e1, hm8_e0⟩
          have hm8e0 := hm8_e0 hxum rfl
          have hm_eq : q / 2 = m := by omega
          have hq5 : q ≠ 5 := by omega
          have hq7 : q ≠ 7 := by omega
          have hm8_val : q8 m 8 = 4 * m + 3 := by
            simp [q8, q0, hxum]
          rw [hm8_val] at hm8_e1
          simp only [Nat.add_assoc, Nat.reduceAdd, Term.e1] at hm8_e1
          simp only [Nat.add_assoc, Nat.reduceAdd, Term.e0] at hm8e0
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
              r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hq2, hxu, hm_eq, hm8_e1, hm8e0, hq5, hq7, q0, q8, xuW1Offset,
              Term.isTwo, Term.isOne, Term.e1, Term.e0] <;>
            try omega
        · have hxuf : isXu q = false := Bool.eq_false_iff.mpr hxu
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
              r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hq2, hxuf, q0, q8, vwW1Offset, Term.isTwo, Term.isOne, Term.e1] <;>
            omega

lemma seq_wf (n : ℕ) : (seq n).wf = true := by
  by_cases hn97 : n < 97
  · have hmem : n ∈ List.range 97 := by rw [List.mem_range]; exact hn97
    have hc := (List.all_eq_true.mp check_init_fast) n hmem
    simp only [Bool.and_eq_true] at hc
    rw [q5 hn97]
    exact hc.1.1.1.1.1
  · set q := (n - 1) / 12
    set r := (n - 1) % 12
    set m := q / 2
    have h_q_eq : q = (n - 1) / 12 := rfl
    have h_r_eq : r = (n - 1) % 12 := rfl
    have h_m_eq : m = q / 2 := rfl
    clear_value q r m
    have hq8 : 8 ≤ q := by omega
    have hm4 : 4 ≤ m := by omega
    rw [seq.eq_def, dif_neg hn97]; dsimp only
    rw [← h_q_eq, ← h_r_eq, ← h_m_eq]
    by_cases hq2 : q % 2 = 0
    · have hm0 := q2 m 0 hm4 (by omega)
      have hm4' := q2 m 4 hm4 (by omega)
      rcases hm0 with ⟨hm0_two, _, hm0_e1, _⟩
      rcases hm4' with ⟨hm4_two, _, hm4_e1, _⟩
      have hw0 : (seq (12 * m + 1)).wf = true := seq_wf (12 * m + 1)
      have hw4 : (seq (12 * m + 5)).wf = true := seq_wf (12 * m + 5)
      have hlt0 : (seq (12 * m + 1)).e0 < (seq (12 * m + 1)).e1 := by
        cases h : seq (12 * m + 1) with
        | zero => simp [h, Term.isTwo, q0] at hm0_two
        | one _ => simp [h, Term.isTwo, q0] at hm0_two
        | two a b => simp [h, Term.wf] at hw0; simpa [Term.e0, Term.e1] using hw0
      have hlt4 : (seq (12 * m + 5)).e0 < (seq (12 * m + 5)).e1 := by
        cases h : seq (12 * m + 5) with
        | zero => simp [h, Term.isTwo, q0] at hm4_two
        | one _ => simp [h, Term.isTwo, q0] at hm4_two
        | two a b => simp [h, Term.wf] at hw4; simpa [Term.e0, Term.e1] using hw4
      have he1_0 : (seq (12 * m + 1)).e1 = 4 * m + 1 := by
        rw [hm0_e1]; simp [q8, q0]
      have he1_4 : (seq (12 * m + 5)).e1 = 4 * m + 2 := by
        rw [hm4_e1]; simp [q8, q0]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
          r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hq2, Term.wf] <;> (try split_ifs) <;> omega
    · by_cases hxu : isXu q = true
      · have hq11 : 11 ≤ q := (isXu_ge_eight hq8 hxu).2
        have hm5 : 5 ≤ m := by omega
        have hxum : isXu m = true := by
          rw [show q = 2 * m + 1 by omega, isXu_two_mul_add_one] at hxu; exact hxu
        have hm4' := q2 m 4 hm4 (by omega)
        have hm6 := q2 m 6 hm4 (by omega)
        have hm8 := q2 m 8 hm4 (by omega)
        rcases hm4' with ⟨_, _, hm4_e1, _⟩
        rcases hm6 with ⟨hm6_two, _, hm6_e1, _⟩
        rcases hm8 with ⟨hm8_two, _, hm8_e1, _⟩
        have hw6 := seq_wf (12 * m + 7)
        have hw8 := seq_wf (12 * m + 9)
        have hlt6 : (seq (12 * m + 7)).e0 < (seq (12 * m + 7)).e1 := by
          cases h : seq (12 * m + 7) with
          | zero => simp [h, Term.isTwo, q0] at hm6_two
          | one _ => simp [h, Term.isTwo, q0] at hm6_two
          | two a b => simp [h, Term.wf] at hw6; simpa [Term.e0, Term.e1] using hw6
        have hlt8 : (seq (12 * m + 9)).e0 < (seq (12 * m + 9)).e1 := by
          cases h : seq (12 * m + 9) with
          | zero => simp [h, Term.isTwo, q0, hxum] at hm8_two
          | one _ => simp [h, Term.isTwo, q0, hxum] at hm8_two
          | two a b => simp [h, Term.wf] at hw8; simpa [Term.e0, Term.e1] using hw8
        have he1_4 : (seq (12 * m + 5)).e1 = 4 * m + 2 := by
          rw [hm4_e1]; simp [q8, q0]
        have he1_8 : (seq (12 * m + 9)).e1 = 4 * m + 3 := by
          rw [hm8_e1]; simp [q8, q0, hxum]
        have he1_6_le : (seq (12 * m + 7)).e1 < 4 * m + 3 := by
          rw [hm6_e1]; simp [q8, q0, hxum]; split_ifs <;> omega
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
            r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hq2, hxu, Term.wf] <;> omega
      · have hxuf : isXu q = false := Bool.eq_false_iff.mpr hxu
        have hxumf : isXu m = false := by
          rw [show q = 2 * m + 1 by omega, isXu_two_mul_add_one] at hxuf; exact hxuf
        have hm4' := q2 m 4 hm4 (by omega)
        have hm6 := q2 m 6 hm4 (by omega)
        have hm10 := q2 m 10 hm4 (by omega)
        rcases hm4' with ⟨_, _, hm4_e1, _⟩
        rcases hm6 with ⟨hm6_two, _, hm6_e1, _⟩
        rcases hm10 with ⟨hm10_two, _, hm10_e1, _⟩
        have hw6 := seq_wf (12 * m + 7)
        have hw10 := seq_wf (12 * m + 11)
        have hlt6 : (seq (12 * m + 7)).e0 < (seq (12 * m + 7)).e1 := by
          cases h : seq (12 * m + 7) with
          | zero => simp [h, Term.isTwo, q0] at hm6_two
          | one _ => simp [h, Term.isTwo, q0] at hm6_two
          | two a b => simp [h, Term.wf] at hw6; simpa [Term.e0, Term.e1] using hw6
        have hlt10 : (seq (12 * m + 11)).e0 < (seq (12 * m + 11)).e1 := by
          cases h : seq (12 * m + 11) with
          | zero => simp [h, Term.isTwo, q0, hxumf] at hm10_two
          | one _ => simp [h, Term.isTwo, q0, hxumf] at hm10_two
          | two a b => simp [h, Term.wf] at hw10; simpa [Term.e0, Term.e1] using hw10
        have he1_4 : (seq (12 * m + 5)).e1 = 4 * m + 2 := by
          rw [hm4_e1]; simp [q8, q0]
        have he1_6 : (seq (12 * m + 7)).e1 = 4 * m + 3 := by
          rw [hm6_e1]; simp [q8, q0, hxumf]
        have he1_10 : (seq (12 * m + 11)).e1 = 4 * m + 4 := by
          rw [hm10_e1]; simp [q8, q0, hxumf]
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
            r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hq2, hxuf, Term.wf] <;> omega
termination_by n
decreasing_by all_goals omega

lemma seq_nextE_step : ∀ n : ℕ, 1 ≤ n →
    q12 (n + 1) = q12 n + if (seq n).isOne then 1 else 0 := by
  intro n hn1
  by_cases hn96 : n < 96
  · have hmem : n ∈ List.range 97 := by rw [List.mem_range]; omega
    have hc := (List.all_eq_true.mp check_init_fast) n hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨_, htrans⟩, _⟩
    have hn0 : (n == 0) = false := by simp; omega
    rw [q5 (by omega), nextE_eq_init (by omega), nextE_eq_init (by omega)]
    by_cases hodd : n % 2 = 1
    · have hmod : (n % 2 == 1) = true := by simp [hodd]
      simp [hn0, hmod] at htrans
      cases ht : q11 n with
      | zero => simp [ht] at htrans
      | one e => simp [ht] at htrans; simp [Term.isOne, htrans]
      | two a b => simp [ht] at htrans; simp [Term.isOne, htrans]
    · have hmod : (n % 2 == 1) = false := by simp [show n % 2 ≠ 1 by omega]
      simp [hn0, hmod] at htrans
      cases ht : q11 n with
      | zero => simp [ht] at htrans
      | one e => simp [ht] at htrans; simp [Term.isOne, htrans]
      | two a b => simp [ht] at htrans
  · by_cases heq96 : n = 96
    · subst heq96
      have h1 : seq 96 = .one 65 := by rw [q5 (by omega)]; rfl
      have h2 : q12 96 = 65 := by rw [nextE_eq_init (by omega)]; rfl
      have h3 : q12 97 = 66 := by decide
      rw [h1, h2, h3]; simp [Term.isOne]
    · have hn97 : 97 ≤ n := by omega
      set q := (n - 1) / 12
      set r := (n - 1) % 12
      have h_q_eq : q = (n - 1) / 12 := rfl
      have h_r_eq : r = (n - 1) % 12 := rfl
      clear_value q r
      have hr12 : r < 12 := by omega
      have hq4 : 4 ≤ q := by omega
      have hn_eq : n = 12 * q + r + 1 := by omega
      have hs := (q2 q r hq4 hr12).2.1
      rw [← hn_eq] at hs
      rw [hs]
      have hn_not97 : ¬ n < 97 := by omega
      have hnp_not97 : ¬ (n + 1) < 97 := by omega
      simp only [q12, hn_not97, hnp_not97, ↓reduceIte]
      by_cases hr11 : r = 11
      · have hq1 : (n + 1 - 1) / 12 = q + 1 := by omega
        have hr0 : (n + 1 - 1) % 12 = 0 := by omega
        rw [show (n - 1) / 12 = q by omega, show (n - 1) % 12 = r by omega, hq1, hr0, hr11]
        simp [q0, xuW1Offset, vwW1Offset]
        (try split_ifs) <;> omega
      · have hq1 : (n + 1 - 1) / 12 = q := by omega
        have hrp : (n + 1 - 1) % 12 = r + 1 := by omega
        rw [show (n - 1) / 12 = q by omega, show (n - 1) % 12 = r by omega, hq1, hrp]
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
            r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          by_cases hxu : isXu q = true <;>
          simp [hxu, q0, xuW1Offset, vwW1Offset]

lemma nextE_mono {i j : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j) : q12 i ≤ q12 j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := seq_nextE_step (i + d) (by omega)
    rw [show i + (d + 1) = (i + d) + 1 by omega, hs]
    omega

lemma seq_e1_lt_nextE : ∀ n : ℕ, 1 ≤ n →
    if (seq n).isOne then (seq n).e1 = q12 n else (seq n).e1 < q12 n := by
  intro n hn1
  by_cases hn97 : n < 97
  · have hmem : n ∈ List.range 97 := by rw [List.mem_range]; exact hn97
    have hc := (List.all_eq_true.mp check_init_fast) n hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h0 : ¬ (n == 0) = true := by simp; omega
    have hb := hc.1.1.1.2
    simp [h0] at hb
    rw [q5 hn97, nextE_eq_init hn97]
    exact hb
  · set q := (n - 1) / 12
    set r := (n - 1) % 12
    have h_q_eq : q = (n - 1) / 12 := rfl
    have h_r_eq : r = (n - 1) % 12 := rfl
    clear_value q r
    have hq8 : 8 ≤ q := by omega
    have hr12 : r < 12 := by omega
    have hn_eq : n = 12 * q + r + 1 := by omega
    have hs := q2 q r (by omega) hr12
    rw [← hn_eq] at hs
    rcases hs with ⟨_, hone, he1, _⟩
    rw [hone, he1]
    simp only [q12, hn97, ↓reduceIte]
    rw [show (n - 1) / 12 = q by omega, show (n - 1) % 12 = r by omega]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
        r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      by_cases hxu : isXu q = true <;>
      simp [hxu, q0, q8, xuW1Offset, vwW1Offset] <;>
      (try split_ifs) <;> omega

lemma freeList_lt_nextE : ∀ n b : ℕ, b ∈ q6 n → b < q12 n := by
  intro n b hb
  by_cases hn97 : n < 97
  · have hmem : n ∈ List.range 97 := by rw [List.mem_range]; exact hn97
    have hc := (List.all_eq_true.mp check_init_fast) n hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [freeList_eq_init hn97] at hb
    rw [nextE_eq_init hn97]
    simpa [decide_eq_true_eq] using List.all_eq_true.mp hc.1.1.1.1.2 b hb
  · set q := (n - 1) / 12
    set r := (n - 1) % 12
    set m := q / 2
    have h_q_eq : q = (n - 1) / 12 := rfl
    have h_r_eq : r = (n - 1) % 12 := rfl
    have h_m_eq : m = q / 2 := rfl
    clear_value q r m
    have hq8 : 8 ≤ q := by omega
    have hm4 : 4 ≤ m := by omega
    have hE : 8 * q + 2 ≤ q12 n := by simp [q12, hn97]; omega
    have hm_e1_bound : ∀ r' (hr' : r' < 12), q0 m r' = true →
        (seq (12 * m + r' + 1)).e1 ≤ 4 * m + 4 := by
      intro r' hr' htwo'
      have hbm := (q2 m r' hm4 hr').2.2.1
      rw [hbm]
      rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 ∨ r' = 5 ∨ r' = 6 ∨
          r' = 7 ∨ r' = 8 ∨ r' = 9 ∨ r' = 10 ∨ r' = 11) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        by_cases hxum : isXu m = true <;>
        simp [hxum, q0, q8] at htwo' ⊢; (try split_ifs) <;> omega
    have hm_e0_lt : ∀ r' (hr' : r' < 12),
        (seq (12 * m + r' + 1)).e0 ≤ (seq (12 * m + r' + 1)).e1 := by
      intro r' hr'
      have hw := seq_wf (12 * m + r' + 1)
      cases h : seq (12 * m + r' + 1) <;> simp [h, Term.wf, Term.e0, Term.e1] at hw ⊢; omega
    have h0_lt : (seq (12 * m + 1)).e0 ≤ (seq (12 * m + 1)).e1 := hm_e0_lt 0 (by omega)
    have h4_lt : (seq (12 * m + 5)).e0 ≤ (seq (12 * m + 5)).e1 := hm_e0_lt 4 (by omega)
    have h6_lt : (seq (12 * m + 7)).e0 ≤ (seq (12 * m + 7)).e1 := hm_e0_lt 6 (by omega)
    have h8_lt : (seq (12 * m + 9)).e0 ≤ (seq (12 * m + 9)).e1 := hm_e0_lt 8 (by omega)
    have h10_lt : (seq (12 * m + 11)).e0 ≤ (seq (12 * m + 11)).e1 := hm_e0_lt 10 (by omega)
    have h0_bd : (seq (12 * m + 1)).e1 ≤ 4 * m + 4 := hm_e1_bound 0 (by omega) (by simp [q0])
    have h4_bd : (seq (12 * m + 5)).e1 ≤ 4 * m + 4 := hm_e1_bound 4 (by omega) (by simp [q0])
    have h6_bd : (seq (12 * m + 7)).e1 ≤ 4 * m + 4 := hm_e1_bound 6 (by omega) (by simp [q0])
    simp only [q6, hn97, ↓reduceIte] at hb
    rw [show (n - 1) / 12 = q by omega, show (n - 1) % 12 = r by omega,
        show q / 2 = m by omega] at hb
    by_cases hq2 : q % 2 = 0
    · simp only [hq2, ↓reduceIte] at hb
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
          r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at hb
      · rcases hb with rfl | rfl <;> (try split_ifs) <;> omega
      · rcases hb with rfl | rfl <;> omega
      · rcases hb with rfl | rfl <;> omega
      · rcases hb with rfl | rfl | rfl <;> omega
      · omega
      · rcases hb with rfl | rfl <;> omega
      · omega
      · omega
      · rcases hb with rfl | rfl | rfl <;> omega
      · omega
    · by_cases hxu : isXu q = true
      · have hxum : isXu m = true := by
          rw [show q = 2 * m + 1 by omega, isXu_two_mul_add_one] at hxu; exact hxu
        have h8_bd : (seq (12 * m + 9)).e1 ≤ 4 * m + 4 := hm_e1_bound 8 (by omega) (by simp [q0, hxum])
        simp only [hq2, hxu, ↓reduceIte, Bool.not_true] at hb
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
            r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp at hb
        · rcases hb with rfl | rfl <;> omega
        · rcases hb with rfl | rfl <;> omega
        · rcases hb with rfl | rfl <;> omega
        · rcases hb with rfl | rfl | rfl <;> omega
        · omega
        · rcases hb with rfl | rfl | rfl <;> omega
        · omega
        · rcases hb with rfl | rfl <;> omega
        · omega
        · omega
      · have hxuf : isXu q = false := Bool.eq_false_iff.mpr hxu
        have hxumf : isXu m = false := by
          rw [show q = 2 * m + 1 by omega, isXu_two_mul_add_one] at hxuf; exact hxuf
        have h10_bd : (seq (12 * m + 11)).e1 ≤ 4 * m + 4 := hm_e1_bound 10 (by omega) (by simp [q0, hxumf])
        simp only [hq2, hxu, ↓reduceIte, Bool.not_false] at hb
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
            r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp at hb
        · rcases hb with rfl | rfl <;> omega
        · rcases hb with rfl | rfl <;> omega
        · rcases hb with rfl | rfl <;> omega
        · rcases hb with rfl | rfl | rfl <;> omega
        · omega
        · rcases hb with rfl | rfl <;> omega
        · omega
        · omega
        · rcases hb with rfl | rfl | rfl <;> omega
        · omega

lemma check_init_two_e1_ge_23 :
    ((List.range 97).all (fun i =>
      if (q11 i).isTwo then
        decide (((q11 i).e1 = 23 → i = 69) ∧ ((q11 i).e1 = 31 → i = 93) ∧ (q11 i).e1 ≤ 31)
      else true)) = true := by decide

lemma seq_fresh : ∀ n i : ℕ, i < n → seq n ≠ seq i := by
  intro n i hin heq
  by_cases hn97 : n < 97
  · have hmem : n ∈ List.range 97 := by rw [List.mem_range]; exact hn97
    have hc := (List.all_eq_true.mp check_init_fast) n hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hmemi : i ∈ List.range n := by rw [List.mem_range]; exact hin
    have hne := (List.all_eq_true.mp hc.1.1.2) i hmemi
    simp only [decide_eq_true_eq] at hne
    rw [q5 hn97, q5 (by omega)] at heq
    exact hne heq
  · have hn1 : 1 ≤ n := by omega
    by_cases hi0 : i = 0
    · subst hi0
      have hi_zero : seq 0 = .zero := by rw [q5 (by omega)]; rfl
      rw [hi_zero] at heq
      set q := (n - 1) / 12
      set r := (n - 1) % 12
      have h_q_eq : q = (n - 1) / 12 := rfl
      have h_r_eq : r = (n - 1) % 12 := rfl
      clear_value q r
      have hs := q2 q r (by omega) (by omega)
      rw [show 12 * q + r + 1 = n by omega] at hs
      cases hsn : seq n with
      | zero =>
        rcases hs with ⟨h1, h2, _⟩
        simp [hsn, Term.isTwo, Term.isOne] at h1 h2
        simp [h1] at h2
      | one _ => simp [hsn] at heq
      | two _ _ => simp [hsn] at heq
    · have hi1 : 1 ≤ i := by omega
      set q := (n - 1) / 12
      set r := (n - 1) % 12
      have h_q_eq : q = (n - 1) / 12 := rfl
      have h_r_eq : r = (n - 1) % 12 := rfl
      clear_value q r
      have hq8 : 8 ≤ q := by omega
      have hs := q2 q r (by omega) (by omega)
      rw [show 12 * q + r + 1 = n by omega] at hs
      by_cases hone : (seq n).isOne = true
      · have hi_one : (seq i).isOne = true := by rw [← heq]; exact hone
        have hen := seq_e1_lt_nextE n hn1
        have hei := seq_e1_lt_nextE i hi1
        simp only [hone, hi_one, ↓reduceIte] at hen hei
        have hstepi := seq_nextE_step i hi1
        simp only [hi_one, ↓reduceIte] at hstepi
        have hmono := nextE_mono (by omega) (by omega : i + 1 ≤ n)
        have he1_eq : (seq n).e1 = (seq i).e1 := congrArg Term.e1 heq
        omega
      · have htwo_n : (seq n).isTwo = true := by
          rcases hs with ⟨h1, h2, _⟩
          cases h : q0 q r with
          | false => simp [h] at h2; exact absurd h2 hone
          | true => simp [h] at h1; exact h1
        have htwo_i : (seq i).isTwo = true := by rw [← heq]; exact htwo_n
        have he1_eq : (seq n).e1 = (seq i).e1 := congrArg Term.e1 heq
        have he0_eq : (seq n).e0 = (seq i).e0 := congrArg Term.e0 heq
        by_cases hxu6 : isXu q = true ∧ r = 6
        · rcases hxu6 with ⟨hxu, rfl⟩
          have hq11 : 11 ≤ q := (isXu_ge_eight hq8 hxu).2
          have hq_odd : q % 2 = 1 := by
            by_contra h
            have hev : q = 2 * (q / 2) := by omega
            rw [hev, isXu_two_mul (q / 2) (by omega)] at hxu
            simp at hxu
          set m := (q - 1) / 2
          have h_m_eq : m = (q - 1) / 2 := rfl
          clear_value m
          have hm5 : 5 ≤ m := by omega
          have hxum : isXu m = true := by
            rw [show q = 2 * m + 1 by omega, isXu_two_mul_add_one] at hxu; exact hxu
          have hn_spec : (seq n).e1 = 4 * m + 3 ∧
              (seq n).e0 = (seq (12 * m + 7)).e1 := by
            have hn_def : seq n = .two (seq (12 * m + 7)).e1 (seq (12 * m + 9)).e1 := by
              rw [seq.eq_def, dif_neg hn97]; dsimp only
              rw [show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 6 by omega,
                  show q / 2 = m by omega]
              simp [hq_odd, hxu]
            have hm8 := q2 m 8 (by omega) (by omega)
            rcases hm8 with ⟨_, _, hm8_e1, _⟩
            have hv : q8 m 8 = 4 * m + 3 := by simp [q8, q0, hxum]
            rw [hv] at hm8_e1
            rw [hn_def]
            exact ⟨hm8_e1, rfl⟩
          have hm6 := q2 m 6 (by omega) (by omega)
          have he0_val : (seq n).e0 = if m = 5 then 5 else if m = 7 then 7 else 2 * m + 1 := by
            rw [hn_spec.2, hm6.2.2.1]; simp [q8, q0, hxum]
          by_cases hi97 : i < 97
          · have hmemi : i ∈ List.range 97 := by rw [List.mem_range]; exact hi97
            have hci := (List.all_eq_true.mp check_init_two_e1_ge_23) i hmemi
            rw [q5 hi97] at htwo_i he1_eq he0_eq
            simp only [htwo_i, ↓reduceIte, decide_eq_true_eq] at hci
            rw [hn_spec.1] at he1_eq
            rcases hci with ⟨h23, h31, hle31⟩
            by_cases hm5_eq : m = 5
            · subst hm5_eq
              have hi69 : i = 69 := h23 (by omega)
              subst hi69
              have hi_def : q11 69 = .two 11 23 := rfl
              rw [hi_def] at he0_eq
              simp [Term.e0] at he0_eq he0_val
              omega
            · by_cases hm7_eq : m = 7
              · subst hm7_eq
                have hi93 : i = 93 := h31 (by omega)
                subst hi93
                have hi_def : q11 93 = .two 15 31 := rfl
                rw [hi_def] at he0_eq
                simp [Term.e0] at he0_eq he0_val
                omega
              · have hm_ge : 11 ≤ m := by
                  by_contra hlt
                  have hm_cases : m = 6 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
                  rcases hm_cases with rfl | rfl | rfl | rfl <;> revert hxum <;> decide
                omega
          · set q' := (i - 1) / 12
            set r' := (i - 1) % 12
            have h_qp_eq : q' = (i - 1) / 12 := rfl
            have h_rp_eq : r' = (i - 1) % 12 := rfl
            clear_value q' r'
            have hq'8 : 8 ≤ q' := by omega
            have hi_eq : i = 12 * q' + r' + 1 := by omega
            have hsi := q2 q' r' (by omega) (by omega)
            rw [← hi_eq] at hsi
            rcases hsi with ⟨hsi1, _, hi_e1, hi_e0⟩
            rw [hn_spec.1, hi_e1] at he1_eq
            have htwo_q' : q0 q' r' = true := by
              rw [htwo_i] at hsi1; exact hsi1.symm
            by_cases hxu6' : isXu q' = true ∧ r' = 6
            · rcases hxu6' with ⟨hxu', rfl⟩
              have hq'11 : 11 ≤ q' := (isXu_ge_eight hq'8 hxu').2
              simp [q8, q0, hxu', show q' ≠ 5 by omega, show q' ≠ 7 by omega] at he1_eq
              omega
            · have hq'5 : q' ≠ 5 := by omega
              have hq'7 : q' ≠ 7 := by omega
              have hq'm : q' = m ∧ r' = 8 ∧ isXu q' = true := by
                by_cases hxu' : isXu q' = true
                · rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 ∨ r' = 5 ∨ r' = 6 ∨
                      r' = 7 ∨ r' = 8 ∨ r' = 9 ∨ r' = 10 ∨ r' = 11) with
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    simp [q0, q8, hxu', hq'5, hq'7] at htwo_q' he1_eq
                  · omega
                  · omega
                  · exact absurd ⟨hxu', rfl⟩ hxu6'
                  · exact ⟨by omega, rfl, hxu'⟩
                · have hxuf' : isXu q' = false := Bool.eq_false_iff.mpr hxu'
                  exfalso
                  rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 ∨ r' = 5 ∨ r' = 6 ∨
                      r' = 7 ∨ r' = 8 ∨ r' = 9 ∨ r' = 10 ∨ r' = 11) with
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    simp [q0, q8, hxuf'] at htwo_q' he1_eq
                  · omega
                  · omega
                  · have hqm : q' = m := by omega
                    rw [hqm, hxum] at hxuf'; simp at hxuf'
                  · omega
              rcases hq'm with ⟨rfl, rfl, hxu'⟩
              have he0_i := hi_e0 hxu' rfl
              rw [← he0_eq, he0_val] at he0_i
              simp [hq'5, hq'7] at he0_i
              rcases he0_i with h | h <;> omega
        · have hn_ge : 4 * q + 1 ≤ (seq n).e1 := by
            rw [hs.2.2.1]
            rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
                r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              by_cases hxu : isXu q = true <;> simp [q0, q8, hxu] at htwo_n ⊢ <;>
              try omega
            exfalso; exact hxu6 ⟨hxu, rfl⟩
          by_cases hi97 : i < 97
          · have hmemi : i ∈ List.range 97 := by rw [List.mem_range]; exact hi97
            have hci := (List.all_eq_true.mp check_init_two_e1_ge_23) i hmemi
            rw [q5 hi97] at htwo_i he1_eq
            simp only [htwo_i, ↓reduceIte, decide_eq_true_eq] at hci
            omega
          · set q' := (i - 1) / 12
            set r' := (i - 1) % 12
            have h_qp_eq : q' = (i - 1) / 12 := rfl
            have h_rp_eq : r' = (i - 1) % 12 := rfl
            clear_value q' r'
            have hi_eq : i = 12 * q' + r' + 1 := by omega
            have hsi := q2 q' r' (by omega) (by omega)
            rw [← hi_eq] at hsi
            have htwo_q' : q0 q' r' = true := by
              have := hsi.1; rw [htwo_i] at this; exact this.symm
            by_cases hqq' : q' < q
            · have hi_le : (seq i).e1 ≤ 4 * q' + 4 := by
                rw [hsi.2.2.1]
                rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 ∨ r' = 5 ∨ r' = 6 ∨
                    r' = 7 ∨ r' = 8 ∨ r' = 9 ∨ r' = 10 ∨ r' = 11) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  by_cases hxu' : isXu q' = true <;> simp [q0, q8, hxu'] at htwo_q' ⊢; (try split_ifs) <;> omega
              omega
            · have hqeq : q' = q := by omega
              rw [hqeq] at hsi htwo_q' hi_eq
              have hrlt : r' < r := by omega
              rw [hs.2.2.1, hsi.2.2.1] at he1_eq
              have htwo_q : q0 q r = true := by rw [← hs.1, htwo_n]
              have hq5 : q ≠ 5 := by omega
              have hq7 : q ≠ 7 := by omega
              by_cases hxu : isXu q = true
              · by_cases hr6 : r = 6
                · exact absurd ⟨hxu, hr6⟩ hxu6
                · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
                      r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 ∨ r' = 5 ∨ r' = 6 ∨
                      r' = 7 ∨ r' = 8 ∨ r' = 9 ∨ r' = 10 ∨ r' = 11) with
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp [q0, q8, hxu, hq5, hq7] at htwo_q htwo_q' he1_eq <;>
                  omega
              · have hxuf : isXu q = false := Bool.eq_false_iff.mpr hxu
                rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
                    r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 ∨ r' = 5 ∨ r' = 6 ∨
                    r' = 7 ∨ r' = 8 ∨ r' = 9 ∨ r' = 10 ∨ r' = 11) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [q0, q8, hxuf] at htwo_q htwo_q' he1_eq <;>
                omega

lemma seq_free_odd_step : ∀ n : ℕ, 1 ≤ n → n % 2 = 1 →
    match seq n with
    | .one e => e = q12 n ∧ q6 (n + 1) = q6 n
    | .two a b => a ∈ q6 n ∧ b ∈ q6 n ∧ a < b ∧
        (∀ x, x ∈ q6 (n + 1) ↔ x ∈ q6 n ∧ x ≠ a ∧ x ≠ b)
    | .zero => False := by
  intro n hn1 hodd
  by_cases hn97 : n < 97
  · by_cases hn95 : n = 95
    · subst hn95
      rw [q5 (by omega), nextE_eq_init (by omega), freeList_eq_init (by omega),
          freeList_eq_init (by omega)]
      simp [q11, initE, initFree]
    · have hn96 : n ≤ 95 := by omega
      have hmem : n ∈ List.range 97 := by rw [List.mem_range]; omega
      have hc := (List.all_eq_true.mp check_init_fast) n hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨_, htrans⟩, _⟩
      have hn0 : (n == 0) = false := by simp; omega
      have hmod : (n % 2 == 1) = true := by simp [hodd]
      have h95 : (n == 95) = false := by simp [hn95]
      simp only [hn0, hmod, ↓reduceIte] at htrans
      rw [q5 hn97, nextE_eq_init hn97, freeList_eq_init hn97, freeList_eq_init (by omega)]
      cases ht : q11 n with
      | zero => simp [ht] at htrans
      | one e =>
        simp [ht] at htrans
        exact ⟨htrans.1.1, htrans.2⟩
      | two a b =>
        simp [ht, h95, and_assoc] at htrans
        rcases htrans with ⟨ha, hb, hab, _, hfwd, hbwd⟩
        refine ⟨ha, hb, hab, ?_⟩
        intro x
        constructor
        · intro hx
          exact hbwd x hx
        · rintro ⟨hx, hxa, hxb⟩
          have := hfwd x hx
          simp only [hx, hxa, hxb, decide_true, decide_false, Bool.not_false, Bool.and_true,
            decide_eq_true_eq] at this
          exact this
  · set q := (n - 1) / 12
    set r := (n - 1) % 12
    set m := q / 2
    have h_q_eq : q = (n - 1) / 12 := rfl
    have h_r_eq : r = (n - 1) % 12 := rfl
    have h_m_eq : m = q / 2 := rfl
    clear_value q r m
    have hq8 : 8 ≤ q := by omega
    have hm4 : 4 ≤ m := by omega
    have hr_even : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := by omega
    have hq1 : (n + 1 - 1) / 12 = q := by omega
    have hr1 : (n + 1 - 1) % 12 = r + 1 := by omega
    have hnp97 : ¬ (n + 1 < 97) := by omega
    rw [seq.eq_def, dif_neg hn97]; dsimp only
    rw [show (n - 1) / 12 = q by omega, show (n - 1) % 12 = r by omega, show q / 2 = m by omega]
    simp only [q6, hn97, hnp97, ↓reduceIte, q12]
    rw [show (n - 1) / 12 = q by omega, show (n - 1) % 12 = r by omega, hq1, hr1,
        show q / 2 = m by omega]
    by_cases hq2 : q % 2 = 0
    · have hxuf : isXu q = false := by
        rw [show q = 2 * m by omega]; exact isXu_two_mul m (by omega)
      have hm0_wf := seq_wf (12 * m + 1)
      have hm4_wf := seq_wf (12 * m + 5)
      have hm0_s := q2 m 0 hm4 (by omega)
      have hm4_s := q2 m 4 hm4 (by omega)
      have hlt0 : (seq (12 * m + 1)).e0 < (seq (12 * m + 1)).e1 := by
        cases h : seq (12 * m + 1) <;> simp [h, Term.wf, Term.isTwo, q0] at hm0_wf hm0_s ⊢; exact hm0_wf
      have hlt4 : (seq (12 * m + 5)).e0 < (seq (12 * m + 5)).e1 := by
        cases h : seq (12 * m + 5) <;> simp [h, Term.wf, Term.isTwo, q0] at hm4_wf hm4_s ⊢; exact hm4_wf
      have he1_0 : (seq (12 * m + 1)).e1 = 4 * m + 1 := by rw [hm0_s.2.2.1]; simp [q8, q0]
      have he1_4 : (seq (12 * m + 5)).e1 = 4 * m + 2 := by rw [hm4_s.2.2.1]; simp [q8, q0]
      rcases hr_even with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hq2, hxuf, vwW1Offset]
      · split_ifs <;> omega
      · omega
      · refine ⟨by omega, ?_⟩
        intro x; constructor <;> intro hx <;> omega
      · omega
      · omega
      · refine ⟨by omega, ?_⟩
        intro x; constructor <;> intro hx <;> omega
    · by_cases hxu : isXu q = true
      · have hq11 : 11 ≤ q := (isXu_ge_eight hq8 hxu).2
        have hm5 : 5 ≤ m := by omega
        have hxum : isXu m = true := by
          rw [show q = 2 * m + 1 by omega, isXu_two_mul_add_one] at hxu; exact hxu
        have hm6_wf := seq_wf (12 * m + 7)
        have hm8_wf := seq_wf (12 * m + 9)
        have hm4_s := q2 m 4 hm4 (by omega)
        have hm6_s := q2 m 6 hm4 (by omega)
        have hm8_s := q2 m 8 hm4 (by omega)
        have hlt6 : (seq (12 * m + 7)).e0 < (seq (12 * m + 7)).e1 := by
          cases h : seq (12 * m + 7) <;> simp [h, Term.wf, Term.isTwo, q0] at hm6_wf hm6_s ⊢; exact hm6_wf
        have hlt8 : (seq (12 * m + 9)).e0 < (seq (12 * m + 9)).e1 := by
          cases h : seq (12 * m + 9) <;>
            simp [h, Term.wf, Term.isTwo, q0, hxum] at hm8_wf hm8_s ⊢; exact hm8_wf
        have he1_4 : (seq (12 * m + 5)).e1 = 4 * m + 2 := by rw [hm4_s.2.2.1]; simp [q8, q0]
        have he1_8 : (seq (12 * m + 9)).e1 = 4 * m + 3 := by
          rw [hm8_s.2.2.1]; simp [q8, q0, hxum]
        have he0_8 : (seq (12 * m + 9)).e0 = 11 ∨ (seq (12 * m + 9)).e0 = 15 :=
          hm8_s.2.2.2 hxum rfl
        have he1_6 : (seq (12 * m + 7)).e1 = if m = 5 then 5 else if m = 7 then 7 else 2 * m + 1 := by
          rw [hm6_s.2.2.1]; simp [q8, q0, hxum]
        have he1_6_lt : (seq (12 * m + 7)).e1 < 8 * m + 6 := by
          rw [he1_6]; split_ifs <;> omega
        have he1_6_lt8 : (seq (12 * m + 7)).e1 < (seq (12 * m + 9)).e1 := by
          rw [he1_6]; split_ifs <;> omega
        have hne68 : (seq (12 * m + 7)).e1 ≠ (seq (12 * m + 9)).e0 := by
          rw [he1_6]; split_ifs <;> rcases he0_8 with h | h <;> omega
        have he0_8_lt : (seq (12 * m + 9)).e0 < 8 * m + 7 := by
          rcases he0_8 with h | h <;> omega
        rcases hr_even with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hq2, hxu, xuW1Offset]
        · omega
        · omega
        · refine ⟨by omega, ?_⟩
          intro x; constructor <;> intro hx <;> omega
        · refine ⟨by omega, ?_⟩
          intro x; constructor <;> intro hx <;> omega
        · omega
        · omega
      · have hxuf : isXu q = false := Bool.eq_false_iff.mpr hxu
        have hxumf : isXu m = false := by
          rw [show q = 2 * m + 1 by omega, isXu_two_mul_add_one] at hxuf; exact hxuf
        have hm6_wf := seq_wf (12 * m + 7)
        have hm10_wf := seq_wf (12 * m + 11)
        have hm4_s := q2 m 4 hm4 (by omega)
        have hm6_s := q2 m 6 hm4 (by omega)
        have hm10_s := q2 m 10 hm4 (by omega)
        have hlt6 : (seq (12 * m + 7)).e0 < (seq (12 * m + 7)).e1 := by
          cases h : seq (12 * m + 7) <;> simp [h, Term.wf, Term.isTwo, q0] at hm6_wf hm6_s ⊢; exact hm6_wf
        have hlt10 : (seq (12 * m + 11)).e0 < (seq (12 * m + 11)).e1 := by
          cases h : seq (12 * m + 11) <;>
            simp [h, Term.wf, Term.isTwo, q0, hxumf] at hm10_wf hm10_s ⊢; exact hm10_wf
        have he1_4 : (seq (12 * m + 5)).e1 = 4 * m + 2 := by rw [hm4_s.2.2.1]; simp [q8, q0]
        have he1_6 : (seq (12 * m + 7)).e1 = 4 * m + 3 := by
          rw [hm6_s.2.2.1]; simp [q8, q0, hxumf]
        have he1_10 : (seq (12 * m + 11)).e1 = 4 * m + 4 := by
          rw [hm10_s.2.2.1]; simp [q8, q0, hxumf]
        rcases hr_even with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hq2, hxuf, vwW1Offset]
        · omega
        · omega
        · refine ⟨by omega, ?_⟩
          intro x; constructor <;> intro hx <;> omega
        · omega
        · omega
        · refine ⟨by omega, ?_⟩
          intro x; constructor <;> intro hx <;> omega

lemma seq_even_isOne : ∀ n : ℕ, 2 ≤ n → n % 2 = 0 → seq n = .one (q12 n) := by
  intro n hn2 hev
  by_cases hn97 : n < 97
  · have hmem : n ∈ List.range 97 := by rw [List.mem_range]; exact hn97
    have hc := (List.all_eq_true.mp check_init_fast) n hmem
    simp only [Bool.and_eq_true] at hc
    have hn0 : (n == 0) = false := by simp; omega
    have hmod : (n % 2 == 1) = false := by simp [show n % 2 ≠ 1 by omega]
    have htr := hc.1.2
    simp [hn0, hmod] at htr
    rw [q5 hn97, nextE_eq_init hn97]
    cases ht : q11 n with
    | zero => simp [ht] at htr
    | one e => simp [ht, decide_eq_true_eq] at htr; rw [htr.1.1]
    | two _ _ => simp [ht] at htr
  · set q := (n - 1) / 12
    set r := (n - 1) % 12
    have h_q_eq : q = (n - 1) / 12 := rfl
    have h_r_eq : r = (n - 1) % 12 := rfl
    clear_value q r
    have hr_odd : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by omega
    have hs := q2 q r (by omega) (by omega)
    rw [show 12 * q + r + 1 = n by omega] at hs
    have hone : (seq n).isOne = true := by
      rw [hs.2.1]
      rcases hr_odd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases hxu : isXu q <;> simp [q0, hxu]
    have he := seq_e1_lt_nextE n (by omega)
    simp only [hone, ↓reduceIte] at he
    cases hsn : seq n with
    | zero => simp [hsn, Term.isOne] at hone
    | one e => simp [hsn, Term.e1] at he; rw [he]
    | two _ _ => simp [hsn, Term.isOne] at hone

lemma seq_free_even_step : ∀ n : ℕ, 2 ≤ n → n % 2 = 0 →
    ∀ x : ℕ, x ∈ q6 (n + 1) ↔ x ∈ q6 n ∨ x ∈ (seq (n / 2)).bits := by
  intro n hn2 hev x
  by_cases hn96 : n < 96
  · have hmem : n ∈ List.range 97 := by rw [List.mem_range]; omega
    have hc := (List.all_eq_true.mp check_init_fast) n hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hn0 : (n == 0) = false := by simp; omega
    have hmod : (n % 2 == 1) = false := by simp [show n % 2 ≠ 1 by omega]
    have hn96_f : (n == 96) = false := by simp; omega
    have htr := hc.1.2
    simp [hn0, hmod, hn96_f] at htr
    rw [freeList_eq_init (by omega), freeList_eq_init (by omega), q5 (by omega)]
    cases ht : q11 n with
    | zero => simp [ht] at htr
    | one e =>
      simp [ht, and_assoc] at htr
      rcases htr with ⟨_, _, h1, h2, h3⟩
      constructor
      · intro hx
        exact h1 x hx
      · rintro (hx | hx)
        · exact h2 x hx
        · exact h3 x hx
    | two _ _ => simp [ht] at htr
  · by_cases heq96 : n = 96
    · subst heq96
      have h96 : q6 96 = [32] := by rw [freeList_eq_init (by omega)]; decide
      have h48 : (seq 48).bits = [33] := by rw [q5 (by omega)]; decide
      have h97 : q6 97 = [32, 33] := by
        simp [q6]
        have hx3 : isXu 3 = true := by decide
        simp [hx3]
      rw [h96, h48, h97]; simp
    · have hn98 : 98 ≤ n := by omega
      set q := (n - 1) / 12
      set r := (n - 1) % 12
      set m := q / 2
      have h_q_eq : q = (n - 1) / 12 := rfl
      have h_r_eq : r = (n - 1) % 12 := rfl
      have h_m_eq : m = q / 2 := rfl
      clear_value q r m
      have hq8 : 8 ≤ q := by omega
      have hm4 : 4 ≤ m := by omega
      have hr_odd : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by omega
      have hnp97 : ¬ (n + 1 < 97) := by omega
      have hn97 : ¬ (n < 97) := by omega
      have q10 : ∀ idx r', 4 ≤ m → r' < 12 → idx = 12 * m + r' + 1 →
          if q0 m r' then (seq idx).bits = [(seq idx).e0, (seq idx).e1]
          else (seq idx).bits = [q8 m r'] := by
        intro idx r' hm4' hr'12 hidx
        have hs := q2 m r' hm4' hr'12
        rw [← hidx] at hs
        split_ifs with htwo
        · cases hsi : seq idx with
          | zero => simp [hsi, Term.isTwo, htwo] at hs
          | one _ => simp [hsi, Term.isTwo, htwo] at hs
          | two a b => simp [Term.bits, Term.e0, Term.e1]
        · cases hsi : seq idx with
          | zero => simp [hsi, Term.isOne, htwo] at hs
          | one e =>
            have he := hs.2.2.1
            simp [hsi, Term.e1] at he
            simp [Term.bits, he]
          | two _ _ => simp [hsi, Term.isOne, htwo] at hs
      by_cases hq2 : q % 2 = 0
      · have hxuf : isXu q = false := by
          rw [show q = 2 * m by omega]; exact isXu_two_mul m (by omega)
        by_cases hr11 : r = 11
        · subst hr11
          have hq1 : (n + 1 - 1) / 12 = q + 1 := by omega
          have hr0 : (n + 1 - 1) % 12 = 0 := by omega
          have hq1_odd : (q + 1) % 2 = 1 := by omega
          have hm1 : (q + 1) / 2 = m := by omega
          have hb5 : (seq (12 * m + 6)).bits = [8 * m + 5] := by
            have h := q10 (12 * m + 6) 5 hm4 (by omega) (by omega)
            cases hxum : isXu m <;> simp [q0, q8, xuW1Offset, vwW1Offset, hxum] at h <;> exact h
          have hhalf : n / 2 = 12 * m + 6 := by omega
          rw [hhalf, hb5]
          simp only [q6, hnp97, hn97, ↓reduceIte]
          rw [hq1, hr0, hm1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 11 by omega,
              show q / 2 = m by omega]
          simp only [hq2, hq1_odd, ↓reduceIte]
          split_ifs <;> simp <;> tauto
        · have hq1 : (n + 1 - 1) / 12 = q := by omega
          have hr1 : (n + 1 - 1) % 12 = r + 1 := by omega
          rcases hr_odd with rfl | rfl | rfl | rfl | rfl | rfl
          · have hb0 := q10 (12 * m + 1) 0 hm4 (by omega) (by omega)
            simp [q0] at hb0
            have hhalf : n / 2 = 12 * m + 1 := by omega
            rw [hhalf, hb0]
            simp only [q6, hnp97, hn97, ↓reduceIte]
            rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 1 by omega,
                show q / 2 = m by omega]
            simp [hq2]
          · have hb1 : (seq (12 * m + 2)).bits = [8 * m + 2] := by
              have h := q10 (12 * m + 2) 1 hm4 (by omega) (by omega)
              cases hxum : isXu m <;> simp [q0, q8, xuW1Offset, vwW1Offset, hxum] at h <;> exact h
            have hhalf : n / 2 = 12 * m + 2 := by omega
            rw [hhalf, hb1]
            simp only [q6, hnp97, hn97, ↓reduceIte]
            rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 3 by omega,
                show q / 2 = m by omega]
            simp [hq2]; tauto
          · have hb2 : (seq (12 * m + 3)).bits = [8 * m + 3] := by
              have h := q10 (12 * m + 3) 2 hm4 (by omega) (by omega)
              cases hxum : isXu m <;> simp [q0, q8, xuW1Offset, vwW1Offset, hxum] at h <;> exact h
            have hhalf : n / 2 = 12 * m + 3 := by omega
            rw [hhalf, hb2]
            simp only [q6, hnp97, hn97, ↓reduceIte]
            rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 5 by omega,
                show q / 2 = m by omega]
            simp [hq2]
          · have hb3 : (seq (12 * m + 4)).bits = [8 * m + 4] := by
              have h := q10 (12 * m + 4) 3 hm4 (by omega) (by omega)
              cases hxum : isXu m <;> simp [q0, q8, xuW1Offset, vwW1Offset, hxum] at h <;> exact h
            have hhalf : n / 2 = 12 * m + 4 := by omega
            rw [hhalf, hb3]
            simp only [q6, hnp97, hn97, ↓reduceIte]
            rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 7 by omega,
                show q / 2 = m by omega]
            simp [hq2]
          · have hb4 := q10 (12 * m + 5) 4 hm4 (by omega) (by omega)
            simp [q0] at hb4
            have hhalf : n / 2 = 12 * m + 5 := by omega
            rw [hhalf, hb4]
            simp only [q6, hnp97, hn97, ↓reduceIte]
            rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 9 by omega,
                show q / 2 = m by omega]
            simp [hq2]; tauto
          · exact absurd rfl hr11
      · have hqodd : q = 2 * m + 1 := by omega
        by_cases hxu : isXu q = true
        · have hxum : isXu m = true := by rw [hqodd, isXu_two_mul_add_one] at hxu; exact hxu
          by_cases hr11 : r = 11
          · subst hr11
            have hq1 : (n + 1 - 1) / 12 = q + 1 := by omega
            have hr0 : (n + 1 - 1) % 12 = 0 := by omega
            have hq1_ev : (q + 1) % 2 = 0 := by omega
            have hm1 : (q + 1) / 2 = m + 1 := by omega
            have hb11 : (seq (12 * m + 12)).bits = [8 * m + 9] := by
              have h := q10 (12 * m + 12) 11 hm4 (by omega) (by omega)
              cases hxum' : isXu m <;> simp [q0, q8, xuW1Offset, vwW1Offset, hxum'] at h <;> exact h
            have hhalf : n / 2 = 12 * m + 12 := by omega
            rw [hhalf, hb11]
            simp only [q6, hnp97, hn97, ↓reduceIte]
            rw [hq1, hr0, hm1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 11 by omega,
                show q / 2 = m by omega]
            simp [hq2, hxu, hq1_ev, hxum]
            omega
          · have hq1 : (n + 1 - 1) / 12 = q := by omega
            have hr1 : (n + 1 - 1) % 12 = r + 1 := by omega
            rcases hr_odd with rfl | rfl | rfl | rfl | rfl | rfl
            · have hb6 := q10 (12 * m + 7) 6 hm4 (by omega) (by omega)
              simp [q0] at hb6
              have hhalf : n / 2 = 12 * m + 7 := by omega
              rw [hhalf, hb6]
              simp only [q6, hnp97, hn97, ↓reduceIte]
              rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 1 by omega,
                  show q / 2 = m by omega]
              simp [hq2, hxu]
            · have hb7 : (seq (12 * m + 8)).bits = [8 * m + 6] := by
                have h := q10 (12 * m + 8) 7 hm4 (by omega) (by omega)
                cases hxum' : isXu m <;> simp [q0, q8, xuW1Offset, vwW1Offset, hxum'] at h <;> exact h
              have hhalf : n / 2 = 12 * m + 8 := by omega
              rw [hhalf, hb7]
              simp only [q6, hnp97, hn97, ↓reduceIte]
              rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 3 by omega,
                  show q / 2 = m by omega]
              simp [hq2, hxu]; tauto
            · have hb8 := q10 (12 * m + 9) 8 hm4 (by omega) (by omega)
              simp [q0, hxum] at hb8
              have hhalf : n / 2 = 12 * m + 9 := by omega
              rw [hhalf, hb8]
              simp only [q6, hnp97, hn97, ↓reduceIte]
              rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 5 by omega,
                  show q / 2 = m by omega]
              simp [hq2, hxu]
            · have hb9 := q10 (12 * m + 10) 9 hm4 (by omega) (by omega)
              simp [q0, q8, xuW1Offset, hxum] at hb9
              have hhalf : n / 2 = 12 * m + 10 := by omega
              rw [hhalf, hb9]
              simp only [q6, hnp97, hn97, ↓reduceIte]
              rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 7 by omega,
                  show q / 2 = m by omega]
              simp [hq2, hxu]
            · have hb10 := q10 (12 * m + 11) 10 hm4 (by omega) (by omega)
              simp [q0, q8, xuW1Offset, hxum] at hb10
              have hhalf : n / 2 = 12 * m + 11 := by omega
              rw [hhalf, hb10]
              simp only [q6, hnp97, hn97, ↓reduceIte]
              rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 9 by omega,
                  show q / 2 = m by omega]
              simp [hq2, hxu]
            · exact absurd rfl hr11
        · have hxuf : isXu q = false := Bool.eq_false_iff.mpr hxu
          have hxumf : isXu m = false := by
            rw [hqodd, isXu_two_mul_add_one] at hxuf; exact hxuf
          by_cases hr11 : r = 11
          · subst hr11
            have hq1 : (n + 1 - 1) / 12 = q + 1 := by omega
            have hr0 : (n + 1 - 1) % 12 = 0 := by omega
            have hq1_ev : (q + 1) % 2 = 0 := by omega
            have hm1 : (q + 1) / 2 = m + 1 := by omega
            have hb11 : (seq (12 * m + 12)).bits = [8 * m + 9] := by
              have h := q10 (12 * m + 12) 11 hm4 (by omega) (by omega)
              cases hxum' : isXu m <;> simp [q0, q8, xuW1Offset, vwW1Offset, hxum'] at h <;> exact h
            have hm10_s := (q2 m 10 hm4 (by omega)).2.2.1
            have hm10_val : (seq (12 * m + 11)).e1 = 4 * (m + 1) := by
              rw [hm10_s]; simp [q8, q0, hxumf]; omega
            have hhalf : n / 2 = 12 * m + 12 := by omega
            rw [hhalf, hb11]
            simp only [q6, hnp97, hn97, ↓reduceIte]
            rw [hq1, hr0, hm1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 11 by omega,
                show q / 2 = m by omega, hm10_val]
            simp [hq2, hxuf, hq1_ev, hxumf]
            omega
          · have hq1 : (n + 1 - 1) / 12 = q := by omega
            have hr1 : (n + 1 - 1) % 12 = r + 1 := by omega
            rcases hr_odd with rfl | rfl | rfl | rfl | rfl | rfl
            · have hb6 := q10 (12 * m + 7) 6 hm4 (by omega) (by omega)
              simp [q0] at hb6
              have hhalf : n / 2 = 12 * m + 7 := by omega
              rw [hhalf, hb6]
              simp only [q6, hnp97, hn97, ↓reduceIte]
              rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 1 by omega,
                  show q / 2 = m by omega]
              simp [hq2, hxuf]
            · have hb7 : (seq (12 * m + 8)).bits = [8 * m + 6] := by
                have h := q10 (12 * m + 8) 7 hm4 (by omega) (by omega)
                cases hxum' : isXu m <;> simp [q0, q8, xuW1Offset, vwW1Offset, hxum'] at h <;> exact h
              have hhalf : n / 2 = 12 * m + 8 := by omega
              rw [hhalf, hb7]
              simp only [q6, hnp97, hn97, ↓reduceIte]
              rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 3 by omega,
                  show q / 2 = m by omega]
              simp [hq2, hxuf]; tauto
            · have hb8 := q10 (12 * m + 9) 8 hm4 (by omega) (by omega)
              simp [q0, q8, vwW1Offset, hxumf] at hb8
              have hhalf : n / 2 = 12 * m + 9 := by omega
              rw [hhalf, hb8]
              simp only [q6, hnp97, hn97, ↓reduceIte]
              rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 5 by omega,
                  show q / 2 = m by omega]
              simp [hq2, hxuf]
            · have hb9 := q10 (12 * m + 10) 9 hm4 (by omega) (by omega)
              simp [q0, q8, vwW1Offset, hxumf] at hb9
              have hhalf : n / 2 = 12 * m + 10 := by omega
              rw [hhalf, hb9]
              simp only [q6, hnp97, hn97, ↓reduceIte]
              rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 7 by omega,
                  show q / 2 = m by omega]
              simp [hq2, hxuf]
            · have hb10 := q10 (12 * m + 11) 10 hm4 (by omega) (by omega)
              simp [q0, hxumf] at hb10
              have hhalf : n / 2 = 12 * m + 11 := by omega
              rw [hhalf, hb10]
              simp only [q6, hnp97, hn97, ↓reduceIte]
              rw [hq1, hr1, show (n - 1) / 12 = q by omega, show (n - 1) % 12 = 9 by omega,
                  show q / 2 = m by omega]
              simp [hq2, hxuf]; tauto
            · exact absurd rfl hr11

def WindowDisjoint (n : ℕ) : Prop :=
  ∀ j, (n + 1) / 2 ≤ j → j < n → (seq n).disjoint (seq j) = true

def FreeInvariant (n : ℕ) : Prop :=
  ∀ b : ℕ, b ∈ q6 n ↔ b < q12 n ∧ ∀ j, (n + 1) / 2 ≤ j → j < n → (seq j).hasBit b = false

lemma seq_invariant_all : ∀ n : ℕ, WindowDisjoint n ∧ FreeInvariant n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨fun j h1 h2 => by omega, fun b => ?_⟩
      have hfree : q6 0 = [] := by rw [freeList_eq_init (by omega)]; rfl
      have hE : q12 0 = 0 := by rw [nextE_eq_init (by omega)]; rfl
      simp [hfree, hE]
    | succ k =>
      have hfree_succ : FreeInvariant (k + 1) := by
        cases k with
        | zero =>
          intro b
          have hfree : q6 1 = [] := by rw [freeList_eq_init (by omega)]; rfl
          have hE : q12 1 = 0 := by rw [nextE_eq_init (by omega)]; rfl
          simp [hfree, hE]
        | succ k' =>
          set m := k' + 1
          obtain ⟨hw_m, hf_m⟩ := ih m (by omega)
          by_cases hmod : m % 2 = 1
          · have hwin : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
            have hstep := seq_free_odd_step m (by omega) hmod
            cases hsm : seq m with
            | zero => simp [hsm] at hstep
            | one e =>
              simp [hsm] at hstep
              have hEn : q12 (m + 1) = q12 m + 1 := by
                have := seq_nextE_step m (by omega); simp [hsm, Term.isOne] at this; exact this
              intro b
              rw [hstep.2, hf_m, hEn, hwin]
              constructor
              · rintro ⟨hbE, hfa⟩
                refine ⟨by omega, fun j hj1 hj2 => ?_⟩
                by_cases hjm : j = m
                · subst hjm; simp [hsm, Term.hasBit]; omega
                · exact hfa j hj1 (by omega)
              · rintro ⟨hbE, hfa⟩
                have hbm := hfa m (by omega) (by omega)
                simp [hsm, Term.hasBit, hstep.1] at hbm
                exact ⟨by omega, fun j hj1 hj2 => hfa j hj1 (by omega)⟩
            | two a b0 =>
              simp [hsm] at hstep
              rcases hstep with ⟨_, _, _, heqv⟩
              have hEn : q12 (m + 1) = q12 m := by
                have := seq_nextE_step m (by omega); simp [hsm, Term.isOne] at this; exact this
              intro b
              rw [heqv, hf_m, hEn, hwin]
              constructor
              · rintro ⟨⟨hbE, hfa⟩, hba, hbb⟩
                refine ⟨hbE, fun j hj1 hj2 => ?_⟩
                by_cases hjm : j = m
                · subst hjm; simp [hsm, Term.hasBit, Ne.symm hba, Ne.symm hbb]
                · exact hfa j hj1 (by omega)
              · rintro ⟨hbE, hfa⟩
                have hbm := hfa m (by omega) (by omega)
                simp [hsm, Term.hasBit] at hbm
                refine ⟨⟨hbE, fun j hj1 hj2 => hfa j hj1 (by omega)⟩, Ne.symm hbm.1, Ne.symm hbm.2⟩
          · have hev : m % 2 = 0 := by omega
            have hm2 : 2 ≤ m := by omega
            have hsm := seq_even_isOne m hm2 hev
            have hstep := seq_free_even_step m hm2 hev
            have hEn : q12 (m + 1) = q12 m + 1 := by
              have := seq_nextE_step m (by omega); simp [hsm, Term.isOne] at this; exact this
            have h_t_ge1 : 1 ≤ m / 2 := by omega
            have ht_lt_E : ∀ b ∈ (seq (m / 2)).bits, b < q12 m := by
              intro b hb
              have he := seq_e1_lt_nextE (m / 2) h_t_ge1
              have hw := seq_wf (m / 2)
              have hstep_half := seq_nextE_step (m / 2) h_t_ge1
              have hmono := nextE_mono h_t_ge1 (by omega : m / 2 ≤ m)
              have hmono1 := nextE_mono (by omega : 1 ≤ m / 2 + 1) (by omega : m / 2 + 1 ≤ m)
              cases hst : seq (m / 2) <;> simp [hst, Term.bits, Term.wf, Term.isOne, Term.e1] at hb he hw hstep_half
              · subst hb; omega
              · rcases hb with rfl | rfl <;> omega
            intro b
            rw [hstep, hf_m, hEn]
            constructor
            · rintro (⟨hbE, hfa⟩ | hbt)
              · refine ⟨by omega, fun j hj1 hj2 => ?_⟩
                by_cases hjm : j = m
                · subst hjm; simp [hsm, Term.hasBit]; omega
                · exact hfa j (by omega) (by omega)
              · refine ⟨by have := ht_lt_E b hbt; omega, fun j hj1 hj2 => ?_⟩
                by_cases hjm : j = m
                · subst hjm; have := ht_lt_E b hbt; simp [hsm, Term.hasBit]; omega
                · have hjm_lt : j < m := by omega
                  have hwj := (ih j (by omega)).1 (m / 2) (by omega) (by omega)
                  rw [disjoint_iff_hasBit] at hwj
                  have hbt' : (seq (m / 2)).hasBit b = true := (hasBit_iff_mem_bits _ _).mpr hbt
                  by_contra hjt
                  simp only [Bool.not_eq_false] at hjt
                  exact hwj b ⟨hjt, hbt'⟩
            · rintro ⟨hbE, hfa⟩
              have hbm := hfa m (by omega) (by omega)
              simp [hsm, Term.hasBit] at hbm
              have hbE' : b < q12 m := by omega
              by_cases hbt : (seq (m / 2)).hasBit b = true
              · right; exact (hasBit_iff_mem_bits _ _).mp hbt
              · left
                refine ⟨hbE', fun j hj1 hj2 => ?_⟩
                by_cases hjt : j = m / 2
                · subst hjt; exact Bool.eq_false_iff.mpr hbt
                · exact hfa j (by omega) (by omega)
      refine ⟨?_, hfree_succ⟩
      intro j hj1 hj2
      rw [disjoint_iff_hasBit]
      intro b ⟨hbn, hbj⟩
      by_cases hone : (seq (k + 1)).isOne = true
      · have hsn := seq_e1_lt_nextE (k + 1) (by omega)
        simp only [hone, ↓reduceIte] at hsn
        cases hsk : seq (k + 1) <;> simp [hsk, Term.isOne, Term.e1] at hone hsn
        rw [hsk, Term.hasBit, decide_eq_true_eq] at hbn
        rw [← hbn] at hbj
        by_cases hj0 : j = 0
        · subst hj0; rw [q5 (by omega)] at hbj; simp [q11, Term.hasBit] at hbj
        · have hej := seq_e1_lt_nextE j (by omega)
          have hstepj := seq_nextE_step j (by omega)
          have hmono := nextE_mono (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ k + 1)
          have hlt_j : (seq j).e1 < q12 (k + 1) := by split_ifs at hej hstepj <;> omega
          have hle_j : b ≤ (seq j).e1 := by
            have hwj := seq_wf j
            cases hsj : seq j <;> simp [hsj, Term.hasBit, Term.wf, Term.e1] at hbj hwj ⊢ <;>
              rcases hbj with rfl | rfl <;> omega
          omega
      · have htwo_not_even : ¬ (k + 1) % 2 = 0 := by
          intro hev
          have hs := seq_even_isOne (k + 1) (by omega) hev
          rw [hs] at hone; simp [Term.isOne] at hone
        have hodd : (k + 1) % 2 = 1 := by omega
        have hstep := seq_free_odd_step (k + 1) (by omega) hodd
        cases hsk : seq (k + 1) with
        | zero => simp [hsk] at hstep
        | one _ => simp [hsk, Term.isOne] at hone
        | two a b0 =>
          simp [hsk] at hstep
          have hbin : b ∈ q6 (k + 1) := by
            rw [hsk, Term.hasBit] at hbn
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hbn
            rcases hbn with rfl | rfl <;> [exact hstep.1; exact hstep.2.1]
          have hff := ((hfree_succ b).mp hbin).2 j hj1 hj2
          rw [hbj] at hff; simp at hff

lemma seq_disjoint : ∀ n j : ℕ, (n + 1) / 2 ≤ j → j < n → (seq n).val &&& (seq j).val = 0 := by
  intro n j hj1 hj2
  rw [disjoint_iff_land (seq_wf n) (seq_wf j)]
  exact (seq_invariant_all n).1 j hj1 hj2

lemma exists_one_of_lt_nextE : ∀ n b : ℕ, b < q12 n → ∃ k < n, seq k = .one b := by
  intro n
  induction n with
  | zero =>
    intro b hb
    have hE : q12 0 = 0 := by rw [nextE_eq_init (by omega)]; rfl
    omega
  | succ k ih =>
    intro b hb
    by_cases hk0 : k = 0
    · subst hk0
      simp [q12, initE] at hb
    · have hk1 : 1 ≤ k := by omega
      have hstep := seq_nextE_step k hk1
      rw [hstep] at hb
      by_cases hone : (seq k).isOne = true
      · simp only [hone, ↓reduceIte] at hb
        by_cases hbk : b < q12 k
        · obtain ⟨j, hj, hj_eq⟩ := ih b hbk
          exact ⟨j, by omega, hj_eq⟩
        · have hbe : b = q12 k := by omega
          subst hbe
          have he1 := seq_e1_lt_nextE k hk1
          simp only [hone, ↓reduceIte] at he1
          cases hsk : seq k with
          | zero => simp [hsk, Term.isOne] at hone
          | one e =>
            simp [hsk, Term.e1] at he1
            exact ⟨k, by omega, by rw [hsk, he1]⟩
          | two _ _ => simp [hsk, Term.isOne] at hone
      · simp only [hone] at hb
        obtain ⟨j, hj, hj_eq⟩ := ih b hb
        exact ⟨j, by omega, hj_eq⟩

lemma seq_two_lt_pow_nextE {n : ℕ} (hn1 : 1 ≤ n) : (seq n).val ≤ 2 ^ (q12 n) := by
  have hwf := seq_wf n
  have he := seq_e1_lt_nextE n hn1
  cases hsn : seq n with
  | zero => simp [Term.val]
  | one e =>
    simp [hsn, Term.isOne, Term.e1] at he
    rw [he]; simp [Term.val]
  | two a b =>
    simp [hsn, Term.isOne, Term.e1] at he
    have hlt := val_lt_pow_succ_e1 (seq n) hwf (by simp [hsn])
    rw [hsn, Term.e1] at hlt
    have hp : 2 ^ (b + 1) ≤ 2 ^ q12 n := Nat.pow_le_pow_right (show 0 < 2 by omega) (by omega)
    omega

def freeListBranch (q r m0 : ℕ) : List ℕ :=
  if q % 2 = 0 then
    match r with
    | 0 => [if isXu (m0 - 1) then 8 * m0 else 4 * m0, 8 * m0 + 1]
    | 1 => []
    | 2 => [(seq (12 * m0 + 1)).e0, (seq (12 * m0 + 1)).e1]
    | 3 => [(seq (12 * m0 + 1)).e0, (seq (12 * m0 + 1)).e1]
    | 4 => [(seq (12 * m0 + 1)).e0, (seq (12 * m0 + 1)).e1, 8 * m0 + 2]
    | 5 => [(seq (12 * m0 + 1)).e1]
    | 6 => [(seq (12 * m0 + 1)).e1, 8 * m0 + 3]
    | 7 => []
    | 8 => [8 * m0 + 4]
    | 9 => [8 * m0 + 4]
    | 10 => [(seq (12 * m0 + 5)).e0, (seq (12 * m0 + 5)).e1, 8 * m0 + 4]
    | _ => [(seq (12 * m0 + 5)).e1]
  else if ! isXu q then
    match r with
    | 0 => [(seq (12 * m0 + 5)).e1, 8 * m0 + 5]
    | 1 => []
    | 2 => [(seq (12 * m0 + 7)).e0, (seq (12 * m0 + 7)).e1]
    | 3 => [(seq (12 * m0 + 7)).e0, (seq (12 * m0 + 7)).e1]
    | 4 => [(seq (12 * m0 + 7)).e0, (seq (12 * m0 + 7)).e1, 8 * m0 + 6]
    | 5 => [(seq (12 * m0 + 7)).e1]
    | 6 => [(seq (12 * m0 + 7)).e1, 8 * m0 + 7]
    | 7 => []
    | 8 => [8 * m0 + 8]
    | 9 => [8 * m0 + 8]
    | 10 => [(seq (12 * m0 + 11)).e0, (seq (12 * m0 + 11)).e1, 8 * m0 + 8]
    | _ => [(seq (12 * m0 + 11)).e1]
  else
    match r with
    | 0 => [(seq (12 * m0 + 5)).e1, 8 * m0 + 5]
    | 1 => []
    | 2 => [(seq (12 * m0 + 7)).e0, (seq (12 * m0 + 7)).e1]
    | 3 => [(seq (12 * m0 + 7)).e0, (seq (12 * m0 + 7)).e1]
    | 4 => [(seq (12 * m0 + 7)).e0, (seq (12 * m0 + 7)).e1, 8 * m0 + 6]
    | 5 => [(seq (12 * m0 + 7)).e1]
    | 6 => [(seq (12 * m0 + 7)).e1, (seq (12 * m0 + 9)).e0, (seq (12 * m0 + 9)).e1]
    | 7 => [(seq (12 * m0 + 9)).e0]
    | 8 => [(seq (12 * m0 + 9)).e0, 8 * m0 + 7]
    | 9 => []
    | 10 => [8 * m0 + 8]
    | _ => [8 * m0 + 8]

def seqBranch (q r m0 : ℕ) : Term :=
  if q % 2 = 0 then
    match r with
    | 0 => .two (if isXu (m0 - 1) then 8 * m0 else 4 * m0) (8 * m0 + 1)
    | 1 => .one (16 * m0 + 2)
    | 2 => .one (16 * m0 + 3)
    | 3 => .one (16 * m0 + 4)
    | 4 => .two (seq (12 * m0 + 1)).e0 (8 * m0 + 2)
    | 5 => .one (16 * m0 + 5)
    | 6 => .two (seq (12 * m0 + 1)).e1 (8 * m0 + 3)
    | 7 => .one (16 * m0 + 6)
    | 8 => .one (16 * m0 + 7)
    | 9 => .one (16 * m0 + 8)
    | 10 => .two (seq (12 * m0 + 5)).e0 (8 * m0 + 4)
    | _ => .one (16 * m0 + 9)
  else if ! isXu q then
    match r with
    | 0 => .two (seq (12 * m0 + 5)).e1 (8 * m0 + 5)
    | 1 => .one (16 * m0 + 10)
    | 2 => .one (16 * m0 + 11)
    | 3 => .one (16 * m0 + 12)
    | 4 => .two (seq (12 * m0 + 7)).e0 (8 * m0 + 6)
    | 5 => .one (16 * m0 + 13)
    | 6 => .two (seq (12 * m0 + 7)).e1 (8 * m0 + 7)
    | 7 => .one (16 * m0 + 14)
    | 8 => .one (16 * m0 + 15)
    | 9 => .one (16 * m0 + 16)
    | 10 => .two (seq (12 * m0 + 11)).e0 (8 * m0 + 8)
    | _ => .one (16 * m0 + 17)
  else
    match r with
    | 0 => .two (seq (12 * m0 + 5)).e1 (8 * m0 + 5)
    | 1 => .one (16 * m0 + 10)
    | 2 => .one (16 * m0 + 11)
    | 3 => .one (16 * m0 + 12)
    | 4 => .two (seq (12 * m0 + 7)).e0 (8 * m0 + 6)
    | 5 => .one (16 * m0 + 13)
    | 6 => .two (seq (12 * m0 + 7)).e1 (seq (12 * m0 + 9)).e1
    | 7 => .one (16 * m0 + 14)
    | 8 => .two (seq (12 * m0 + 9)).e0 (8 * m0 + 7)
    | 9 => .one (16 * m0 + 15)
    | 10 => .one (16 * m0 + 16)
    | _ => .one (16 * m0 + 17)

lemma seq_least : ∀ n m : ℕ, 1 ≤ n → m < (seq n).val →
    (∀ j < n, m ≠ (seq j).val) →
    (∀ j, (n + 1) / 2 ≤ j → j < n → m &&& (seq j).val = 0) →
    False := by
  intro n m hn1 q13 q14 hland
  have hm_lt_E : m < 2 ^ q12 n := lt_of_lt_of_le q13 (seq_two_lt_pow_nextE hn1)
  have q1 : ∀ k, m.testBit k = true → k ∈ q6 n := by
    intro k hk
    have hk_lt_E : k < q12 n := by
      by_contra hge
      have hp : 2 ^ q12 n ≤ 2 ^ k := Nat.pow_le_pow_right (show 0 < 2 by omega) (by omega)
      have hf : m.testBit k = false := Nat.testBit_eq_false_of_lt (by omega)
      rw [hk] at hf; simp at hf
    rw [(seq_invariant_all n).2 k]
    refine ⟨hk_lt_E, fun j hj1 hj2 => ?_⟩
    exact land_hasBit_eq_false (seq_wf j) (hland j hj1 hj2) hk
  by_cases hn97 : n < 97
  · have hmem : n ∈ List.range 97 := by rw [List.mem_range]; exact hn97
    have hc := (List.all_eq_true.mp check_init_fast) n hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hn0 : (n == 0) = false := by simp; omega
    have hsub := hc.2
    simp [hn0] at hsub
    rw [freeList_eq_init hn97] at q1
    rw [q5 hn97] at q13
    have hz : m = 0 → False := fun hm0 => q14 0 hn1 (by rw [hm0, q5 (by omega)]; rfl)
    have q4 : ∀ x, x < initE n → m = 2 ^ x → False := by
      intro x hx hmx
      obtain ⟨k, hkn, hsk⟩ := exists_one_of_lt_nextE n x (by rw [nextE_eq_init hn97]; exact hx)
      exact q14 k hkn (by rw [hmx, hsk, Term.val])
    have q7 : ∀ x ∈ initFree n, x < initE n :=
      fun x hx => by simpa [decide_eq_true_eq] using List.all_eq_true.mp hc.1.1.1.1.2 x hx
    cases hfl : initFree n with
    | nil =>
      rw [hfl] at q1
      exact hz (sum_mem_nil q1)
    | cons a tl =>
      cases tl with
      | nil =>
        rw [hfl] at q1
        rcases sum_mem_one q1 with hm0 | hma
        · exact hz hm0
        · exact q4 a (q7 a (by simp [hfl])) hma
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          simp [hfl] at hsub
          rw [hfl] at q1
          have haE : a < initE n := q7 a (by simp [hfl])
          have hbE : b < initE n := q7 b (by simp [hfl])
          rcases sum_mem_two q1 with hm0 | hma | hmb | hmab
          · exact hz hm0
          · exact q4 a haE hma
          · exact q4 b hbE hmb
          · rcases hsub.2 with hti | ⟨_, j, hj, hj_eq⟩
            · rw [hti, Term.val] at q13; omega
            · exact q14 j hj (by rw [hmab, q5 (by omega), hj_eq, Term.val])
        | cons c tl3 =>
          cases tl3 with
          | nil =>
            simp [hfl] at hsub
            rw [hfl] at q1
            have haE := q7 a (by simp [hfl])
            have hbE := q7 b (by simp [hfl])
            have hcE := q7 c (by simp [hfl])
            rcases hsub with ⟨⟨hab, hbc⟩, hcases⟩
            have hpos_b : 0 < 2 ^ b := Nat.pow_pos (by omega)
            have h2a_lt_b : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hab
            have h2b_lt_c : 2 ^ b < 2 ^ c := Nat.pow_lt_pow_right (by omega) hbc
            have h2a_lt_c : 2 ^ a < 2 ^ c := Nat.pow_lt_pow_right (by omega) (by omega)
            rcases sum_mem_three q1 with
              hm0 | hma | hmb | hmc | hmab | hmac | hmbc | hmabc
            · exact hz hm0
            · exact q4 a haE hma
            · exact q4 b hbE hmb
            · exact q4 c hcE hmc
            · rcases hcases with hti | ⟨_, j, hj, hj_eq⟩
              · rw [hti, Term.val] at q13; omega
              · exact q14 j hj (by rw [hmab, q5 (by omega), hj_eq, Term.val])
            · rcases hcases with hti | ⟨hti, _⟩
              · rw [hti, Term.val] at q13; omega
              · rw [hti, Term.val] at q13; omega
            · rcases hcases with hti | ⟨hti, _⟩
              · rw [hti, Term.val] at q13; omega
              · rw [hti, Term.val] at q13; omega
            · rcases hcases with hti | ⟨hti, _⟩
              · rw [hti, Term.val] at q13; omega
              · rw [hti, Term.val] at q13; omega
          | cons _ _ => simp [hfl] at hsub
  · have hz : m = 0 → False := fun hm0 => q14 0 hn1 (by rw [hm0, q5 (by omega)]; rfl)
    have q4 : ∀ x, x < q12 n → m = 2 ^ x → False := by
      intro x hx hmx
      obtain ⟨k, hkn, hsk⟩ := exists_one_of_lt_nextE n x hx
      exact q14 k hkn (by rw [hmx, hsk, Term.val])
    have q7 : ∀ x ∈ q6 n, x < q12 n := fun x hx => freeList_lt_nextE n x hx
    set q := (n - 1) / 12
    set r := (n - 1) % 12
    set m0 := q / 2
    have h_q_eq : q = (n - 1) / 12 := rfl
    have h_r_eq : r = (n - 1) % 12 := rfl
    have h_m0_eq : m0 = q / 2 := rfl
    clear_value q r m0
    have hq8 : 8 ≤ q := by omega
    have hm4 : 4 ≤ m0 := by omega
    have q3 : q6 n = freeListBranch q r m0 := by
      simp only [q6, hn97, ↓reduceIte]
      rw [show (n - 1) / 12 = q by omega, show (n - 1) % 12 = r by omega,
          show q / 2 = m0 by omega]
      rfl
    have q15 : seq n = seqBranch q r m0 := by
      rw [seq.eq_def, dif_neg hn97]; dsimp only
      rw [show (n - 1) / 12 = q by omega, show (n - 1) % 12 = r by omega,
          show q / 2 = m0 by omega]
      rfl
    by_cases hq2 : q % 2 = 0
    · have hxuf : isXu q = false := by
        rw [show q = 2 * m0 by omega]; exact isXu_two_mul m0 (by omega)
      have hm0_0 := q2 m0 0 hm4 (by omega)
      have hm0_4 := q2 m0 4 hm4 (by omega)
      have hwf0 := seq_wf (12 * m0 + 1)
      have hwf4 := seq_wf (12 * m0 + 5)
      have htwo0 : ∃ a0 b0, a0 < b0 ∧ seq (12 * m0 + 1) = .two a0 b0 ∧
          (seq (12 * m0 + 1)).e0 = a0 ∧ (seq (12 * m0 + 1)).e1 = b0 := by
        cases h : seq (12 * m0 + 1) with
        | zero => simp [h, Term.isTwo, q0] at hm0_0
        | one _ => simp [h, Term.isTwo, q0] at hm0_0
        | two a0 b0 =>
          simp [h, Term.wf] at hwf0
          exact ⟨a0, b0, hwf0, rfl, rfl, rfl⟩
      have htwo4 : ∃ a4 b4, a4 < b4 ∧ seq (12 * m0 + 5) = .two a4 b4 ∧
          (seq (12 * m0 + 5)).e0 = a4 ∧ (seq (12 * m0 + 5)).e1 = b4 := by
        cases h : seq (12 * m0 + 5) with
        | zero => simp [h, Term.isTwo, q0] at hm0_4
        | one _ => simp [h, Term.isTwo, q0] at hm0_4
        | two a4 b4 =>
          simp [h, Term.wf] at hwf4
          exact ⟨a4, b4, hwf4, rfl, rfl, rfl⟩
      rcases htwo0 with ⟨a0, b0, hab0, hs0, he0_0, he1_0⟩
      rcases htwo4 with ⟨a4, b4, hab4, hs4, he0_4, he1_4⟩
      have hb0_val : b0 = 4 * m0 + 1 := by rw [← he1_0, hm0_0.2.2.1]; simp [q8, q0]
      have hb4_val : b4 = 4 * m0 + 2 := by rw [← he1_4, hm0_4.2.2.1]; simp [q8, q0]
      simp only [freeListBranch, seqBranch, hq2, ↓reduceIte] at q3 q15
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
          r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at q3 q15
      · rw [q3] at q1
        rw [q15, Term.val] at q13
        have ha : (if isXu (m0 - 1) then 8 * m0 else 4 * m0) ∈ q6 n := by rw [q3]; simp
        have hb : 8 * m0 + 1 ∈ q6 n := by rw [q3]; simp
        rcases sum_mem_two q1 with hm0' | hma | hmb | hmab
        · exact hz hm0'
        · exact q4 _ (q7 _ ha) hma
        · exact q4 _ (q7 _ hb) hmb
        · omega
      · rw [q3] at q1; exact hz (sum_mem_nil q1)
      · rw [q3, he0_0, he1_0] at q1
        have ha := q7 a0 (by rw [q3, he0_0]; simp)
        have hb := q7 b0 (by rw [q3, he1_0]; simp)
        rcases sum_mem_two q1 with hm0' | hma | hmb | hmab
        · exact hz hm0'
        · exact q4 a0 ha hma
        · exact q4 b0 hb hmb
        · exact q14 (12 * m0 + 1) (by omega) (by rw [hmab, hs0, Term.val])
      · rw [q3, he0_0, he1_0] at q1
        have ha := q7 a0 (by rw [q3, he0_0]; simp)
        have hb := q7 b0 (by rw [q3, he1_0]; simp)
        rcases sum_mem_two q1 with hm0' | hma | hmb | hmab
        · exact hz hm0'
        · exact q4 a0 ha hma
        · exact q4 b0 hb hmb
        · exact q14 (12 * m0 + 1) (by omega) (by rw [hmab, hs0, Term.val])
      · rw [q3, he0_0, he1_0] at q1
        rw [q15, he0_0, Term.val] at q13
        have ha := q7 a0 (by rw [q3, he0_0]; simp)
        have hb := q7 b0 (by rw [q3, he1_0]; simp)
        have hc := q7 (8 * m0 + 2) (by rw [q3]; simp)
        have h1 : 2 ^ b0 < 2 ^ (8 * m0 + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
        have h2 : 2 ^ a0 < 2 ^ b0 := Nat.pow_lt_pow_right (by omega) hab0
        rcases sum_mem_three q1 with hm0' | hma | hmb | hmc | hmab | hmac | hmbc | hmabc
        · exact hz hm0'
        · exact q4 a0 ha hma
        · exact q4 b0 hb hmb
        · exact q4 (8 * m0 + 2) hc hmc
        · exact q14 (12 * m0 + 1) (by omega) (by rw [hmab, hs0, Term.val])
        · omega
        · omega
        · rw [hmabc] at q13; exact absurd q13 (Nat.not_lt_of_ge (Nat.add_le_add_right (Nat.le_add_right _ _) _))
      · rw [q3] at q1
        have hb := q7 _ (by rw [q3]; exact .head _)
        rcases sum_mem_one q1 with hm0' | hma
        · exact hz hm0'
        · exact q4 _ hb hma
      · rw [q3, he1_0] at q1
        rw [q15, he1_0, Term.val] at q13
        have hb := q7 b0 (by rw [q3, he1_0]; simp)
        have hc := q7 (8 * m0 + 3) (by rw [q3]; simp)
        rcases sum_mem_two q1 with hm0' | hmb | hmc | hmbc
        · exact hz hm0'
        · exact q4 b0 hb hmb
        · exact q4 (8 * m0 + 3) hc hmc
        · omega
      · rw [q3] at q1; exact hz (sum_mem_nil q1)
      · rw [q3] at q1
        have ha := q7 (8 * m0 + 4) (by rw [q3]; simp)
        rcases sum_mem_one q1 with hm0' | hma
        · exact hz hm0'
        · exact q4 _ ha hma
      · rw [q3] at q1
        have ha := q7 (8 * m0 + 4) (by rw [q3]; simp)
        rcases sum_mem_one q1 with hm0' | hma
        · exact hz hm0'
        · exact q4 _ ha hma
      · rw [q3, he0_4, he1_4] at q1
        rw [q15, he0_4, Term.val] at q13
        have ha := q7 a4 (by rw [q3, he0_4]; simp)
        have hb := q7 b4 (by rw [q3, he1_4]; simp)
        have hc := q7 (8 * m0 + 4) (by rw [q3]; simp)
        have h1 : 2 ^ b4 < 2 ^ (8 * m0 + 4) := Nat.pow_lt_pow_right (by omega) (by omega)
        have h2 : 2 ^ a4 < 2 ^ b4 := Nat.pow_lt_pow_right (by omega) hab4
        rcases sum_mem_three q1 with hm0' | hma | hmb | hmc | hmab | hmac | hmbc | hmabc
        · exact hz hm0'
        · exact q4 a4 ha hma
        · exact q4 b4 hb hmb
        · exact q4 (8 * m0 + 4) hc hmc
        · exact q14 (12 * m0 + 5) (by omega) (by rw [hmab, hs4, Term.val])
        · omega
        · omega
        · rw [hmabc] at q13; exact absurd q13 (Nat.not_lt_of_ge (Nat.add_le_add_right (Nat.le_add_right _ _) _))
      · rw [q3] at q1
        have hb := q7 _ (by rw [q3]; exact .head _)
        rcases sum_mem_one q1 with hm0' | hma
        · exact hz hm0'
        · exact q4 _ hb hma
    · by_cases hxu : isXu q = true
      · have hq11 : 11 ≤ q := (isXu_ge_eight hq8 hxu).2
        have hm5 : 5 ≤ m0 := by omega
        have hxum : isXu m0 = true := by
          rw [show q = 2 * m0 + 1 by omega, isXu_two_mul_add_one] at hxu; exact hxu
        have hm0_4 := q2 m0 4 hm4 (by omega)
        have hm0_6 := q2 m0 6 hm4 (by omega)
        have hm0_8 := q2 m0 8 hm4 (by omega)
        have hwf6 := seq_wf (12 * m0 + 7)
        have hwf8 := seq_wf (12 * m0 + 9)
        have htwo6 : ∃ a6 b6, a6 < b6 ∧ seq (12 * m0 + 7) = .two a6 b6 ∧
            (seq (12 * m0 + 7)).e0 = a6 ∧ (seq (12 * m0 + 7)).e1 = b6 := by
          cases h : seq (12 * m0 + 7) with
          | zero => simp [h, Term.isTwo, q0] at hm0_6
          | one _ => simp [h, Term.isTwo, q0] at hm0_6
          | two a6 b6 => simp [h, Term.wf] at hwf6; exact ⟨a6, b6, hwf6, rfl, rfl, rfl⟩
        have htwo8 : ∃ a8 b8, a8 < b8 ∧ seq (12 * m0 + 9) = .two a8 b8 ∧
            (seq (12 * m0 + 9)).e0 = a8 ∧ (seq (12 * m0 + 9)).e1 = b8 := by
          cases h : seq (12 * m0 + 9) with
          | zero => simp [h, Term.isTwo, q0, hxum] at hm0_8
          | one _ => simp [h, Term.isTwo, q0, hxum] at hm0_8
          | two a8 b8 => simp [h, Term.wf] at hwf8; exact ⟨a8, b8, hwf8, rfl, rfl, rfl⟩
        rcases htwo6 with ⟨a6, b6, hab6, hs6, he0_6, he1_6⟩
        rcases htwo8 with ⟨a8, b8, hab8, hs8, he0_8, he1_8⟩
        have hb6_val : b6 = if m0 = 5 then 5 else if m0 = 7 then 7 else 2 * m0 + 1 := by
          rw [← he1_6, hm0_6.2.2.1]; simp [q8, q0, hxum]
        have hb8_val : b8 = 4 * m0 + 3 := by
          rw [← he1_8, hm0_8.2.2.1]; simp [q8, q0, hxum]
        have ha8_val : a8 = 11 ∨ a8 = 15 := by rw [← he0_8]; exact hm0_8.2.2.2 hxum rfl
        simp only [freeListBranch, seqBranch, hq2, hxu, Bool.not_true, ↓reduceIte] at q3 q15
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
            r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp at q3 q15
        · rw [q3] at q1; rw [q15, Term.val] at q13
          have ha := q7 _ (by rw [q3]; exact .head _)
          have hb := q7 (8 * m0 + 5) (by rw [q3]; simp)
          rcases sum_mem_two q1 with hm0' | hma | hmb | hmab
          · exact hz hm0'
          · exact q4 _ ha hma
          · exact q4 _ hb hmb
          · omega
        · rw [q3] at q1; exact hz (sum_mem_nil q1)
        · rw [q3, he0_6, he1_6] at q1
          have ha := q7 a6 (by rw [q3, he0_6]; simp)
          have hb := q7 b6 (by rw [q3, he1_6]; simp)
          rcases sum_mem_two q1 with hm0' | hma | hmb | hmab
          · exact hz hm0'
          · exact q4 a6 ha hma
          · exact q4 b6 hb hmb
          · exact q14 (12 * m0 + 7) (by omega) (by rw [hmab, hs6, Term.val])
        · rw [q3, he0_6, he1_6] at q1
          have ha := q7 a6 (by rw [q3, he0_6]; simp)
          have hb := q7 b6 (by rw [q3, he1_6]; simp)
          rcases sum_mem_two q1 with hm0' | hma | hmb | hmab
          · exact hz hm0'
          · exact q4 a6 ha hma
          · exact q4 b6 hb hmb
          · exact q14 (12 * m0 + 7) (by omega) (by rw [hmab, hs6, Term.val])
        · rw [q3, he0_6, he1_6] at q1
          rw [q15, he0_6, Term.val] at q13
          have ha := q7 a6 (by rw [q3, he0_6]; simp)
          have hb := q7 b6 (by rw [q3, he1_6]; simp)
          have hc := q7 (8 * m0 + 6) (by rw [q3]; simp)
          have hb6_lt : b6 < 8 * m0 + 6 := by split_ifs at hb6_val <;> omega
          have h1 : 2 ^ b6 < 2 ^ (8 * m0 + 6) := Nat.pow_lt_pow_right (by omega) hb6_lt
          have h2 : 2 ^ a6 < 2 ^ b6 := Nat.pow_lt_pow_right (by omega) hab6
          rcases sum_mem_three q1 with hm0' | hma | hmb | hmc | hmab | hmac | hmbc | hmabc
          · exact hz hm0'
          · exact q4 a6 ha hma
          · exact q4 b6 hb hmb
          · exact q4 (8 * m0 + 6) hc hmc
          · exact q14 (12 * m0 + 7) (by omega) (by rw [hmab, hs6, Term.val])
          · omega
          · omega
          · rw [hmabc] at q13; exact absurd q13 (Nat.not_lt_of_ge (Nat.add_le_add_right (Nat.le_add_right _ _) _))
        · rw [q3] at q1
          have hb := q7 _ (by rw [q3]; exact .head _)
          rcases sum_mem_one q1 with hm0' | hma
          · exact hz hm0'
          · exact q4 _ hb hma
        · rw [q3, he1_6, he0_8, he1_8] at q1
          rw [q15, he1_6, he1_8, Term.val] at q13
          have hgb := q7 b6 (by rw [q3, he1_6]; simp)
          have hha := q7 a8 (by rw [q3, he0_8]; simp)
          have hib := q7 b8 (by rw [q3, he1_8]; simp)
          have hanc : ∃ idx < n, seq idx = .two (min b6 a8) (max b6 a8) := by
            by_cases hm5_eq : m0 = 5
            · subst hm5_eq
              have hha11 : a8 = 11 := by
                have hseq69 : seq 69 = .two 11 23 := by rw [q5 (by omega)]; rfl
                rw [hseq69, Term.e0] at he0_8; exact he0_8.symm
              rw [hb6_val, hha11]; simp
              refine ⟨33, by omega, by rw [q5 (by omega)]; rfl⟩
            · by_cases hm7_eq : m0 = 7
              · subst hm7_eq
                have hha15 : a8 = 15 := by
                  have hseq93 : seq 93 = .two 15 31 := by rw [q5 (by omega)]; rfl
                  rw [hseq93, Term.e0] at he0_8; exact he0_8.symm
                rw [hb6_val, hha15]; simp
                refine ⟨45, by omega, by rw [q5 (by omega)]; rfl⟩
              · have hm_ge11 : 11 ≤ m0 := by
                  by_contra hlt
                  have hc : m0 = 6 ∨ m0 = 8 ∨ m0 = 9 ∨ m0 = 10 := by omega
                  rcases hc with rfl | rfl | rfl | rfl <;> revert hxum <;> decide
                have hm0_odd : m0 % 2 = 1 := (isXu_ge_eight (by omega) hxum).1
                set m1 := (m0 - 1) / 2
                have hm1_5 : 5 ≤ m1 := by omega
                have hxum1 : isXu m1 = true := by
                  rw [show m0 = 2 * m1 + 1 by omega, isXu_two_mul_add_one] at hxum; exact hxum
                have hseq_m0_7 : seq (12 * m0 + 7) =
                    .two (seq (12 * m1 + 7)).e1 (seq (12 * m1 + 9)).e1 := by
                  rw [seq.eq_def, dif_neg (by omega)]; dsimp only
                  rw [show (12 * m0 + 7 - 1) / 12 = m0 by omega,
                      show (12 * m0 + 7 - 1) % 12 = 6 by omega,
                      show m0 / 2 = m1 by omega]
                  simp [hm0_odd, hxum]
                have hseq_m0_9 : seq (12 * m0 + 9) =
                    .two (seq (12 * m1 + 9)).e0 (8 * m1 + 7) := by
                  rw [seq.eq_def, dif_neg (by omega)]; dsimp only
                  rw [show (12 * m0 + 9 - 1) / 12 = m0 by omega,
                      show (12 * m0 + 9 - 1) % 12 = 8 by omega,
                      show m0 / 2 = m1 by omega]
                  simp [hm0_odd, hxum]
                have hm1_8_s := q2 m1 8 (by omega) (by omega)
                have hwf_m1_9 := seq_wf (12 * m1 + 9)
                have h_pair : seq (12 * m1 + 9) = .two a8 b6 := by
                  have hpe0 : (seq (12 * m1 + 9)).e0 = a8 := by
                    rw [← he0_8, hseq_m0_9, Term.e0]
                  have hpe1 : (seq (12 * m1 + 9)).e1 = b6 := by
                    rw [← he1_6, hseq_m0_7, Term.e1]
                  cases h9 : seq (12 * m1 + 9) with
                  | zero => simp [h9, Term.isTwo, q0, hxum1] at hm1_8_s
                  | one _ => simp [h9, Term.isTwo, q0, hxum1] at hm1_8_s
                  | two u v =>
                    simp [h9, Term.e0] at hpe0
                    simp [h9, Term.e1] at hpe1
                    rw [hpe0, hpe1]
                have ha8_lt_b6 : a8 < b6 := by
                  simp [h_pair, Term.wf] at hwf_m1_9; exact hwf_m1_9
                refine ⟨12 * m1 + 9, by omega, ?_⟩
                rw [h_pair, min_eq_right (le_of_lt ha8_lt_b6), max_eq_left (le_of_lt ha8_lt_b6)]
          rcases hanc with ⟨idx, hidx_lt, hidx_eq⟩
          have h_2_lt : 2 ^ b6 < 2 ^ b8 := by
            apply Nat.pow_lt_pow_right (by omega)
            split_ifs at hb6_val <;> omega
          have h_2a_lt_b8 : 2 ^ a8 < 2 ^ b8 := by
            apply Nat.pow_lt_pow_right (by omega)
            rcases ha8_val with h11 | h15 <;> omega
          rcases sum_mem_three q1 with hm0' | hmg | hmh | hmi | hmgh | hmgi | hmhi | hmghi
          · exact hz hm0'
          · exact q4 b6 hgb hmg
          · exact q4 a8 hha hmh
          · exact q4 b8 hib hmi
          · exact q14 idx hidx_lt (by
              rw [hmgh, hidx_eq, Term.val]
              by_cases hle : b6 ≤ a8
              · rw [min_eq_left hle, max_eq_right hle]
              · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]; omega)
          · omega
          · exact q14 (12 * m0 + 9) (by omega) (by rw [hmhi, hs8, Term.val])
          · rw [hmghi] at q13; exact absurd q13 (Nat.not_lt_of_ge (Nat.add_le_add_right (Nat.le_add_right _ _) _))
        · rw [q3] at q1
          have ha := q7 _ (by rw [q3]; exact .head _)
          rcases sum_mem_one q1 with hm0' | hma
          · exact hz hm0'
          · exact q4 _ ha hma
        · rw [q3] at q1
          rw [q15, Term.val] at q13
          have ha := q7 _ (by rw [q3]; exact .head _)
          have hb := q7 (8 * m0 + 7) (by rw [q3]; simp)
          rcases sum_mem_two q1 with hm0' | hma | hmb | hmab
          · exact hz hm0'
          · exact q4 _ ha hma
          · exact q4 _ hb hmb
          · omega
        · rw [q3] at q1; exact hz (sum_mem_nil q1)
        · rw [q3] at q1
          have ha := q7 (8 * m0 + 8) (by rw [q3]; simp)
          rcases sum_mem_one q1 with hm0' | hma
          · exact hz hm0'
          · exact q4 _ ha hma
        · rw [q3] at q1
          have ha := q7 (8 * m0 + 8) (by rw [q3]; simp)
          rcases sum_mem_one q1 with hm0' | hma
          · exact hz hm0'
          · exact q4 _ ha hma
      · have hxuf : isXu q = false := Bool.eq_false_iff.mpr hxu
        have hxumf : isXu m0 = false := by
          rw [show q = 2 * m0 + 1 by omega, isXu_two_mul_add_one] at hxuf; exact hxuf
        have hm0_6 := q2 m0 6 hm4 (by omega)
        have hm0_10 := q2 m0 10 hm4 (by omega)
        have hwf6 := seq_wf (12 * m0 + 7)
        have hwf10 := seq_wf (12 * m0 + 11)
        have htwo6 : ∃ a6 b6, a6 < b6 ∧ seq (12 * m0 + 7) = .two a6 b6 ∧
            (seq (12 * m0 + 7)).e0 = a6 ∧ (seq (12 * m0 + 7)).e1 = b6 := by
          cases h : seq (12 * m0 + 7) with
          | zero => simp [h, Term.isTwo, q0] at hm0_6
          | one _ => simp [h, Term.isTwo, q0] at hm0_6
          | two a6 b6 => simp [h, Term.wf] at hwf6; exact ⟨a6, b6, hwf6, rfl, rfl, rfl⟩
        have htwo10 : ∃ a10 b10, a10 < b10 ∧ seq (12 * m0 + 11) = .two a10 b10 ∧
            (seq (12 * m0 + 11)).e0 = a10 ∧ (seq (12 * m0 + 11)).e1 = b10 := by
          cases h : seq (12 * m0 + 11) with
          | zero => simp [h, Term.isTwo, q0, hxumf] at hm0_10
          | one _ => simp [h, Term.isTwo, q0, hxumf] at hm0_10
          | two a10 b10 => simp [h, Term.wf] at hwf10; exact ⟨a10, b10, hwf10, rfl, rfl, rfl⟩
        rcases htwo6 with ⟨a6, b6, hab6, hs6, he0_6, he1_6⟩
        rcases htwo10 with ⟨a10, b10, hab10, hs10, he0_10, he1_10⟩
        have hb6_val : b6 = 4 * m0 + 3 := by rw [← he1_6, hm0_6.2.2.1]; simp [q8, q0, hxumf]
        have hb10_val : b10 = 4 * m0 + 4 := by rw [← he1_10, hm0_10.2.2.1]; simp [q8, q0, hxumf]
        simp only [freeListBranch, seqBranch, hq2, hxuf, Bool.not_false, ↓reduceIte] at q3 q15
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
            r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp at q3 q15
        · rw [q3] at q1; rw [q15, Term.val] at q13
          have ha := q7 _ (by rw [q3]; exact .head _)
          have hb := q7 (8 * m0 + 5) (by rw [q3]; simp)
          rcases sum_mem_two q1 with hm0' | hma | hmb | hmab
          · exact hz hm0'
          · exact q4 _ ha hma
          · exact q4 _ hb hmb
          · omega
        · rw [q3] at q1; exact hz (sum_mem_nil q1)
        · rw [q3, he0_6, he1_6] at q1
          have ha := q7 a6 (by rw [q3, he0_6]; simp)
          have hb := q7 b6 (by rw [q3, he1_6]; simp)
          rcases sum_mem_two q1 with hm0' | hma | hmb | hmab
          · exact hz hm0'
          · exact q4 a6 ha hma
          · exact q4 b6 hb hmb
          · exact q14 (12 * m0 + 7) (by omega) (by rw [hmab, hs6, Term.val])
        · rw [q3, he0_6, he1_6] at q1
          have ha := q7 a6 (by rw [q3, he0_6]; simp)
          have hb := q7 b6 (by rw [q3, he1_6]; simp)
          rcases sum_mem_two q1 with hm0' | hma | hmb | hmab
          · exact hz hm0'
          · exact q4 a6 ha hma
          · exact q4 b6 hb hmb
          · exact q14 (12 * m0 + 7) (by omega) (by rw [hmab, hs6, Term.val])
        · rw [q3, he0_6, he1_6] at q1
          rw [q15, he0_6, Term.val] at q13
          have ha := q7 a6 (by rw [q3, he0_6]; simp)
          have hb := q7 b6 (by rw [q3, he1_6]; simp)
          have hc := q7 (8 * m0 + 6) (by rw [q3]; simp)
          have h1 : 2 ^ b6 < 2 ^ (8 * m0 + 6) := Nat.pow_lt_pow_right (by omega) (by omega)
          have h2 : 2 ^ a6 < 2 ^ b6 := Nat.pow_lt_pow_right (by omega) hab6
          rcases sum_mem_three q1 with hm0' | hma | hmb | hmc | hmab | hmac | hmbc | hmabc
          · exact hz hm0'
          · exact q4 a6 ha hma
          · exact q4 b6 hb hmb
          · exact q4 (8 * m0 + 6) hc hmc
          · exact q14 (12 * m0 + 7) (by omega) (by rw [hmab, hs6, Term.val])
          · omega
          · omega
          · rw [hmabc] at q13; exact absurd q13 (Nat.not_lt_of_ge (Nat.add_le_add_right (Nat.le_add_right _ _) _))
        · rw [q3] at q1
          have hb := q7 _ (by rw [q3]; exact .head _)
          rcases sum_mem_one q1 with hm0' | hma
          · exact hz hm0'
          · exact q4 _ hb hma
        · rw [q3, he1_6] at q1
          rw [q15, he1_6, Term.val] at q13
          have hb := q7 b6 (by rw [q3, he1_6]; simp)
          have hc := q7 (8 * m0 + 7) (by rw [q3]; simp)
          rcases sum_mem_two q1 with hm0' | hmb | hmc | hmbc
          · exact hz hm0'
          · exact q4 b6 hb hmb
          · exact q4 (8 * m0 + 7) hc hmc
          · omega
        · rw [q3] at q1; exact hz (sum_mem_nil q1)
        · rw [q3] at q1
          have ha := q7 (8 * m0 + 8) (by rw [q3]; simp)
          rcases sum_mem_one q1 with hm0' | hma
          · exact hz hm0'
          · exact q4 _ ha hma
        · rw [q3] at q1
          have ha := q7 (8 * m0 + 8) (by rw [q3]; simp)
          rcases sum_mem_one q1 with hm0' | hma
          · exact hz hm0'
          · exact q4 _ ha hma
        · rw [q3, he0_10, he1_10] at q1
          rw [q15, he0_10, Term.val] at q13
          have ha := q7 a10 (by rw [q3, he0_10]; simp)
          have hb := q7 b10 (by rw [q3, he1_10]; simp)
          have hc := q7 (8 * m0 + 8) (by rw [q3]; simp)
          have h1 : 2 ^ b10 < 2 ^ (8 * m0 + 8) := Nat.pow_lt_pow_right (by omega) (by omega)
          have h2 : 2 ^ a10 < 2 ^ b10 := Nat.pow_lt_pow_right (by omega) hab10
          rcases sum_mem_three q1 with hm0' | hma | hmb | hmc | hmab | hmac | hmbc | hmabc
          · exact hz hm0'
          · exact q4 a10 ha hma
          · exact q4 b10 hb hmb
          · exact q4 (8 * m0 + 8) hc hmc
          · exact q14 (12 * m0 + 11) (by omega) (by rw [hmab, hs10, Term.val])
          · omega
          · omega
          · rw [hmabc] at q13; exact absurd q13 (Nat.not_lt_of_ge (Nat.add_le_add_right (Nat.le_add_right _ _) _))
        · rw [q3] at q1
          have hb := q7 _ (by rw [q3]; exact .head _)
          rcases sum_mem_one q1 with hm0' | hma
          · exact hz hm0'
          · exact q4 _ hb hma

theorem a354169_eq_seq : ∀ n : ℕ, OMA.S_oeis_a354774.a354169 n = (seq n).val := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [OMA.S_oeis_a354774.a354169]
    have hset :
        {m : ℕ | (∀ i < n, m ≠ OMA.S_oeis_a354774.a354169 i) ∧
            ∀ i < n, (n + 1) / 2 ≤ i → m &&& OMA.S_oeis_a354774.a354169 i = 0} =
        {m : ℕ | (∀ i < n, m ≠ (seq i).val) ∧
            ∀ i < n, (n + 1) / 2 ≤ i → m &&& (seq i).val = 0} := by
      ext m
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i hi => ?_, fun i hi1 hi2 => ?_⟩
      · rw [← ih i hi]; exact h1 i hi
      · rw [← ih i hi1]; exact h2 i hi1 hi2
      · rw [ih i hi]; exact h1 i hi
      · rw [ih i hi1]; exact h2 i hi1 hi2
    rw [hset]
    have hmem : (seq n).val ∈ {m : ℕ | (∀ i < n, m ≠ (seq i).val) ∧
        ∀ i < n, (n + 1) / 2 ≤ i → m &&& (seq i).val = 0} := by
      refine ⟨fun i hi heq => seq_fresh n i hi (val_inj (seq_wf n) (seq_wf i) heq), ?_⟩
      intro i hi1 hi2
      exact seq_disjoint n i hi2 hi1
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · apply le_csInf ⟨(seq n).val, hmem⟩
      intro m ⟨hm1, hm2⟩
      by_contra q13
      have hm_lt' : m < (seq n).val := by omega
      cases n with
      | zero =>
        have hz : seq 0 = .zero := by rw [q5 (by omega)]; rfl
        rw [hz, Term.val] at hm_lt'
        omega
      | succ k =>
        exact seq_least (k + 1) m (by omega) hm_lt' hm1 (fun j hj1 hj2 => hm2 j hj2 hj1)

def tau (m : ℕ) : ℕ :=
  if m = 0 then 5
  else if m = 1 then 9
  else if m = 2 then 13
  else if m = 3 then 15
  else if m = 4 then 19
  else if m = 5 then 21
  else
    let q := (m + 2) / 4
    let s := (m + 2) % 4
    12 * q + 1 +
      (if s = 0 then 0 else if s = 1 then 4 else if s = 2 then 6 else if isXu q then 8 else 10)

lemma tau_strictMono : StrictMono tau := by
  apply strictMono_nat_of_lt_succ
  intro m
  by_cases hm6 : m < 6
  · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · set q := (m + 2) / 4
    set s := (m + 2) % 4
    have h_q_eq : q = (m + 2) / 4 := rfl
    have h_s_eq : s = (m + 2) % 4 := rfl
    clear_value q s
    have hq2 : 2 ≤ q := by omega
    have hs4 : s < 4 := by omega
    simp only [tau, show ¬ (m = 0) by omega, show ¬ (m = 1) by omega, show ¬ (m = 2) by omega,
      show ¬ (m = 3) by omega, show ¬ (m = 4) by omega, show ¬ (m = 5) by omega,
      show ¬ (m + 1 = 0) by omega, show ¬ (m + 1 = 1) by omega, show ¬ (m + 1 = 2) by omega,
      show ¬ (m + 1 = 3) by omega, show ¬ (m + 1 = 4) by omega, show ¬ (m + 1 = 5) by omega,
      ↓reduceIte]
    rw [show (m + 2) / 4 = q by omega, show (m + 2) % 4 = s by omega]
    by_cases hs3 : s = 3
    · rw [show (m + 1 + 2) / 4 = q + 1 by omega, show (m + 1 + 2) % 4 = 0 by omega, hs3]
      simp; split_ifs <;> omega
    · rw [show (m + 1 + 2) / 4 = q by omega, show (m + 1 + 2) % 4 = s + 1 by omega]
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
      · simp
      · simp
      · simp; split_ifs <;> omega

lemma seq_tau_isTwo : ∀ m : ℕ, (seq (tau m)).isTwo = true := by
  intro m
  by_cases hm30 : m < 30
  · have hcheck : ((List.range 30).all (fun m => (q11 (tau m)).isTwo)) = true := by decide
    have hm := List.all_eq_true.mp hcheck m (by rw [List.mem_range]; exact hm30)
    have htau_lt : tau m < 97 := by
      have h96 : ((List.range 30).all (fun m => decide (tau m < 97))) = true := by decide
      simpa [decide_eq_true_eq] using List.all_eq_true.mp h96 m (by rw [List.mem_range]; exact hm30)
    rw [q5 htau_lt]
    exact hm
  · set q := (m + 2) / 4
    set s := (m + 2) % 4
    have h_q_eq : q = (m + 2) / 4 := rfl
    have h_s_eq : s = (m + 2) % 4 := rfl
    clear_value q s
    have hq8 : 8 ≤ q := by omega
    have htau_def : tau m = 12 * q + (if s = 0 then 0 else if s = 1 then 4 else if s = 2 then 6 else if isXu q then 8 else 10) + 1 := by
      simp only [tau, show ¬ (m = 0) by omega, show ¬ (m = 1) by omega, show ¬ (m = 2) by omega,
        show ¬ (m = 3) by omega, show ¬ (m = 4) by omega, show ¬ (m = 5) by omega, ↓reduceIte,
        ← h_q_eq, ← h_s_eq]
      omega
    rw [htau_def]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
    · have hs := (q2 q 0 (by omega) (by omega)).1; simp [q0] at hs; exact hs
    · have hs := (q2 q 4 (by omega) (by omega)).1; simp [q0] at hs; exact hs
    · have hs := (q2 q 6 (by omega) (by omega)).1; simp [q0] at hs; exact hs
    · by_cases hxu : isXu q = true
      · simp [hxu]
        have hs := (q2 q 8 (by omega) (by omega)).1
        simp [q0, hxu] at hs; exact hs
      · have hxuf : isXu q = false := Bool.eq_false_iff.mpr hxu
        simp [hxuf]
        have hs := (q2 q 10 (by omega) (by omega)).1
        simp [q0, hxuf] at hs; exact hs

lemma seq_isTwo_mem_range_tau : ∀ k : ℕ, (seq k).isTwo = true → ∃ m : ℕ, tau m = k := by
  intro k hk
  by_cases hk97 : k < 97
  · have hcheck : ((List.range 97).all (fun k =>
        !(q11 k).isTwo || (List.range 30).any (fun m => decide (tau m = k)))) = true := by
      decide
    have hmem : k ∈ List.range 97 := by rw [List.mem_range]; exact hk97
    have hc := List.all_eq_true.mp hcheck k hmem
    rw [q5 hk97] at hk
    simp [hk] at hc
    rcases hc with ⟨m, _, hm⟩
    exact ⟨m, hm⟩
  · set q := (k - 1) / 12
    set r := (k - 1) % 12
    have h_q_eq : q = (k - 1) / 12 := rfl
    have h_r_eq : r = (k - 1) % 12 := rfl
    clear_value q r
    have hq8 : 8 ≤ q := by omega
    have hk_eq : k = 12 * q + r + 1 := by omega
    have hs := (q2 q r (by omega) (by omega)).1
    rw [← hk_eq, hk] at hs
    have hr_cases : r = 0 ∨ r = 4 ∨ r = 6 ∨ r = (if isXu q then 8 else 10) := by
      simp [q0] at hs
      rcases hs with ((rfl | rfl) | rfl) | rfl <;> tauto
    rcases hr_cases with rfl | rfl | rfl | hr810
    · refine ⟨4 * q - 2, ?_⟩
      simp [tau, show 4 * q - 2 ≠ 0 by omega, show 4 * q - 2 ≠ 1 by omega,
        show 4 * q - 2 ≠ 2 by omega, show 4 * q - 2 ≠ 3 by omega,
        show 4 * q - 2 ≠ 4 by omega, show 4 * q - 2 ≠ 5 by omega]
      rw [show (4 * q - 2 + 2) / 4 = q by omega, show (4 * q - 2 + 2) % 4 = 0 by omega]
      simp; omega
    · refine ⟨4 * q - 1, ?_⟩
      simp [tau, show 4 * q - 1 ≠ 0 by omega, show 4 * q - 1 ≠ 1 by omega,
        show 4 * q - 1 ≠ 2 by omega, show 4 * q - 1 ≠ 3 by omega,
        show 4 * q - 1 ≠ 4 by omega, show 4 * q - 1 ≠ 5 by omega]
      rw [show (4 * q - 1 + 2) / 4 = q by omega, show (4 * q - 1 + 2) % 4 = 1 by omega]
      simp; omega
    · refine ⟨4 * q, ?_⟩
      simp only [tau, show 4 * q ≠ 0 by omega, show 4 * q ≠ 1 by omega,
        show 4 * q ≠ 2 by omega, show 4 * q ≠ 3 by omega,
        show 4 * q ≠ 4 by omega, show 4 * q ≠ 5 by omega, ↓reduceIte]
      rw [show (4 * q + 2) / 4 = q by omega, show (4 * q + 2) % 4 = 2 by omega]
      simp; omega
    · refine ⟨4 * q + 1, ?_⟩
      simp only [tau, show 4 * q + 1 ≠ 0 by omega, show 4 * q + 1 ≠ 1 by omega,
        show 4 * q + 1 ≠ 2 by omega, show 4 * q + 1 ≠ 3 by omega,
        show 4 * q + 1 ≠ 4 by omega, show 4 * q + 1 ≠ 5 by omega, ↓reduceIte]
      rw [show (4 * q + 1 + 2) / 4 = q by omega, show (4 * q + 1 + 2) % 4 = 3 by omega]
      rw [hk_eq, hr810]; simp; omega

lemma nth_eq_of_strictMono {p : ℕ → Prop} {f : ℕ → ℕ}
    (hf : StrictMono f) (hp : ∀ m, p (f m)) (hsurj : ∀ k, p k → ∃ m, f m = k) :
    ∀ m : ℕ, Nat.nth p m = f m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [Nat.nth_eq_sInf]
    have hmem : f m ∈ {x | p x ∧ ∀ k < m, Nat.nth p k < x} := by
      refine ⟨hp m, fun k hk => ?_⟩
      rw [ih k hk]
      exact hf hk
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · apply le_csInf ⟨f m, hmem⟩
      intro x ⟨hpx, hlt⟩
      obtain ⟨j, rfl⟩ := hsurj x hpx
      cases m with
      | zero => exact hf.monotone (Nat.zero_le j)
      | succ m' =>
        have hlt' := hlt m' (Nat.lt_succ_self m')
        rw [ih m' (Nat.lt_succ_self m')] at hlt'
        have hm_lt_j : m' < j := hf.lt_iff_lt.mp hlt'
        exact hf.monotone hm_lt_j

def sloaneFast (n : ℕ) : ℕ :=
  if n = 3 ∨ n = 9 then 4
  else if n = 21 then 5
  else if n = 5 ∨ n = 13 then 6
  else if n = 29 then 7
  else if 4 ≤ n + 3 ∧ q9 (n + 3) then (n + 1) / 2
  else if 4 ≤ n + 2 ∧ q9 (n + 2) then n + 1
  else n + 2

lemma pow2or3Pow2_ge4_iff (x : ℕ) :
    (4 ≤ x ∧ q9 x = true) ↔
    (∃ k : ℕ, 2 ≤ k ∧ x = 3 * 2 ^ (k - 1)) ∨ (∃ k : ℕ, 1 ≤ k ∧ x = 2 ^ (k + 1)) := by
  rw [isPow2or3Pow2_iff]
  constructor
  · rintro ⟨hx4, ⟨a, ha⟩ | ⟨a, ha⟩⟩
    · have ha2 : 2 ≤ a := by
        by_contra hlt
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp at ha <;> omega
      exact Or.inr ⟨a - 1, by omega, by rw [show a - 1 + 1 = a by omega]; exact ha⟩
    · have ha1 : 1 ≤ a := by
        by_contra hlt
        have : a = 0 := by omega
        subst this; simp at ha; omega
      exact Or.inl ⟨a + 1, by omega, by simpa using ha⟩
  · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
    · have h2 : 2 ≤ 2 ^ (k - 1) := by
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ k - 1 by omega)
        simpa using this
      exact ⟨by omega, Or.inr ⟨k - 1, hx⟩⟩
    · have h4 : 4 ≤ 2 ^ (k + 1) := by
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ k + 1 by omega)
        simpa using this
      exact ⟨by omega, Or.inl ⟨k + 1, hx⟩⟩

lemma sloaneFormula_eq_sloaneFast (n : ℕ) :
    OMA.S_oeis_a354774.sloaneFormula n = sloaneFast n := by
  have hc1 :
      ((∃ k : ℕ, 2 ≤ k ∧ n = 3 * 2 ^ (k - 1) - 3) ∨
       (∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ (k + 1) - 3)) ↔
      (4 ≤ n + 3 ∧ q9 (n + 3) = true) := by
    rw [pow2or3Pow2_ge4_iff]
    constructor
    · rintro (⟨k, hk, hn⟩ | ⟨k, hk, hn⟩)
      · have h2 : 2 ≤ 2 ^ (k - 1) := by
          simpa using Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ k - 1 by omega)
        exact Or.inl ⟨k, hk, by omega⟩
      · have h4 : 4 ≤ 2 ^ (k + 1) := by
          simpa using Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ k + 1 by omega)
        exact Or.inr ⟨k, hk, by omega⟩
    · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
      · exact Or.inl ⟨k, hk, by omega⟩
      · exact Or.inr ⟨k, hk, by omega⟩
  have hc2 :
      ((∃ k : ℕ, 2 ≤ k ∧ n = 3 * 2 ^ (k - 1) - 2) ∨
       (∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ (k + 1) - 2)) ↔
      (4 ≤ n + 2 ∧ q9 (n + 2) = true) := by
    rw [pow2or3Pow2_ge4_iff]
    constructor
    · rintro (⟨k, hk, hn⟩ | ⟨k, hk, hn⟩)
      · have h2 : 2 ≤ 2 ^ (k - 1) := by
          simpa using Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ k - 1 by omega)
        exact Or.inl ⟨k, hk, by omega⟩
      · have h4 : 4 ≤ 2 ^ (k + 1) := by
          simpa using Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ k + 1 by omega)
        exact Or.inr ⟨k, hk, by omega⟩
    · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
      · exact Or.inl ⟨k, hk, by omega⟩
      · exact Or.inr ⟨k, hk, by omega⟩
  classical
  simp only [OMA.S_oeis_a354774.sloaneFormula, sloaneFast, hc1, hc2]

lemma not_pow2or3Pow2_mod_four_eq_two {x : ℕ} (hx10 : 10 ≤ x) (hx4 : x % 4 = 2) :
    q9 x = false := by
  by_contra h
  rw [Bool.not_eq_false, isPow2or3Pow2_iff] at h
  rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
  · rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | ha3
    · simp at ha; omega
    · simp at ha; omega
    · simp at ha; omega
    · rw [show a = (a - 2) + 2 by omega, pow_add] at ha; norm_num at ha; omega
  · rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | ha2
    · simp at ha; omega
    · simp at ha; omega
    · rw [show a = (a - 2) + 2 by omega, pow_add] at ha; norm_num at ha; omega

lemma not_pow2or3Pow2_odd_ge_five {x : ℕ} (hx5 : 5 ≤ x) (hx2 : x % 2 = 1) :
    q9 x = false := by
  by_contra h
  rw [Bool.not_eq_false, isPow2or3Pow2_iff] at h
  rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
  · cases a with
    | zero => simp at ha; omega
    | succ a' =>
      have hp := Nat.pow_pos (a := 2) (n := a') (by omega)
      have hm : 2 ^ (a' + 1) = 2 * 2 ^ a' := by ring
      rw [hm] at ha; omega
  · cases a with
    | zero => simp at ha; omega
    | succ a' =>
      have hp := Nat.pow_pos (a := 2) (n := a') (by omega)
      have hm : 2 ^ (a' + 1) = 2 * 2 ^ a' := by ring
      rw [hm] at ha; omega

lemma seq_tau_e1_eq_sloaneFast : ∀ n : ℕ, 1 ≤ n → (seq (tau (n - 1))).e1 = sloaneFast n := by
  intro n hn1
  by_cases hn31 : n < 31
  · have hcheck : ((List.range 30).all (fun m =>
        decide ((q11 (tau m)).e1 = sloaneFast (m + 1)))) = true := by decide
    have h97 : ((List.range 30).all (fun m => decide (tau m < 97))) = true := by decide
    have hm := List.all_eq_true.mp hcheck (n - 1) (by rw [List.mem_range]; omega)
    have ht := List.all_eq_true.mp h97 (n - 1) (by rw [List.mem_range]; omega)
    simp only [decide_eq_true_eq] at hm ht
    rw [q5 ht, hm, show n - 1 + 1 = n by omega]
  · set q := (n + 1) / 4
    set s := (n + 1) % 4
    have h_q_eq : q = (n + 1) / 4 := rfl
    have h_s_eq : s = (n + 1) % 4 := rfl
    clear_value q s
    have hq8 : 8 ≤ q := by omega
    have htau_def : tau (n - 1) = 12 * q + (if s = 0 then 0 else if s = 1 then 4 else if s = 2 then 6 else if isXu q then 8 else 10) + 1 := by
      simp only [tau, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, show n - 1 ≠ 2 by omega,
        show n - 1 ≠ 3 by omega, show n - 1 ≠ 4 by omega, show n - 1 ≠ 5 by omega, ↓reduceIte,
        show n - 1 + 2 = n + 1 by omega, ← h_q_eq, ← h_s_eq]
      omega
    rw [htau_def]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
    · have hs := (q2 q 0 (by omega) (by omega)).2.2.1
      simp [q8, q0] at hs
      have h1 : q9 (n + 3) = false := not_pow2or3Pow2_mod_four_eq_two (by omega) (by omega)
      have h2 : q9 (n + 2) = false := not_pow2or3Pow2_odd_ge_five (by omega) (by omega)
      simp [sloaneFast, show n ≠ 3 by omega, show n ≠ 9 by omega, show n ≠ 21 by omega,
        show n ≠ 5 by omega, show n ≠ 13 by omega, show n ≠ 29 by omega, h1, h2]
      omega
    · have hs := (q2 q 4 (by omega) (by omega)).2.2.1
      simp [q8, q0] at hs
      have h1 : q9 (n + 3) = false := not_pow2or3Pow2_odd_ge_five (by omega) (by omega)
      have h2 : q9 (n + 2) = false := not_pow2or3Pow2_mod_four_eq_two (by omega) (by omega)
      simp [sloaneFast, show n ≠ 3 by omega, show n ≠ 9 by omega, show n ≠ 21 by omega,
        show n ≠ 5 by omega, show n ≠ 13 by omega, show n ≠ 29 by omega, h1, h2]
      omega
    · have hs := (q2 q 6 (by omega) (by omega)).2.2.1
      have h1 : q9 (n + 3) = isXu q := by
        rw [show n + 3 = 4 * (q + 1) by omega, isPow2or3Pow2_four_mul]; rfl
      have h2 : q9 (n + 2) = false := not_pow2or3Pow2_odd_ge_five (by omega) (by omega)
      have hq5 : q ≠ 5 := by omega
      have hq7 : q ≠ 7 := by omega
      simp [sloaneFast, show n ≠ 3 by omega, show n ≠ 9 by omega, show n ≠ 21 by omega,
        show n ≠ 5 by omega, show n ≠ 13 by omega, show n ≠ 29 by omega,
        show 4 ≤ n + 3 by omega, h1, h2]
      rw [hs]
      cases hxu : isXu q <;> simp [q8, q0, hxu, hq5, hq7] <;> omega
    · have h2 : q9 (n + 2) = isXu q := by
        rw [show n + 2 = 4 * (q + 1) by omega, isPow2or3Pow2_four_mul]; rfl
      have h1 : q9 (n + 3) = false := not_pow2or3Pow2_odd_ge_five (by omega) (by omega)
      simp [sloaneFast, show n ≠ 3 by omega, show n ≠ 9 by omega, show n ≠ 21 by omega,
        show n ≠ 5 by omega, show n ≠ 13 by omega, show n ≠ 29 by omega,
        show 4 ≤ n + 2 by omega, h1, h2]
      by_cases hxu : isXu q = true
      · simp [hxu]
        have hs := (q2 q 8 (by omega) (by omega)).2.2.1
        rw [hs]; simp [q8, q0, hxu]; omega
      · have hxuf : isXu q = false := Bool.eq_false_iff.mpr hxu
        simp [hxuf]
        have hs := (q2 q 10 (by omega) (by omega)).2.2.1
        rw [hs]; simp [q8, q0, hxuf]; omega

end A354774Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a354774.main := by
  intro n hn1
  rw [OMA.S_oeis_a354774.a, A354774Proof.sloaneFormula_eq_sloaneFast]
  have hp : (fun k => OMA.S_oeis_a354774.isSumTwoPow2 (OMA.S_oeis_a354774.a354169 k)) =
      (fun k => (A354774Proof.seq k).isTwo = true) := by
    ext k
    rw [A354774Proof.a354169_eq_seq k,
        A354774Proof.isSumTwoPow2_iff_isTwo _ (A354774Proof.seq_wf k)]
  rw [hp]
  rw [A354774Proof.nth_eq_of_strictMono A354774Proof.tau_strictMono
      A354774Proof.seq_tau_isTwo A354774Proof.seq_isTwo_mem_range_tau (n - 1)]
  rw [A354774Proof.a354169_eq_seq]
  have htwo := A354774Proof.seq_tau_isTwo (n - 1)
  have hne0 : A354774Proof.seq (A354774Proof.tau (n - 1)) ≠ .zero := by
    intro h; simp [h, A354774Proof.Term.isTwo] at htwo
  rw [A354774Proof.log2_val_eq_e1 _ (A354774Proof.seq_wf _) hne0]
  exact A354774Proof.seq_tau_e1_eq_sloaneFast n hn1
