import OMAStatements.S_oeis_a373853

-- Problem: A373853: Row sums of A373557. Conjecture: a(n) = A373346(n) + A007895(n).
-- Statement: statements/oeis-a373853.lean (declaration OMA.S_oeis_a373853.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver). AI-assisted (Claude).
--
-- Idea. Row n of A373557 is row n of A373345 shifted up by one, so the claim is that the n-th
-- Schreier set (in increasing order of its binary code, A371176) has as many elements as the
-- Zeckendorf representation of n has terms. Writing the Zeckendorf representation of n with
-- Fibonacci indices i_1 > i_2 > ... > i_r, the code of the n-th Schreier set is
--   g(n) = 2^(i_1 - 2) + 2 * (2^(i_2 - 2) + 2 * (...)),
-- which is the recurrence a(n) = 2^(A072649(n) - 1) + 2*a(A066628(n)) recorded (without proof) in
-- the formula section of A371176. We prove that g is strictly increasing and that its values at
-- n >= 1 are exactly the Schreier codes, so g(n) = A371176(n); the number of ones of g(n) is r.
-- The count of Schreier sets with a given maximum by Fibonacci numbers goes back to Schreier sets
-- folklore (A. Bird's blog post linked from the entry; H. V. Chu, J. Integer Seq. 22 (2019),
-- Article 19.6.5); the order bridge to Nat.nth is done here directly.

namespace OMA.P373853
open OMA.S_oeis_a373853

/-- Binary weight. -/
def ds (k : ℕ) : ℕ := (Nat.digits 2 k).sum

lemma ds_zero : ds 0 = 0 := by simp [ds]

lemma ds_step (k : ℕ) : ds k = k % 2 + ds (k / 2) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp [ds]
  · unfold ds; rw [Nat.digits_def' (by norm_num) h]; simp

lemma ds_two_mul (k : ℕ) : ds (2 * k) = ds k := by
  have h := ds_step (2 * k)
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  rw [h1, h2] at h; omega

lemma ds_pos : ∀ k : ℕ, 0 < k → 0 < ds k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h := ds_step k
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have := ih (k / 2) (by omega) (by omega)
      omega
    · omega

lemma ds_two_pow_add : ∀ m r : ℕ, r < 2 ^ m → ds (2 ^ m + r) = 1 + ds r := by
  intro m
  induction m with
  | zero =>
    intro r hr
    have : r = 0 := by simpa using hr
    subst this
    simp [ds]
  | succ m ih =>
    intro r hr
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have e1 := ds_step (2 ^ (m + 1) + r)
    have e2 := ds_step r
    have e3 := ih (r / 2) (by omega)
    have h1 : (2 ^ (m + 1) + r) % 2 = r % 2 := by omega
    have h2 : (2 ^ (m + 1) + r) / 2 = 2 ^ m + r / 2 := by omega
    rw [h1, h2] at e1
    omega

/-- The code attached to a list of Fibonacci indices. -/
def h : List ℕ → ℕ
  | [] => 0
  | i :: l => 2 ^ (i - 2) + 2 * h l

/-- The code of the `n`-th Schreier set, through the Zeckendorf representation of `n`. -/
def g (n : ℕ) : ℕ := h (Nat.zeckendorf n)

lemma g_zero : g 0 = 0 := by simp [g, h]

lemma g_pos {n : ℕ} (hn : 0 < n) :
    g n = 2 ^ (Nat.greatestFib n - 2) + 2 * g (n - Nat.fib (Nat.greatestFib n)) := by
  unfold g
  rw [Nat.zeckendorf_of_pos hn]
  rfl

lemma two_le_greatestFib {n : ℕ} (hn : 0 < n) : 2 ≤ Nat.greatestFib n := by
  rw [Nat.le_greatestFib, Nat.fib_two]
  exact hn

lemma key : ∀ n : ℕ, 0 < n →
    2 ^ (Nat.greatestFib n - 2) ≤ g n ∧ g n < 2 ^ (Nat.greatestFib n - 1) ∧
    ds (g n) = (Nat.zeckendorf n).length ∧ 2 ^ (ds (g n) - 1) ∣ g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hu := two_le_greatestFib hn
    have hg := g_pos hn
    have hz := Nat.zeckendorf_of_pos hn
    have hfle := Nat.fib_greatestFib_le n
    have hfpos : 0 < Nat.fib (Nat.greatestFib n) := Nat.fib_pos.mpr (by omega)
    have hle := Nat.greatestFib_sub_fib_greatestFib_le_greatestFib (Nat.pos_iff_ne_zero.mp hn)
    generalize Nat.greatestFib n = u at *
    have e1 : u - 1 = (u - 2) + 1 := by omega
    have p1 : 2 ^ (u - 1) = 2 * 2 ^ (u - 2) := by rw [e1, pow_succ]; ring
    have pp : 0 < 2 ^ (u - 2) := by positivity
    rcases Nat.eq_zero_or_pos (n - Nat.fib u) with h0 | hpos
    · rw [h0, g_zero] at hg
      rw [h0] at hz
      have hd : ds (g n) = 1 := by
        rw [hg]
        have := ds_two_pow_add (u - 2) 0 pp
        rw [ds_zero] at this
        simpa using this
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hd, hz]; simp
      · rw [hd]; simp
    · obtain ⟨a1, a2, a3, a4⟩ := ih (n - Nat.fib u) (by omega) hpos
      have hu' := two_le_greatestFib hpos
      generalize Nat.greatestFib (n - Nat.fib u) = u' at *
      generalize g (n - Nat.fib u) = x at *
      have e2 : u - 2 = (u - 3) + 1 := by omega
      have p2 : 2 ^ (u - 2) = 2 * 2 ^ (u - 3) := by rw [e2, pow_succ]; ring
      have p3 : 2 ^ (u' - 1) ≤ 2 ^ (u - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have pp' : 0 < 2 ^ (u' - 2) := by positivity
      have hxpos : 0 < x := by omega
      have hx2 : 2 * x < 2 ^ (u - 2) := by omega
      have hd : ds (g n) = 1 + ds x := by
        rw [hg, ds_two_pow_add (u - 2) (2 * x) hx2, ds_two_mul]
      have hsp := ds_pos x hxpos
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hd, hz, a3]; simp; omega
      · rw [hd, hg]
        have hs : ds x ≤ u - 3 := by
          by_contra hc
          have h1 : 2 ^ (u - 3) ≤ 2 ^ (ds x - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ (ds x - 1) ≤ x := Nat.le_of_dvd hxpos a4
          omega
        have e3 : 1 + ds x - 1 = (ds x - 1) + 1 := by omega
        have d1 : 2 ^ (1 + ds x - 1) ∣ 2 * x := by
          rw [e3, pow_succ, mul_comm]
          exact Nat.mul_dvd_mul_left 2 a4
        have d2 : 2 ^ (1 + ds x - 1) ∣ 2 ^ (u - 2) := pow_dvd_pow 2 (by omega)
        exact dvd_add d2 d1

lemma g_lt : ∀ n2 n1 : ℕ, n1 < n2 → g n1 < g n2 := by
  intro n2
  induction n2 using Nat.strong_induction_on with
  | _ n2 ih =>
    intro n1 hlt
    have hn2 : 0 < n2 := by omega
    obtain ⟨b1, b2, -, -⟩ := key n2 hn2
    have hu2 := two_le_greatestFib hn2
    have pp : 0 < 2 ^ (Nat.greatestFib n2 - 2) := by positivity
    rcases Nat.eq_zero_or_pos n1 with h0 | hn1
    · rw [h0, g_zero]; omega
    · obtain ⟨c1, c2, -, -⟩ := key n1 hn1
      have hu1 := two_le_greatestFib hn1
      have hmono : Nat.greatestFib n1 ≤ Nat.greatestFib n2 := Nat.greatestFib_mono hlt.le
      rcases Nat.lt_or_eq_of_le hmono with hl | he
      · have : 2 ^ (Nat.greatestFib n1 - 1) ≤ 2 ^ (Nat.greatestFib n2 - 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have g1 := g_pos hn1
        have g2 := g_pos hn2
        have f1 := Nat.fib_greatestFib_le n1
        have hfpos : 0 < Nat.fib (Nat.greatestFib n2) := Nat.fib_pos.mpr (by omega)
        rw [he] at g1 f1
        have := ih (n2 - Nat.fib (Nat.greatestFib n2)) (by omega)
          (n1 - Nat.fib (Nat.greatestFib n2)) (by omega)
        omega

lemma surj : ∀ k : ℕ, 0 < k → 2 ^ (ds k - 1) ∣ k → ∃ n : ℕ, 0 < n ∧ g n = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hdvd
    have hlo := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hk)
    have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    generalize Nat.log 2 k = m at *
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, hp] at hhi
    obtain ⟨r, rfl⟩ : ∃ r, k = 2 ^ m + r := ⟨k - 2 ^ m, by omega⟩
    have hr : r < 2 ^ m := by omega
    have hgf : Nat.greatestFib (Nat.fib (m + 2)) = m + 2 := Nat.greatestFib_fib (by omega)
    have hfpos : 0 < Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
    rcases Nat.eq_zero_or_pos r with h0 | hrpos
    · subst h0
      refine ⟨Nat.fib (m + 2), hfpos, ?_⟩
      rw [g_pos hfpos, hgf]
      simp [g_zero]
    · have hm : m ≠ 0 := by
        intro h0; subst h0; simp at hr; omega
      have hd := ds_two_pow_add m r hr
      have hsp := ds_pos r hrpos
      rw [hd] at hdvd
      have e0 : 1 + ds r - 1 = ds r := by omega
      rw [e0] at hdvd
      have hsm : ds r ≤ m := by
        by_contra hc
        have h1 : 2 ^ m ∣ 2 ^ ds r := pow_dvd_pow 2 (by omega)
        have h2 : 2 ^ m ∣ r := (Nat.dvd_add_right (dvd_refl _)).mp (h1.trans hdvd)
        have h3 := Nat.le_of_dvd hrpos h2
        omega
      have d1 : 2 ^ ds r ∣ r := (Nat.dvd_add_right (pow_dvd_pow 2 hsm)).mp hdvd
      have d2 : 2 ∣ r := (dvd_pow_self 2 (by omega : ds r ≠ 0)).trans d1
      obtain ⟨q, rfl⟩ := d2
      have hq : 0 < q := by omega
      have hdq : ds (2 * q) = ds q := ds_two_mul q
      rw [hdq] at d1 hsp hsm
      have e1 : ds q = (ds q - 1) + 1 := by omega
      have d3 : 2 ^ (ds q - 1) ∣ q := by
        rw [e1, pow_succ, mul_comm] at d1
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) d1
      obtain ⟨n', hn', hgn'⟩ := ih q (by omega) hq d3
      obtain ⟨c1, -, -, -⟩ := key n' hn'
      have hu' := two_le_greatestFib hn'
      have hlt' := Nat.lt_fib_greatestFib_add_one n'
      rw [hgn'] at c1
      have em : m = (m - 1) + 1 := by omega
      have pm : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [em, pow_succ]
        ring
      have hum : Nat.greatestFib n' ≤ m := by
        by_contra hc
        have : 2 ^ (m - 1) ≤ 2 ^ (Nat.greatestFib n' - 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hfm : Nat.fib (Nat.greatestFib n' + 1) ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
      have hf3 : Nat.fib (m + 1 + 2) = Nat.fib (m + 1) + Nat.fib (m + 1 + 1) := Nat.fib_add_two
      have hgn : Nat.greatestFib (Nat.fib (m + 2) + n') = m + 2 := by
        have l1 : m + 2 ≤ Nat.greatestFib (Nat.fib (m + 2) + n') :=
          Nat.le_greatestFib.mpr (by omega)
        have l2 : Nat.greatestFib (Nat.fib (m + 2) + n') < m + 3 :=
          Nat.greatestFib_lt.mpr (by
            have : m + 3 = m + 1 + 2 := by omega
            rw [this, hf3]
            have : m + 1 + 1 = m + 2 := by omega
            rw [this]
            omega)
        omega
      refine ⟨Nat.fib (m + 2) + n', by omega, ?_⟩
      rw [g_pos (by omega), hgn, Nat.add_sub_cancel_left, hgn']
      simp

/-- The predicate defining A371176. -/
def P (k : ℕ) : Prop := 0 < k ∧ (Nat.digits 2 k).sum ≤ padicValNat 2 k + 1

lemma P_iff (k : ℕ) : P k ↔ 0 < k ∧ 2 ^ (ds k - 1) ∣ k := by
  unfold P
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [padicValNat_dvd_iff_le (Nat.pos_iff_ne_zero.mp h1)]
    unfold ds
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [padicValNat_dvd_iff_le (Nat.pos_iff_ne_zero.mp h1)] at h2
    unfold ds at h2
    omega

lemma nth_eq (j : ℕ) : Nat.nth P j = g (j + 1) := by
  have hmono : StrictMono (fun j : ℕ => g (j + 1)) :=
    strictMono_nat_of_lt_succ (fun j => g_lt (j + 1 + 1) (j + 1) (by omega))
  have hrange : Set.range (fun j : ℕ => g (j + 1)) = Set.ofPred P := by
    ext k
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨c1, -, -, c4⟩ := key (j + 1) (by omega)
      have pp : 0 < 2 ^ (Nat.greatestFib (j + 1) - 2) := by positivity
      exact (P_iff _).mpr ⟨by omega, c4⟩
    · intro hk
      obtain ⟨h1, h2⟩ := (P_iff k).mp hk
      obtain ⟨n, hn, hgn⟩ := surj k h1 h2
      exact ⟨n - 1, by rw [← hgn]; congr 1; omega⟩
  have hinf : (Set.ofPred P).Infinite := by
    rw [← hrange]
    exact Set.infinite_range_of_injective hmono.injective
  have hr2 : Set.range (Nat.nth P) = Set.range (fun j : ℕ => g (j + 1)) := by
    rw [hrange]
    exact Nat.range_nth_of_infinite hinf
  have := (StrictMono.range_inj (Nat.nth_strictMono hinf) hmono).mp hr2
  exact congrFun this j

lemma A371176_eq {n : ℕ} (hn : 1 ≤ n) : A371176 n = g n := by
  have := nth_eq (n - 1)
  have e : n - 1 + 1 = n := by omega
  rw [e] at this
  exact this

lemma mem_enc (k i : ℕ) : i ∈ encodedSet k ↔ 1 ≤ i ∧ k.testBit (i - 1) = true := by
  unfold encodedSet
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h3 := Nat.ge_two_pow_of_testBit h2
    have h4 : i - 1 < 2 ^ (i - 1) := Nat.lt_two_pow_self
    exact ⟨⟨h1, by omega⟩, h2⟩

lemma mem_enc_succ (k j : ℕ) : j + 1 ∈ encodedSet k ↔ k.testBit j = true := by
  rw [mem_enc]
  simp

lemma zero_notMem_enc (k : ℕ) : 0 ∉ encodedSet k := by
  rw [mem_enc]; omega

lemma enc_two_mul (k : ℕ) : encodedSet (2 * k) = (encodedSet k).image (fun i => i + 1) := by
  ext i
  rw [Finset.mem_image]
  have hk : 2 * k / 2 = k := by omega
  constructor
  · intro hi
    rcases i with _ | j
    · exact absurd hi (zero_notMem_enc _)
    · rw [mem_enc_succ] at hi
      rcases j with _ | j
      · rw [Nat.testBit_zero] at hi
        have : 2 * k % 2 = 0 := by omega
        simp [this] at hi
      · rw [Nat.testBit_add_one, hk] at hi
        exact ⟨j + 1, (mem_enc_succ k j).mpr hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    rcases j with _ | j
    · exact absurd hj (zero_notMem_enc _)
    · rw [mem_enc_succ] at hj
      rw [mem_enc_succ, Nat.testBit_add_one, hk]
      exact hj

lemma enc_two_mul_add_one (k : ℕ) :
    encodedSet (2 * k + 1) = insert 1 ((encodedSet k).image (fun i => i + 1)) := by
  ext i
  rw [Finset.mem_insert, Finset.mem_image]
  have hk : (2 * k + 1) / 2 = k := by omega
  constructor
  · intro hi
    rcases i with _ | j
    · exact absurd hi (zero_notMem_enc _)
    · rw [mem_enc_succ] at hi
      rcases j with _ | j
      · left; rfl
      · rw [Nat.testBit_add_one, hk] at hi
        right
        exact ⟨j + 1, (mem_enc_succ k j).mpr hi, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · have : 1 = 0 + 1 := rfl
      rw [this, mem_enc_succ, Nat.testBit_zero]
      have : (2 * k + 1) % 2 = 1 := by omega
      simp [this]
    · rcases j with _ | j
      · exact absurd hj (zero_notMem_enc _)
      · rw [mem_enc_succ] at hj
        rw [mem_enc_succ, Nat.testBit_add_one, hk]
        exact hj

lemma succ_inj : Function.Injective (fun i : ℕ => i + 1) := fun a b hab => by
  simpa using hab

lemma card_enc : ∀ k : ℕ, (encodedSet k).card = ds k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0
      rw [ds_zero, Finset.card_eq_zero]
      ext i
      simp [mem_enc]
    · have hs := ds_step k
      have ih' := ih (k / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm
      · have e : k = 2 * (k / 2) := by omega
        rw [e, enc_two_mul, Finset.card_image_of_injective _ succ_inj, ih', ← e]
        omega
      · have e : k = 2 * (k / 2) + 1 := by omega
        have hni : 1 ∉ (encodedSet (k / 2)).image (fun i => i + 1) := by
          rw [Finset.mem_image]
          rintro ⟨j, hj, hj1⟩
          have : j = 0 := by omega
          subst this
          exact zero_notMem_enc _ hj
        rw [e, enc_two_mul_add_one, Finset.card_insert_of_notMem hni,
          Finset.card_image_of_injective _ succ_inj, ih', ← e]
        omega

lemma sum_enc_two_mul (k : ℕ) :
    ∑ i ∈ encodedSet (2 * k), i = ∑ i ∈ encodedSet k, i + (encodedSet k).card := by
  rw [enc_two_mul, Finset.sum_image (fun a _ b _ hab => succ_inj hab), Finset.sum_add_distrib]
  simp

end OMA.P373853

open OMA.S_oeis_a373853 OMA.P373853 in
theorem OMA.solution : type_of% @OMA.S_oeis_a373853.main := by
  intro n hn
  have hc : A371176 n = g n := A371176_eq hn
  obtain ⟨-, -, c3, -⟩ := key n (by omega)
  unfold a A373346 A007895
  rw [sum_enc_two_mul, card_enc, hc, c3]
