import OMAStatements.S_oeis_a340348
import Mathlib

namespace OMA.W234

open OMA.S_oeis_a340348

lemma dec_app (A B : ℕ) :
    decimal (A * 10 ^ (decimal B).length + B) = decimal A ++ decimal B := by
  unfold decimal
  rw [List.length_reverse, ← List.reverse_append, Nat.digits_append_digits (by norm_num : 0 < 10)]
  congr 2; ring

lemma dec_pow (p s : ℕ) (hp : 0 < p) :
    decimal (p * 10 ^ s) = decimal p ++ List.replicate s 0 := by
  unfold decimal
  rw [mul_comm, Nat.digits_base_pow_mul (by norm_num) hp, List.reverse_append,
    List.reverse_replicate]

lemma dec_ne_nil {x : ℕ} (hx : 0 < x) : decimal x ≠ [] := by
  unfold decimal
  simp only [ne_eq, List.reverse_eq_nil_iff]
  exact Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)

lemma lt_pow_len (x : ℕ) : x < 10 ^ (decimal x).length := by
  unfold decimal; rw [List.length_reverse]
  exact Nat.lt_base_pow_length_digits (by norm_num)

lemma dec_inj {u v : ℕ} (h : decimal u = decimal v) : u = v := by
  have := congrArg (fun l => Nat.ofDigits 10 l.reverse) h
  simpa [decimal, Nat.ofDigits_digits] using this

lemma dec_head {s d : ℕ} {t : List ℕ} (hs : s ≠ 0) (h : decimal s = d :: t) : d ≠ 0 := by
  have h1 := Nat.getLast_digit_ne_zero 10 hs
  unfold decimal at h
  rw [List.reverse_eq_cons_iff] at h
  simp only [h, List.getLast_append_singleton] at h1
  exact h1

lemma dec_ofDigits (L : List ℕ) (h1 : ∀ l ∈ L, l < 10) (h2 : ∀ d t, L = d :: t → d ≠ 0) :
    decimal (Nat.ofDigits 10 L.reverse) = L := by
  unfold decimal
  rw [Nat.digits_ofDigits 10 (by norm_num) L.reverse (by simpa using h1) ?_, List.reverse_reverse]
  intro h
  rw [List.getLast_reverse]
  cases L with
  | nil => simp at h
  | cons d t => simpa using h2 d t rfl

lemma input_lt (a : ℕ → ℕ) : ∀ n, ∀ l ∈ input a n, l < 10 := by
  intro n
  induction n with
  | zero => simp [input]
  | succ n ih =>
    intro l hl
    simp only [input, List.mem_append] at hl
    rcases hl with hl | hl | hl
    · exact ih l hl
    · simp only [decimal, List.mem_reverse] at hl; exact Nat.digits_lt_base (by norm_num) hl
    · simp only [decimal, List.mem_reverse] at hl; exact Nat.digits_lt_base (by norm_num) hl

lemma io_agree (a b : ℕ → ℕ) (n : ℕ) (h : ∀ j < 2 * n, b j = a j) :
    input b n = input a n ∧ output b n = output a n := by
  induction n with
  | zero => simp [input, output]
  | succ n ih =>
    have h1 := h (2 * n) (by omega)
    have h2 := h (2 * n + 1) (by omega)
    obtain ⟨e1, e2⟩ := ih (fun j hj => h j (by omega))
    simp only [input, output, e1, e2, h1, h2]
    exact ⟨trivial, trivial⟩

def Rp (N r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Rp N r j * 10 ^ r + N

lemma Rp_dec (N r : ℕ) (hr : (decimal N).length = r) (j : ℕ) :
    decimal (Rp N r (j + 1)) = decimal (Rp N r j) ++ decimal N := by
  simp only [Rp]; rw [← hr]; exact dec_app _ _

lemma Rp_comm (N r : ℕ) (hr : (decimal N).length = r) :
    ∀ j, decimal N ++ decimal (Rp N r j) = decimal (Rp N r j) ++ decimal N := by
  intro j
  induction j with
  | zero => simp [Rp, decimal]
  | succ j ih =>
    rw [Rp_dec N r hr j, ← List.append_assoc, ih, List.append_assoc]

lemma Rp_ge (N r : ℕ) (hN : 0 < N) : ∀ j, j ≤ Rp N r j := by
  intro j
  induction j with
  | zero => simp [Rp]
  | succ j ih =>
    simp only [Rp]
    have : 1 ≤ 10 ^ r := Nat.one_le_pow _ _ (by norm_num)
    have : Rp N r j ≤ Rp N r j * 10 ^ r := Nat.le_mul_of_pos_right _ this
    omega

def qseq (q0 Y : ℕ) : ℕ → ℕ
  | 0 => q0
  | k + 1 => qseq q0 Y k * 10 ^ (decimal (qseq q0 Y k + Y + 1)).length

lemma qseq_pos (q0 Y : ℕ) (h : 0 < q0) : ∀ k, 0 < qseq q0 Y k := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih => simp only [qseq]; positivity

def bseq (a : ℕ → ℕ) (n m Y q0 : ℕ) (i : ℕ) : ℕ :=
  if i < 2 * n then a i else if i = 2 * n then m else if i = 2 * n + 1 then Y
  else if (i - 2 * n) % 2 = 0 then qseq q0 Y ((i - 2 * n - 2) / 2) + Y + 1
  else qseq q0 Y ((i - 2 * n - 2) / 2 + 1)

lemma b_x (a : ℕ → ℕ) (n m Y q0 k : ℕ) :
    bseq a n m Y q0 (2 * (n + 1 + k)) = qseq q0 Y k + Y + 1 := by
  unfold bseq
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 3; omega

lemma b_y (a : ℕ → ℕ) (n m Y q0 k : ℕ) :
    bseq a n m Y q0 (2 * (n + 1 + k) + 1) = qseq q0 Y (k + 1) := by
  unfold bseq
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 2; omega

end OMA.W234

open OMA.S_oeis_a340348 OMA.W234 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340348.main := by
  rintro a ⟨⟨hpos, hinj, hpre⟩, hlex⟩ m hm
  by_contra hne
  push Not at hne
  have hfin : {i | a i ≤ m}.Finite := (Set.finite_Iic m).preimage hinj.injOn
  obtain ⟨N0, hN0⟩ := hfin.bddAbove
  have hbig : ∀ i, N0 < i → m < a i := by
    intro i hi
    by_contra h
    push Not at h
    have := hN0 (show i ∈ {i | a i ≤ m} from h)
    omega
  -- pending lists
  have hL : ∀ n, ∃ L, input a n = output a n ++ L := fun n => by
    obtain ⟨L, hL⟩ := hpre n; exact ⟨L, hL.symm⟩
  have hnotboth : ∀ n, input a n = output a n → input a (n + 1) ≠ output a (n + 1) := by
    intro n h1 h2
    simp only [input, output, h1, List.append_cancel_left_eq] at h2
    rw [← dec_app] at h2
    have h3 := dec_inj h2
    have hx := hpos (2 * n)
    have hy := hpos (2 * n + 1)
    have hlen : 1 ≤ (decimal (a (2 * n + 1))).length :=
      List.length_pos_iff.mpr (dec_ne_nil hy)
    have : 10 ≤ 10 ^ (decimal (a (2 * n + 1))).length := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hlen
    nlinarith
  obtain ⟨n, hn2, L, hLn, hLne⟩ : ∃ n, N0 < 2 * n ∧ ∃ L, input a n = output a n ++ L ∧ L ≠ [] := by
    obtain ⟨L1, hL1⟩ := hL (N0 + 1)
    by_cases hc : L1 = []
    · obtain ⟨L2, hL2⟩ := hL (N0 + 1 + 1)
      refine ⟨N0 + 1 + 1, by omega, L2, hL2, ?_⟩
      rintro rfl
      apply hnotboth (N0 + 1) (by rw [hL1, hc, List.append_nil])
      rw [hL2, List.append_nil]
    · exact ⟨N0 + 1, by omega, L1, hL1, hc⟩
  -- head of L nonzero
  have hLhead : ∀ d t, L = d :: t → d ≠ 0 := by
    intro d t hdt
    obtain ⟨u, hu⟩ := hpre (n + 1)
    simp only [input, output, hLn, List.append_assoc, List.append_cancel_left_eq] at hu
    have hs : a (2 * n) + a (2 * n + 1) ≠ 0 := by have := hpos (2 * n); omega
    obtain ⟨e, f, hef⟩ := List.exists_cons_of_ne_nil (dec_ne_nil (Nat.pos_of_ne_zero hs))
    rw [hef, hdt] at hu
    simp only [List.cons_append, List.cons.injEq] at hu
    rw [← hu.1]
    exact dec_head hs hef
  have hLlt : ∀ l ∈ L, l < 10 := by
    intro l hl
    apply input_lt a n l
    rw [hLn]; exact List.mem_append_right _ hl
  set p := Nat.ofDigits 10 L.reverse with hp
  have hdp : decimal p = L := dec_ofDigits L hLlt hLhead
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso; apply hLne; rw [← hdp, h]; simp [decimal]
    · exact h
  set s := (decimal m).length with hs
  set N := p * 10 ^ s + m with hN
  have hdN : decimal N = L ++ decimal m := by rw [hN, hs, dec_app, hdp]
  set r := (decimal N).length with hr
  have hN0' : 0 < N := by positivity
  set K := (Finset.range (2 * n)).sup a + m with hK
  set q0 := p * 10 ^ s with hq0
  set Y := Rp N r (K + 1) * 10 ^ r + q0 with hY
  have hdq0 : decimal q0 = L ++ List.replicate s 0 := by rw [hq0, dec_pow p s hp0, hdp]
  have hlq0 : (decimal q0).length = r := by
    rw [hdq0, hr, hdN]; simp [hs]
  have hYK : K < Y := by
    have h1 := Rp_ge N r hN0' (K + 1)
    have : 1 ≤ 10 ^ r := Nat.one_le_pow _ _ (by norm_num)
    have : Rp N r (K + 1) ≤ Rp N r (K + 1) * 10 ^ r := Nat.le_mul_of_pos_right _ this
    omega
  have hq0p : 0 < q0 := by positivity
  set b := bseq a n m Y q0 with hb
  have b_lt : ∀ i < 2 * n, b i = a i := by
    intro i hi; simp only [hb, bseq, if_pos hi]
  have b_m : b (2 * n) = m := by simp [hb, bseq]
  have b_Y : b (2 * n + 1) = Y := by simp [hb, bseq]
  -- invariant
  have hinv : ∀ k, input b (n + 1 + k) = output b (n + 1 + k) ++ decimal (qseq q0 Y k) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨e1, e2⟩ := io_agree a b n b_lt
      simp only [input, output, e1, e2, b_m, b_Y, hLn, qseq]
      have hmY : m + Y = Rp N r (K + 1 + 1) := by simp only [hY, Rp]; ring
      have hdY : decimal Y = decimal (Rp N r (K + 1)) ++ decimal q0 := by
        rw [hY, ← hlq0, dec_app]
      rw [hmY, Rp_dec N r hr.symm, hdY, ← Rp_comm N r hr.symm (K + 1), hdN]
      simp only [List.append_assoc]
    | succ k ih =>
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by ring]
      simp only [input, output]
      rw [ih]
      rw [show 2 * (n + 1 + k) = 2 * (n + 1 + k) from rfl, hb, b_x, b_y]
      simp only [qseq]
      rw [show qseq q0 Y k + Y + 1 + qseq q0 Y k * 10 ^ (decimal (qseq q0 Y k + Y + 1)).length
          = qseq q0 Y k * 10 ^ (decimal (qseq q0 Y k + Y + 1)).length + (qseq q0 Y k + Y + 1)
          by ring, dec_app]
      simp
  -- tail
  set t : ℕ → ℕ := fun i => b (2 * n + 2 + i) with ht
  have ht_even : ∀ k, t (2 * k) = qseq q0 Y k + Y + 1 := by
    intro k; simp only [ht]
    rw [show 2 * n + 2 + 2 * k = 2 * (n + 1 + k) by ring, hb, b_x]
  have ht_odd : ∀ k, t (2 * k + 1) = qseq q0 Y (k + 1) := by
    intro k; simp only [ht]
    rw [show 2 * n + 2 + (2 * k + 1) = 2 * (n + 1 + k) + 1 by ring, hb, b_y]
  have htmono : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro i
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [ht_even, ht_odd]
      simp only [qseq]
      have h1 := lt_pow_len (qseq q0 Y k + Y + 1)
      have h2 := qseq_pos q0 Y hq0p k
      nlinarith
    · rw [ht_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, ht_even]
      omega
  have htY : ∀ i, Y < t i := by
    intro i
    have h0 : Y < t 0 := by rw [show (0 : ℕ) = 2 * 0 by rfl, ht_even]; omega
    exact lt_of_lt_of_le h0 (htmono.monotone (Nat.zero_le i))
  have hreg : ∀ i, (i < 2 * n ∧ b i = a i) ∨ (i = 2 * n ∧ b i = m) ∨ (i = 2 * n + 1 ∧ b i = Y) ∨
      (2 * n + 2 ≤ i ∧ b i = t (i - (2 * n + 2))) := by
    intro i
    by_cases h1 : i < 2 * n
    · exact Or.inl ⟨h1, b_lt i h1⟩
    by_cases h2 : i = 2 * n
    · subst h2; exact Or.inr (Or.inl ⟨rfl, b_m⟩)
    by_cases h3 : i = 2 * n + 1
    · subst h3; exact Or.inr (Or.inr (Or.inl ⟨rfl, b_Y⟩))
    refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
    simp only [ht]; congr 1; omega
  have haK : ∀ i < 2 * n, a i ≤ (Finset.range (2 * n)).sup a := fun i hi =>
    Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
  have hvalid : Valid b := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rcases hreg i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2]; exact hpos i
      · rw [h2]; exact hm
      · rw [h2]; omega
      · rw [h2]; have := htY (i - (2 * n + 2)); omega
    · intro i j hij
      rcases hreg i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hreg j with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
      rw [h2, g2] at hij
      · exact hinj hij
      · exact absurd hij (hne i)
      · have := haK i h1; omega
      · have := haK i h1; have := htY (j - (2 * n + 2)); omega
      · exact absurd hij.symm (hne j)
      · omega
      · omega
      · have := htY (j - (2 * n + 2)); omega
      · have := haK j g1; omega
      · omega
      · omega
      · have := htY (j - (2 * n + 2)); omega
      · have := haK j g1; have := htY (i - (2 * n + 2)); omega
      · have := htY (i - (2 * n + 2)); omega
      · have := htY (i - (2 * n + 2)); omega
      · have := htmono.injective hij; omega
    · intro M
      by_cases hM : M ≤ n
      · obtain ⟨e1, e2⟩ := io_agree a b M (fun j hj => b_lt j (by omega))
        rw [e1, e2]; exact hpre M
      · obtain ⟨k, rfl⟩ : ∃ k, M = n + 1 + k := ⟨M - (n + 1), by omega⟩
        exact ⟨_, (hinv k).symm⟩
  have := hlex b hvalid (2 * n) (fun j hj => b_lt j hj)
  rw [b_m] at this
  have := hbig (2 * n) hn2
  omega
