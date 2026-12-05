import OMAStatements.S_oeis_a225620

-- Problem: A225620: Indices of partitions in the table of compositions of A228351.
-- Upstream: formal-conjectures statements/oeis-a225620.lean:0 (declaration OMA.S_oeis_a225620.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P225620
open OMA.S_oeis_a225620

/-! ## The code of a composition: `comp` and its inverse `enc` -/

lemma comp_zero : comp 0 = [] := by rw [comp]

lemma comp_step (z k : ℕ) : comp (2 ^ z * (2 * k + 1)) = (z + 1) :: comp k := by
  have hpos : 2 ^ z * (2 * k + 1) ≠ 0 := by positivity
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hv : padicValNat 2 (2 ^ z * (2 * k + 1)) = z := by
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega)]
    rfl
  have hd : 2 ^ z * (2 * k + 1) / 2 ^ (z + 1) = k := by
    rw [pow_succ, Nat.mul_div_mul_left _ _ (by positivity)]
    omega
  have h1 : comp (n + 1) =
      (padicValNat 2 (n + 1) + 1) :: comp ((n + 1) / 2 ^ (padicValNat 2 (n + 1) + 1)) := by
    rw [comp]
  have hn' : 2 ^ z * (2 * k + 1) = n + 1 := hn
  rw [← hn', hv, hd] at h1
  exact h1

/-- Induction along n = 2^z (2k+1). -/
lemma rec2 {P : ℕ → Prop} (h0 : P 0) (hs : ∀ z k, P k → P (2 ^ z * (2 * k + 1))) :
    ∀ n, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    · obtain ⟨z, m, ⟨k, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
      apply hs
      apply ih
      have := Nat.one_le_two_pow (n := z)
      nlinarith

/-- The number whose composition is the given list. -/
def enc : List ℕ → ℕ
  | [] => 0
  | p :: l => 2 ^ (p - 1) * (2 * enc l + 1)

lemma comp_pos : ∀ k, ∀ x ∈ comp k, 0 < x := by
  intro k
  induction k using rec2 with
  | h0 => simp [comp_zero]
  | hs z k ih =>
    intro x hx
    rw [comp_step] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih x hx

lemma enc_comp : ∀ k, enc (comp k) = k := by
  intro k
  induction k using rec2 with
  | h0 => simp [comp_zero, enc]
  | hs z k ih => rw [comp_step, enc, ih]; simp

lemma comp_enc : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → comp (enc l) = l := by
  intro l
  induction l with
  | nil => intro _; simp [enc, comp_zero]
  | cons p l ih =>
    intro h
    have hp : 0 < p := h p (by simp)
    rw [enc, comp_step, ih (fun x hx => h x (by simp [hx]))]
    congr 1
    omega

lemma sum_bounds : ∀ k, k < 2 ^ (comp k).sum ∧ 2 ^ (comp k).sum ≤ 2 * k + 1 := by
  intro k
  induction k using rec2 with
  | h0 => simp [comp_zero]
  | hs z k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [comp_step, List.sum_cons]
    have e : 2 ^ (z + 1 + (comp k).sum) = 2 ^ z * (2 * 2 ^ (comp k).sum) := by
      rw [pow_add, pow_succ]; ring
    rw [e]
    have hz : 0 < 2 ^ z := by positivity
    constructor
    · exact Nat.mul_lt_mul_of_pos_left (by omega) hz
    · have : 2 ^ z * (2 * 2 ^ (comp k).sum) ≤ 2 ^ z * (2 * (2 * k + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith

lemma enc_bounds (l : List ℕ) (h : ∀ x ∈ l, 0 < x) :
    enc l < 2 ^ l.sum ∧ 2 ^ l.sum ≤ 2 * enc l + 1 := by
  have := sum_bounds (enc l)
  rwa [comp_enc l h] at this

lemma two_pow_odd_inj {a c x y : ℕ} (h : 2 ^ a * (2 * x + 1) = 2 ^ c * (2 * y + 1)) :
    a = c ∧ x = y := by
  have h1 := comp_step a x
  rw [h, comp_step] at h1
  injection h1 with h2 h3
  refine ⟨by omega, ?_⟩
  rw [← enc_comp x, ← enc_comp y, h3]

/-! ## (C1) -/

/-- The number of 0's in the binary expansion. -/
def zeros (n : ℕ) : ℕ := (Nat.digits 2 n).count 0

lemma b_zero : b 0 = 0 := by rw [b]; simp

lemma zeros_step (n k : ℕ) :
    zeros (n + 2 ^ ((Nat.digits 2 n).length + k)) = zeros n + k := by
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (k := k) (m := 1) (n := n)
    (by norm_num) (by norm_num)
  rw [mul_one] at h
  unfold zeros
  rw [← h]
  simp [List.count_append]

lemma b_step (n k : ℕ) :
    b (n + 2 ^ ((Nat.digits 2 n).length + k)) = 2 ^ (zeros n + k) * (2 * b n + 1) := by
  have hlt : n < 2 ^ (Nat.digits 2 n).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hle : 2 ^ (Nat.digits 2 n).length ≤ 2 ^ ((Nat.digits 2 n).length + k) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hz := zeros_step n k
  have hn0 : n = 0 → (Nat.digits 2 n).length + k = zeros n + k := by
    rintro rfl; simp [zeros]
  generalize (Nat.digits 2 n).length + k = t at *
  have hlog : Nat.log 2 (n + 2 ^ t) = t :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  have hpos : 0 < 2 ^ t := by positivity
  rw [b, dif_neg (by omega), hlog]
  split_ifs with h
  · have hn : n = 0 := by omega
    subst hn
    rw [b_zero, ← hn0 rfl]
    simp
  · rw [Nat.add_sub_cancel]
    have h3 : zeros (n + 2 ^ t) = (Nat.digits 2 (n + 2 ^ t)).count 0 := rfl
    rw [← h3, hz]

lemma b_decomp {n : ℕ} (hn : 0 < n) :
    ∃ n' k, n' < n ∧ n = n' + 2 ^ ((Nat.digits 2 n').length + k) := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hpos : 0 < 2 ^ Nat.log 2 n := by positivity
  have h3 : (Nat.digits 2 (n - 2 ^ Nat.log 2 n)).length ≤ Nat.log 2 n := by
    rw [Nat.digits_length_le_iff (by norm_num)]
    rw [pow_succ] at h2
    omega
  refine ⟨n - 2 ^ Nat.log 2 n, Nat.log 2 n - (Nat.digits 2 (n - 2 ^ Nat.log 2 n)).length,
    by omega, ?_⟩
  rw [Nat.add_sub_cancel' h3]
  omega

lemma b_pos {n : ℕ} (hn : 0 < n) : 0 < b n := by
  obtain ⟨n', k, -, rfl⟩ := b_decomp hn
  rw [b_step]
  positivity

lemma b_fwd : ∀ n, 0 < n →
    (comp (b n)).Pairwise (fun x y => y ≤ x) ∧ ∀ x ∈ comp (b n), x ≤ zeros n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨n', k, hlt, rfl⟩ := b_decomp hn
    have h' : (comp (b n')).Pairwise (fun x y => y ≤ x) ∧ ∀ x ∈ comp (b n'), x ≤ zeros n' + 1 := by
      rcases Nat.eq_zero_or_pos n' with rfl | h0
      · simp [b_zero, comp_zero]
      · exact ih n' hlt h0
    rw [b_step, comp_step, zeros_step]
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, h'.1⟩, fun x hx => ?_⟩
    · have := h'.2 x hx
      omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := h'.2 x hx
        omega

lemma b_surj : ∀ (l : List ℕ) (p : ℕ), (∀ x ∈ p :: l, 0 < x) →
    (p :: l).Pairwise (fun x y => y ≤ x) → ∃ n, 0 < n ∧ b n = enc (p :: l) ∧ zeros n + 1 = p := by
  intro l
  induction l with
  | nil =>
    intro p hp _
    have hp0 : 0 < p := hp p (by simp)
    refine ⟨0 + 2 ^ ((Nat.digits 2 0).length + (p - 1)), by positivity, ?_, ?_⟩
    · rw [b_step, b_zero]
      simp [enc, zeros]
    · rw [zeros_step]
      simp [zeros]
      omega
  | cons q l ih =>
    intro p hp hpw
    have hp0 : 0 < p := hp p (by simp)
    obtain ⟨hq, hpw'⟩ := List.pairwise_cons.mp hpw
    have hqp : q ≤ p := hq q (by simp)
    obtain ⟨n', hn', hb, hz⟩ := ih q (fun x hx => hp x (by simp [hx])) hpw'
    refine ⟨n' + 2 ^ ((Nat.digits 2 n').length + (p - q)), by positivity, ?_, ?_⟩
    · rw [b_step, hb, enc]
      congr 2
      omega
    · rw [zeros_step]
      omega

lemma b_inj : ∀ n m, 0 < n → 0 < m → b n = b m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hn hm h
    obtain ⟨n', k, hlt, rfl⟩ := b_decomp hn
    obtain ⟨m', k', -, rfl⟩ := b_decomp hm
    rw [b_step, b_step] at h
    obtain ⟨h1, h2⟩ := two_pow_odd_inj h
    have hnm : n' = m' := by
      rcases Nat.eq_zero_or_pos n' with rfl | h0
      · rcases Nat.eq_zero_or_pos m' with rfl | h0'
        · rfl
        · have := b_pos h0'
          rw [b_zero] at h2
          omega
      · rcases Nat.eq_zero_or_pos m' with rfl | h0'
        · have := b_pos h0
          rw [b_zero] at h2
          omega
        · exact ih n' hlt m' h0 h0' h2
    subst hnm
    have : k = k' := by omega
    rw [this]

lemma isPart_iff (x : ℕ) : IsPartitionIndex x ↔ ∃ i : ℕ, 0 < i ∧ b i = x := by
  constructor
  · rintro ⟨hx, hpw⟩
    have hne : comp x ≠ [] := by
      intro h
      have := enc_comp x
      rw [h] at this
      simp [enc] at this
      omega
    obtain ⟨p, l, hpl⟩ := List.exists_cons_of_ne_nil hne
    have hpos : ∀ y ∈ p :: l, 0 < y := by rw [← hpl]; exact comp_pos x
    rw [hpl] at hpw
    obtain ⟨n, hn, hb, -⟩ := b_surj l p hpos hpw
    exact ⟨n, hn, by rw [hb, ← hpl, enc_comp]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨b_pos hi, (b_fwd i hi).1⟩

theorem c1 : Set.InjOn b (Set.Ioi 0) ∧
    ∀ n : ℕ, 1 ≤ n → a n = Nat.nth (fun x => ∃ i : ℕ, 0 < i ∧ b i = x) (n - 1) := by
  refine ⟨fun n hn m hm h => b_inj n m hn hm h, fun n _ => ?_⟩
  have : IsPartitionIndex = fun x => ∃ i : ℕ, 0 < i ∧ b i = x := by
    funext x
    exact propext (isPart_iff x)
  rw [a, this]

/-! ## (C2) -/

lemma enc_append (l : List ℕ) (q : ℕ) (hq : 0 < q) (hl : ∀ x ∈ l, 0 < x) :
    enc (l ++ [q]) = enc l + 2 ^ (l.sum + q - 1) := by
  induction l with
  | nil => simp [enc]
  | cons p l ih =>
    have hp : 0 < p := hl p (by simp)
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have ih' := ih (fun x hx => hl x (by simp [hx]))
    rw [List.cons_append, enc, ih', enc, List.sum_cons]
    have e1 : l.sum + (q' + 1) - 1 = l.sum + q' := by omega
    have e2 : p' + 1 + l.sum + (q' + 1) - 1 = p' + (l.sum + q') + 1 := by omega
    have e3 : p' + 1 - 1 = p' := by omega
    rw [e1, e2, e3, pow_succ, pow_add]
    ring

/-- Colexicographic order reverses the order of the codes. -/
lemma lex_enc : ∀ d c : List ℕ, d < c → (∀ x ∈ d, 0 < x) → (∀ x ∈ c, 0 < x) → d.sum = c.sum →
    enc c.reverse < enc d.reverse := by
  intro d
  induction d with
  | nil =>
    intro c h _ hc hs
    cases c with
    | nil => simp at h
    | cons e cs =>
      have := hc e (by simp)
      simp at hs
      omega
  | cons e ds ih =>
    intro c h hd hc hs
    cases c with
    | nil => simp at h
    | cons f cs =>
      have he := hd e (by simp)
      have hf := hc f (by simp)
      have hds : ∀ x ∈ ds, 0 < x := fun x hx => hd x (by simp [hx])
      have hcs : ∀ x ∈ cs, 0 < x := fun x hx => hc x (by simp [hx])
      have hds' : ∀ x ∈ ds.reverse, 0 < x := fun x hx => hds x (List.mem_reverse.mp hx)
      have hcs' : ∀ x ∈ cs.reverse, 0 < x := fun x hx => hcs x (List.mem_reverse.mp hx)
      rw [List.reverse_cons, List.reverse_cons, enc_append _ _ hf hcs', enc_append _ _ he hds',
        List.sum_reverse, List.sum_reverse]
      simp only [List.sum_cons] at hs
      rcases List.cons_lt_cons_iff.mp h with hab | ⟨hab, hlt⟩
      · have hB := enc_bounds cs.reverse hcs'
        have hD := enc_bounds ds.reverse hds'
        rw [List.sum_reverse] at hB hD
        have h3 : 2 ^ (cs.sum + 1) ≤ 2 ^ ds.sum := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at h3
        have e1 : cs.sum + f - 1 = ds.sum + e - 1 := by omega
        rw [e1]
        omega
      · subst hab
        have h4 := ih cs hlt hds hcs (by omega)
        have e1 : ds.sum = cs.sum := by omega
        rw [e1]
        omega

lemma comp_sum_of_mem {j y : ℕ} (h1 : 2 ^ (j - 1) ≤ y) (h2 : y < 2 ^ j) : (comp y).sum = j := by
  obtain ⟨h3, h4⟩ := sum_bounds y
  have a1 : j - 1 < (comp y).sum :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 h3)
  have a2 : (comp y).sum < j + 1 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by rw [pow_succ]; omega)
  omega

lemma two_pow_pred {j : ℕ} (hj : 1 ≤ j) : 2 ^ j = 2 * 2 ^ (j - 1) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [pow_succ]
  simp
  ring

lemma blocks_range {j : ℕ} (hj : 1 ≤ j) (d : Composition j) :
    2 ^ (j - 1) ≤ enc d.blocks ∧ enc d.blocks < 2 ^ j := by
  have h := enc_bounds d.blocks (fun x hx => d.blocks_pos hx)
  rw [d.blocks_sum] at h
  have := two_pow_pred hj
  omega

/-- The i-th composition of j in colexicographic order is the composition number 2^j - i. -/
lemma colexIndex_eq {j : ℕ} (hj : 1 ≤ j) (c : Composition j) :
    colexIndex c = 2 ^ j - enc c.blocks := by
  have hmono : ∀ d : Composition j,
      d.blocks.reverse < c.blocks.reverse ↔ enc c.blocks < enc d.blocks := by
    intro d
    have key : ∀ d c : Composition j, d.blocks.reverse < c.blocks.reverse →
        enc c.blocks < enc d.blocks := by
      intro d c h
      have := lex_enc _ _ h (fun x hx => d.blocks_pos (List.mem_reverse.mp hx))
        (fun x hx => c.blocks_pos (List.mem_reverse.mp hx))
        (by rw [List.sum_reverse, List.sum_reverse, d.blocks_sum, c.blocks_sum])
      simpa using this
    constructor
    · exact key d c
    · intro h
      rcases lt_trichotomy d.blocks.reverse c.blocks.reverse with h1 | h1 | h1
      · exact h1
      · have h2 : d.blocks = c.blocks := List.reverse_injective h1
        rw [h2] at h
        omega
      · have := key c d h1
        omega
  have hcard : colexIndex c = (Finset.Ioo (enc c.blocks) (2 ^ j)).card + 1 := by
    unfold colexIndex
    congr 1
    apply Finset.card_bij (fun d _ => enc d.blocks)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [Finset.mem_Ioo]
      exact ⟨(hmono d).mp hd, (blocks_range hj d).2⟩
    · intro d1 _ d2 _ h
      apply Composition.ext
      rw [← comp_enc d1.blocks (fun x hx => d1.blocks_pos hx), h,
        comp_enc d2.blocks (fun x hx => d2.blocks_pos hx)]
    · intro y hy
      rw [Finset.mem_Ioo] at hy
      have hs : (comp y).sum = j :=
        comp_sum_of_mem (by have := (blocks_range hj c).1; omega) hy.2
      refine ⟨⟨comp y, fun {i} hi => comp_pos y i hi, hs⟩, ?_, enc_comp y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine (hmono ⟨comp y, fun {i} hi => comp_pos y i hi, hs⟩).mpr ?_
      show enc c.blocks < enc (comp y)
      rw [enc_comp]
      exact hy.1
  rw [hcard, Nat.card_Ioo]
  have := (blocks_range hj c).2
  omega

lemma colex_iff (i : ℕ) : IsColexPartitionIndex i ↔
    ∃ j : ℕ, 1 ≤ j ∧ 1 ≤ i ∧ i ≤ 2 ^ (j - 1) ∧ IsPartitionIndex (2 ^ j - i) := by
  constructor
  · rintro ⟨j, hj, hi, hi2, c, hc, hpw⟩
    refine ⟨j, hj, hi, hi2, ?_⟩
    rw [colexIndex_eq hj c] at hc
    have hb := blocks_range hj c
    have e : 2 ^ j - i = enc c.blocks := by omega
    rw [e]
    refine ⟨by have := Nat.two_pow_pos (j - 1); omega, ?_⟩
    rw [comp_enc _ (fun x hx => c.blocks_pos hx)]
    exact hpw
  · rintro ⟨j, hj, hi, hi2, -, hpw⟩
    have h2 := two_pow_pred hj
    have hs : (comp (2 ^ j - i)).sum = j := comp_sum_of_mem (by omega) (by omega)
    refine ⟨j, hj, hi, hi2, ⟨comp (2 ^ j - i), fun {x} hx => comp_pos _ x hx, hs⟩, ?_, hpw⟩
    rw [colexIndex_eq hj]
    show 2 ^ j - enc (comp (2 ^ j - i)) = i
    rw [enc_comp]
    omega

lemma stab {j i : ℕ} (hj : 1 ≤ j) (hi1 : 1 ≤ i) (hi : i ≤ 2 ^ (j - 1)) :
    IsPartitionIndex (2 ^ (j + 1) - i) ↔ IsPartitionIndex (2 ^ j - i) := by
  have h2 := two_pow_pred hj
  have hs : (comp (2 ^ j - i)).sum = j := comp_sum_of_mem (by omega) (by omega)
  have hpos := comp_pos (2 ^ j - i)
  have e : 2 ^ (j + 1) - i = enc (comp (2 ^ j - i) ++ [1]) := by
    rw [enc_append _ _ (by norm_num) hpos, enc_comp, hs, pow_succ]
    simp
    omega
  have hc : comp (2 ^ (j + 1) - i) = comp (2 ^ j - i) ++ [1] := by
    rw [e, comp_enc]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hpos x hx
    · simp at hx
      omega
  have h3 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  unfold IsPartitionIndex
  rw [hc, List.pairwise_append]
  constructor
  · rintro ⟨-, h, -⟩
    exact ⟨by omega, h⟩
  · rintro ⟨-, h⟩
    refine ⟨by omega, h, by simp, ?_⟩
    intro x hx y hy
    have := hpos x hx
    simp at hy
    omega

lemma stab_add {j i : ℕ} (hj : 1 ≤ j) (hi1 : 1 ≤ i) (hi : i ≤ 2 ^ (j - 1)) (d : ℕ) :
    IsPartitionIndex (2 ^ (j + d) - i) ↔ IsPartitionIndex (2 ^ j - i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih, ← add_assoc]
    apply stab (by omega) hi1
    have : 2 ^ (j - 1) ≤ 2 ^ (j + d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma T_iff {m i : ℕ} (hm : 1 ≤ m) (hi1 : 1 ≤ i) (hi : i ≤ 2 ^ (m - 1)) :
    IsColexPartitionIndex i ↔ IsPartitionIndex (2 ^ m - i) := by
  rw [colex_iff]
  constructor
  · rintro ⟨j, hj, -, hij, hP⟩
    rcases le_total j m with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (stab_add hj hi1 hij d).mpr hP
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (stab_add hm hi1 hi d).mp hP
  · intro h
    exact ⟨m, hm, hi1, hi, h⟩

open Classical in
lemma refl_count {m : ℕ} (hm : 1 ≤ m) : ∀ u, u ≤ 2 ^ (m - 1) →
    Nat.count IsPartitionIndex (2 ^ m) =
      Nat.count IsPartitionIndex (2 ^ m - u) + Nat.count IsColexPartitionIndex (u + 1) := by
  have h2 := two_pow_pred hm
  intro u
  induction u with
  | zero =>
    intro _
    have h0 : ¬ IsColexPartitionIndex 0 := by
      rintro ⟨j, -, h, -⟩
      omega
    simp [Nat.count_succ, h0]
  | succ u ih =>
    intro hu
    rw [ih (by omega)]
    have e : 2 ^ m - u = (2 ^ m - (u + 1)) + 1 := by omega
    rw [e, Nat.count_succ, Nat.count_succ _ (u + 1)]
    have hiff := T_iff hm (i := u + 1) (by omega) hu
    by_cases h : IsColexPartitionIndex (u + 1)
    · rw [if_pos h, if_pos (hiff.mp h)]
      omega
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
      omega

/-- The partition of m attached to a partition index y with 2^(m-1) <= y < 2^m. -/
def toPart (m y : ℕ) (h : (comp y).sum = m) : Nat.Partition m :=
  ⟨(comp y : Multiset ℕ), fun {i} hi => comp_pos y i (by simpa using hi), by simpa using h⟩

open Classical in
lemma row_count {m : ℕ} (hm : 1 ≤ m) :
    Nat.count IsPartitionIndex (2 ^ m) =
      Nat.count IsPartitionIndex (2 ^ (m - 1)) + Fintype.card (Nat.Partition m) := by
  have h2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by have := two_pow_pred hm; omega
  conv_lhs => rw [h2]
  rw [Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range, ← Finset.card_univ]
  apply Finset.card_bij (fun k hk => toPart m (2 ^ (m - 1) + k)
    (comp_sum_of_mem (by omega)
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega)))
  · intro k hk
    exact Finset.mem_univ _
  · intro k1 hk1 k2 hk2 h
    have hp : (comp (2 ^ (m - 1) + k1) : Multiset ℕ) = (comp (2 ^ (m - 1) + k2) : Multiset ℕ) :=
      congrArg Nat.Partition.parts h
    have hperm := Quotient.exact hp
    have heq := List.Perm.eq_of_pairwise (le := fun x y => y ≤ x)
      (fun a b _ _ h1 h2 => le_antisymm h2 h1)
      (Finset.mem_filter.mp hk1).2.2 (Finset.mem_filter.mp hk2).2.2 hperm
    have := congrArg enc heq
    rw [enc_comp, enc_comp] at this
    omega
  · intro π _
    have hl : ((π.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = π.parts := Multiset.sort_eq _ _
    have hpw : (π.parts.sort (· ≥ ·)).Pairwise (fun x y => y ≤ x) := Multiset.pairwise_sort _ _
    have hpos : ∀ x ∈ π.parts.sort (· ≥ ·), 0 < x := by
      intro x hx
      apply π.parts_pos
      rw [← hl]
      exact hx
    have hsum : (π.parts.sort (· ≥ ·)).sum = m := by
      rw [← Multiset.sum_coe, hl, π.parts_sum]
    generalize π.parts.sort (· ≥ ·) = l at hl hpw hpos hsum
    have hb := enc_bounds l hpos
    rw [hsum] at hb
    have hy : 2 ^ (m - 1) + (enc l - 2 ^ (m - 1)) = enc l := by omega
    refine ⟨enc l - 2 ^ (m - 1), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range, hy]
      refine ⟨by omega, by omega, ?_⟩
      rw [comp_enc l hpos]
      exact hpw
    · apply Nat.Partition.ext
      show (comp (2 ^ (m - 1) + (enc l - 2 ^ (m - 1))) : Multiset ℕ) = π.parts
      rw [hy, comp_enc l hpos, hl]

open Classical in
lemma total_count : ∀ m, Nat.count IsPartitionIndex (2 ^ m) + 1 = A000070 m := by
  intro m
  induction m with
  | zero =>
    have h0 : ¬ IsPartitionIndex 0 := fun h => absurd h.1 (lt_irrefl 0)
    have h1 : Nat.count IsPartitionIndex 1 = 0 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Nat.count_succ, if_neg h0]
      simp
    simp [A000070, h1]
  | succ m ih =>
    rw [row_count (m := m + 1) (by omega)]
    simp only [Nat.add_sub_cancel]
    unfold A000070 at *
    rw [Finset.sum_range_succ]
    omega

lemma T_pow (j : ℕ) : IsColexPartitionIndex (2 ^ j) := by
  rw [T_iff (m := j + 1) (by omega) Nat.one_le_two_pow (by simp)]
  have e : 2 ^ (j + 1) - 2 ^ j = 2 ^ j * (2 * 0 + 1) := by rw [pow_succ]; omega
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [e, comp_step, comp_zero]
  simp

lemma T_inf : (Set.ofPred IsColexPartitionIndex).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 2 ^ j)
    (Nat.pow_right_injective le_rfl) T_pow

theorem c2 (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (hkp : k ≤ Fintype.card (Nat.Partition m)) :
    (a (A000070 m - k) : ℤ) = 2 ^ m - A228354 k := by
  classical
  have h2 := two_pow_pred hm
  have hT : Nat.count IsColexPartitionIndex (2 ^ (m - 1) + 1) = Fintype.card (Nat.Partition m) := by
    have h3 := refl_count hm (2 ^ (m - 1)) le_rfl
    have h4 := row_count hm
    have e : 2 ^ m - 2 ^ (m - 1) = 2 ^ (m - 1) := by omega
    rw [e] at h3
    omega
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.nth IsColexPartitionIndex (k - 1) := ⟨_, rfl⟩
  have ht1 : t < 2 ^ (m - 1) + 1 := by
    rw [ht]
    exact Nat.nth_lt_of_lt_count (by omega)
  have hTt : IsColexPartitionIndex t := by
    rw [ht]
    exact Nat.nth_mem_of_infinite T_inf _
  have ht0 : 1 ≤ t := by
    obtain ⟨j, -, h, -⟩ := hTt
    exact h
  have hc : Nat.count IsColexPartitionIndex (t + 1) = k := by
    rw [Nat.count_succ, if_pos hTt, ht, Nat.count_nth_of_infinite T_inf]
    omega
  have hr := refl_count hm t (by omega)
  rw [hc] at hr
  have hS : IsPartitionIndex (2 ^ m - t) := (T_iff hm ht0 (by omega)).mp hTt
  have hn := Nat.nth_count hS
  have htot := total_count m
  have e : A000070 m - k - 1 = Nat.count IsPartitionIndex (2 ^ m - t) := by omega
  have hfin : a (A000070 m - k) = 2 ^ m - t := by rw [a, e, hn]
  have hle : t ≤ 2 ^ m := by omega
  rw [hfin, A228354, ← ht]
  push_cast [Nat.cast_sub hle]
  ring

end OMA.P225620

theorem OMA.solution : type_of% @OMA.S_oeis_a225620.main :=
  ⟨OMA.P225620.c1, OMA.P225620.c2⟩
