import OMAStatements.S_oeis_a358654

namespace A358654Aux
open OMA.S_oeis_a358654

def val (l : List ℕ) : ℕ := Nat.ofDigits 2 l.reverse

def Bit (l : List ℕ) : Prop := ∀ d ∈ l, d < 2

lemma val_append (x y : List ℕ) : val (x ++ y) = val x * 2 ^ y.length + val y := by
  unfold val
  rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse]
  ring

lemma val_cons (b : ℕ) (x : List ℕ) : val (b :: x) = b * 2 ^ x.length + val x := by
  rw [show b :: x = [b] ++ x from rfl, val_append]
  simp [val, Nat.ofDigits]

lemma val_nil : val [] = 0 := rfl

lemma val_replicate (c : ℕ) : val (List.replicate c 0) = 0 := by
  induction c with
  | zero => rfl
  | succ c ih => rw [List.replicate_succ, val_cons, ih]; simp

lemma val_lt {l : List ℕ} (h : Bit l) : val l < 2 ^ l.length := by
  unfold val
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := l.reverse) (by norm_num)
    (fun d hd => h d (List.mem_reverse.mp hd))
  simpa using this

lemma val_ge {l : List ℕ} (h1 : l.head? = some 1) : 2 ^ (l.length - 1) ≤ val l := by
  cases l with
  | nil => simp at h1
  | cons b t =>
    simp at h1
    subst h1
    rw [val_cons]
    simp

lemma bits_val {l : List ℕ} (h : Bit l) (h1 : l.head? = some 1) : bits (val l) = l := by
  unfold bits val
  rw [Nat.digits_ofDigits 2 (by norm_num) l.reverse (fun d hd => h d (List.mem_reverse.mp hd))]
  · simp
  · intro hne
    rw [List.getLast_reverse]
    cases l with
    | nil => simp at h1
    | cons b t => simp at h1; simp [h1]

lemma val_bits (k : ℕ) : val (bits k) = k := by
  simp [val, bits, Nat.ofDigits_digits]

lemma bits_bit (k : ℕ) : Bit (bits k) := fun d hd =>
  Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)

def tok (b : ℕ) : List ℕ := if b = 0 then [0, 1] else [1]

def E : List ℕ → List ℕ
  | [] => []
  | b :: t => tok b ++ E t

def T (l : List ℕ) : List ℕ := l ++ [1] ++ List.replicate (l.count 0) 0

lemma E_len (l : List ℕ) : (E l).length = l.length + l.count 0 := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp only [E, tok, List.length_append, ih, List.count_cons, List.length_cons]
    split_ifs <;> simp_all <;> omega

lemma T_len (l : List ℕ) : (T l).length = l.length + l.count 0 + 1 := by
  simp [T]; omega

lemma E_bit {l : List ℕ} (h : Bit l) : Bit (E l) := by
  induction l with
  | nil => intro d hd; simp [E] at hd
  | cons b t ih =>
    intro d hd
    simp only [E, tok, List.mem_append] at hd
    rcases hd with hd | hd
    · split_ifs at hd <;> simp at hd <;> omega
    · exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) d hd

lemma T_bit {l : List ℕ} (h : Bit l) : Bit (T l) := by
  intro d hd
  simp only [T, List.mem_append, List.mem_singleton, List.mem_replicate] at hd
  rcases hd with (hd | hd) | hd
  · exact h d hd
  · omega
  · omega

lemma bit_cons {b : ℕ} {t : List ℕ} (h : Bit (b :: t)) : b < 2 ∧ Bit t :=
  ⟨h b (List.mem_cons_self), fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

lemma rewrite_E {l : List ℕ} (h : Bit l) : rewrite (E l) = l := by
  induction l with
  | nil => simp [E, rewrite]
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := bit_cons h
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases hb' with rfl | rfl
    · simp [E, tok, rewrite, ih ht]
    · simp [E, tok, rewrite, ih ht]

lemma E_head {l : List ℕ} (h1 : l.head? = some 1) : (E l).head? = some 1 := by
  cases l with
  | nil => simp at h1
  | cons b t => simp at h1; subst h1; simp [E, tok]

lemma E_last : ∀ {l : List ℕ}, l ≠ [] → ∃ p, E l = p ++ [1]
  | [], h => absurd rfl h
  | [b], _ => by
    by_cases hb : b = 0
    · exact ⟨[0], by simp [E, tok, hb]⟩
    · exact ⟨[], by simp [E, tok, hb]⟩
  | b :: c :: t, _ => by
    obtain ⟨p, hp⟩ := E_last (l := c :: t) (by simp)
    exact ⟨tok b ++ p, by rw [E, hp]; simp⟩

lemma no00_one (y : List ℕ) : ¬ [0, 0] <:+: (1 :: y) ↔ ¬ [0, 0] <:+: y := by
  rw [List.infix_cons_iff]
  simp

lemma E_no00 (l : List ℕ) : ¬ [0, 0] <:+: E l := by
  induction l with
  | nil => simp [E]
  | cons b t ih =>
    by_cases hb : b = 0
    · simp only [E, tok, hb, if_true, List.cons_append, List.nil_append]
      rw [List.infix_cons_iff]
      simp only [List.cons_prefix_cons, not_or]
      refine ⟨by simp, ?_⟩
      rw [no00_one]
      exact ih
    · simp only [E, tok, hb, if_false, List.cons_append, List.nil_append]
      rw [no00_one]
      exact ih

theorem E_rewrite : ∀ (x : List ℕ), Bit x → ¬ [0, 0] <:+: x → (x = [] ∨ x.getLast? = some 1) →
    E (rewrite x) = x ∧ Bit (rewrite x)
  | [], _, _, _ => by simp [rewrite, E, Bit]
  | 1 :: t, h, hn, hl => by
    have ht := (bit_cons h).2
    have hnt : ¬ [0, 0] <:+: t := (no00_one t).mp hn
    have hlt : t = [] ∨ t.getLast? = some 1 := by
      rcases t with _ | ⟨c, u⟩
      · left; rfl
      · right
        rcases hl with hl | hl
        · simp at hl
        · simpa [List.getLast?_cons_cons] using hl
    obtain ⟨ih1, ih2⟩ := E_rewrite t ht hnt hlt
    refine ⟨?_, ?_⟩
    · simp [rewrite, E, tok, ih1]
    · intro d hd
      simp [rewrite] at hd
      rcases hd with rfl | hd
      · norm_num
      · exact ih2 d hd
  | 0 :: 1 :: u, h, hn, hl => by
    have hu := (bit_cons (bit_cons h).2).2
    have hnu : ¬ [0, 0] <:+: u := by
      intro hc
      exact hn (List.IsInfix.trans hc (List.infix_cons (List.infix_cons (List.infix_refl u))))
    have hlu : u = [] ∨ u.getLast? = some 1 := by
      rcases u with _ | ⟨c, v⟩
      · left; rfl
      · right
        rcases hl with hl | hl
        · simp at hl
        · simpa [List.getLast?_cons_cons] using hl
    obtain ⟨ih1, ih2⟩ := E_rewrite u hu hnu hlu
    refine ⟨?_, ?_⟩
    · simp [rewrite, E, tok, ih1]
    · intro d hd
      simp [rewrite] at hd
      rcases hd with rfl | hd
      · norm_num
      · exact ih2 d hd
  | 0 :: 0 :: u, _, hn, _ => by
    exact absurd (List.IsPrefix.isInfix (by simp)) hn
  | [0], _, _, hl => by simp at hl
  | (b + 2) :: t, h, _, _ => by
    have := (bit_cons h).1
    omega
  | 0 :: (c + 2) :: t, h, _, _ => by
    have := (bit_cons (bit_cons h).2).1
    omega

lemma Q_of {l : List ℕ} (h : Bit l) (h1 : l.head? = some 1) :
    isA247648 (val (E l)) ∧ rewrite (bits (val (E l))) = l := by
  have hb : bits (val (E l)) = E l := bits_val (E_bit h) (E_head h1)
  unfold isA247648
  rw [hb]
  refine ⟨⟨E_head h1, ?_, E_no00 l⟩, rewrite_E h⟩
  have hne : l ≠ [] := by rintro rfl; simp at h1
  obtain ⟨p, hp⟩ := E_last hne
  rw [hp]
  simp

lemma Q_to {k : ℕ} (hk : isA247648 k) :
    Bit (rewrite (bits k)) ∧ (rewrite (bits k)).head? = some 1 ∧
      val (E (rewrite (bits k))) = k := by
  obtain ⟨h1, h2, h3⟩ := hk
  obtain ⟨e1, e2⟩ := E_rewrite (bits k) (bits_bit k) h3 (Or.inr h2)
  refine ⟨e2, ?_, by rw [e1, val_bits]⟩
  rcases hbk : bits k with _ | ⟨b, t⟩
  · rw [hbk] at h1; simp at h1
  · rw [hbk] at h1
    simp at h1
    subst h1
    simp [rewrite]

lemma A025480_eq (w c : ℕ) : A025480 ((2 * w + 1) * 2 ^ c - 1) = w := by
  induction c with
  | zero =>
    rw [A025480]
    simp
  | succ c ih =>
    have hpos : 1 ≤ (2 * w + 1) * 2 ^ c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e : (2 * w + 1) * 2 ^ (c + 1) - 1 = 2 * ((2 * w + 1) * 2 ^ c - 1) + 1 := by
      have : (2 * w + 1) * 2 ^ (c + 1) = 2 * ((2 * w + 1) * 2 ^ c) := by ring
      omega
    rw [e, A025480, dif_neg (by omega)]
    rw [show (2 * ((2 * w + 1) * 2 ^ c - 1) + 1) / 2 = (2 * w + 1) * 2 ^ c - 1 by omega, ih]

lemma takeWhile_rep (c : ℕ) (r : List ℕ) :
    ((List.replicate c 0 ++ 1 :: r).takeWhile (fun d => d = 0)).length = c := by
  induction c with
  | zero => simp
  | succ c ih => simpa [List.replicate_succ, List.takeWhile_cons] using ih

lemma val_T (l : List ℕ) : val (T l) = (2 * val l + 1) * 2 ^ (l.count 0) := by
  unfold T
  rw [val_append, val_append, val_replicate]
  simp [val, Nat.ofDigits]
  ring

lemma T_head {l : List ℕ} (h1 : l = [] ∨ l.head? = some 1) : (T l).head? = some 1 := by
  rcases h1 with rfl | h1
  · simp [T]
  · cases l with
    | nil => simp at h1
    | cons b t => simp at h1; subst h1; simp [T]

lemma P_of {l : List ℕ} (h : Bit l) (h1 : l = [] ∨ l.head? = some 1) :
    isA353654 (val (T l)) ∧ A025480 (val (T l) - 1) = val l := by
  have hb : bits (val (T l)) = T l := bits_val (T_bit h) (T_head h1)
  refine ⟨⟨by rw [val_T]; positivity, ?_⟩, by rw [val_T, A025480_eq]⟩
  have hd : Nat.digits 2 (val (T l)) = List.replicate (l.count 0) 0 ++ 1 :: l.reverse := by
    have : Nat.digits 2 (val (T l)) = (bits (val (T l))).reverse := by simp [bits]
    rw [this, hb]
    simp [T]
  unfold otherZeros trailingZeros
  rw [hd, hb, takeWhile_rep]
  simp [T, List.count_replicate]

lemma P_to {k : ℕ} (hk : isA353654 k) :
    Bit (bits (A025480 (k - 1))) ∧
      (bits (A025480 (k - 1)) = [] ∨ (bits (A025480 (k - 1))).head? = some 1) ∧
      val (T (bits (A025480 (k - 1)))) = k := by
  obtain ⟨hk0, hk1⟩ := hk
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := k) (by omega)
  obtain ⟨w, rfl⟩ := hm
  have hw : A025480 (2 ^ v * (2 * w + 1) - 1) = w := by
    rw [mul_comm]; exact A025480_eq w v
  rw [hw]
  refine ⟨bits_bit w, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos w with rfl | hw0
    · left; simp [bits]
    · right
      unfold bits
      have hne : Nat.digits 2 w ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      rw [List.head?_reverse, List.getLast?_eq_getLast hne]
      have h1 := Nat.getLast_digit_ne_zero 2 (show w ≠ 0 by omega)
      have h2 := Nat.digits_lt_base (b := 2) (m := w) (by norm_num) (List.getLast_mem hne)
      congr 1
      omega
  · have hd : Nat.digits 2 (2 ^ v * (2 * w + 1)) = List.replicate v 0 ++ 1 :: Nat.digits 2 w := by
      rw [Nat.digits_base_pow_mul (by norm_num) (by omega)]
      congr 1
      rw [Nat.digits_def' (by norm_num) (by omega)]
      congr 1
      · omega
      · congr 1; omega
    unfold otherZeros at hk1
    unfold trailingZeros bits at hk1
    rw [hd, takeWhile_rep] at hk1
    simp [List.count_replicate] at hk1
    have hc : (bits w).count 0 = v := by
      unfold bits
      rw [List.count_reverse]
      omega
    rw [val_T, val_bits, hc, mul_comm]

lemma E_cons (b : ℕ) (t : List ℕ) : E (b :: t) = tok b ++ E t := rfl

lemma T_cons (b : ℕ) (t : List ℕ) :
    T (b :: t) = b :: (T t ++ List.replicate (if b = 0 then 1 else 0) 0) := by
  unfold T
  simp only [List.count_cons, List.cons_append, List.append_assoc, List.replicate_add]
  split_ifs with h <;> simp_all

lemma E_nil_iff {l : List ℕ} (h : (E l).length = 0) : l = [] := by
  rw [E_len] at h
  exact List.eq_nil_of_length_eq_zero (by omega)

lemma cross {A B : List ℕ} (hA : Bit A) (hl : A.length = B.length) :
    val (0 :: A) < val (1 :: B) := by
  rw [val_cons, val_cons, ← hl]
  have := val_lt hA
  omega

theorem mono_eq : ∀ (l l' : List ℕ), Bit l → Bit l' → (E l).length = (E l').length →
    val (E l) < val (E l') → val (T l) < val (T l')
  | [], l', _, _, hlen, hlt => by
    have : l' = [] := E_nil_iff (by rw [← hlen]; rfl)
    subst this
    exact absurd hlt (lt_irrefl _)
  | _ :: _, [], _, _, hlen, _ => by
    rw [E_len, E_len] at hlen
    simp at hlen
  | a :: r, a' :: r', h, h', hlen, hlt => by
    obtain ⟨ha, hr⟩ := bit_cons h
    obtain ⟨ha', hr'⟩ := bit_cons h'
    have hEr := E_bit hr
    have hEr' := E_bit hr'
    by_cases hab : a = a'
    · subst hab
      rw [E_cons, E_cons, val_append, val_append] at hlt
      have hl2 : (E r).length = (E r').length := by
        rw [E_cons, E_cons, List.length_append, List.length_append] at hlen
        omega
      rw [hl2] at hlt
      have hlt' : val (E r) < val (E r') := by omega
      have ih := mono_eq r r' hr hr' hl2 hlt'
      have hT : (T r).length = (T r').length := by
        rw [T_len, T_len, ← E_len, ← E_len, hl2]
      rw [T_cons, T_cons, val_cons, val_cons, List.length_append, List.length_append, hT,
        val_append, val_append, val_replicate, List.length_replicate]
      have : 0 < 2 ^ (if a = 0 then 1 else 0) := by positivity
      nlinarith
    · have hcase : (a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 0) := by omega
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- T l starts with 0, T l' with 1, same length
        have hTl : (T (0 :: r)).length = (T (1 :: r')).length := by
          rw [T_len, T_len, ← E_len, ← E_len, hlen]
        rw [T_cons, T_cons]
        have hlen2 := hlen
        rw [E_len, E_len] at hlen2
        simp [List.count_cons] at hlen2
        apply cross _ (by simp [T_len]; omega)
        intro d hd
        simp only [List.mem_append, List.mem_replicate] at hd
        rcases hd with hd | hd
        · exact T_bit hr d hd
        · omega
      · -- contradiction: E l starts with 1, E l' starts with 0
        exfalso
        rw [E_cons, E_cons] at hlt hlen
        simp only [tok, if_true, one_ne_zero, if_false, List.cons_append, List.nil_append,
          List.length_cons] at hlt hlen
        rw [val_cons, val_cons, val_cons] at hlt
        have hb := val_lt hEr'
        have : (E r').length + 1 = (E r).length := by omega
        rw [← this] at hlt
        rw [pow_succ] at hlt
        omega

lemma mono {l l' : List ℕ} (h : Bit l) (h' : Bit l') (h1 : l.head? = some 1)
    (h1' : l'.head? = some 1) (hlt : val (E l) < val (E l')) : val (T l) < val (T l') := by
  rcases lt_trichotomy (E l).length (E l').length with hc | hc | hc
  · have a1 := val_lt (T_bit h)
    have a2 := val_ge (T_head (Or.inr h1'))
    have : (T l).length ≤ (T l').length - 1 := by
      rw [T_len, T_len, ← E_len, ← E_len]; omega
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
    omega
  · exact mono_eq l l' h h' hc hlt
  · exfalso
    have a1 := val_lt (E_bit h')
    have a2 := val_ge (E_head h1)
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show (E l').length ≤ (E l).length - 1 by omega)
    omega

def Phi (y : ℕ) : ℕ := val (T (rewrite (bits y)))

lemma Qinf : (Set.ofPred isA247648).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  refine ⟨val (E (List.replicate (m + 1) 1)), (Q_of ?_ ?_).1, ?_⟩
  · intro d hd; simp [List.mem_replicate] at hd; omega
  · simp [List.replicate_succ]
  · have h1 := val_ge (E_head (l := List.replicate (m + 1) 1) (by simp [List.replicate_succ]))
    rw [E_len] at h1
    simp only [List.length_replicate, List.count_replicate] at h1
    have : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ 2 ^ (m + 1 + (if (1:ℕ) == 0 then m + 1 else 0) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by simp)
    omega

noncomputable def g : ℕ → ℕ
  | 0 => 1
  | k + 1 => Phi (Nat.nth isA247648 k)

lemma Phi_gt_one (k : ℕ) : 1 < Phi (Nat.nth isA247648 k) := by
  obtain ⟨b1, b2, b3⟩ := Q_to (Nat.nth_mem_of_infinite Qinf k)
  unfold Phi
  rw [val_T]
  have : 0 < val (rewrite (bits (Nat.nth isA247648 k))) := by
    have := val_ge b2; have : 0 < 2 ^ ((rewrite (bits (Nat.nth isA247648 k))).length - 1) :=
      by positivity
    omega
  have : 0 < 2 ^ (List.count 0 (rewrite (bits (Nat.nth isA247648 k)))) := by positivity
  nlinarith

lemma g_strictMono : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => exact Phi_gt_one 0
  | succ k =>
    show Phi (Nat.nth isA247648 k) < Phi (Nat.nth isA247648 (k + 1))
    obtain ⟨b1, b2, b3⟩ := Q_to (Nat.nth_mem_of_infinite Qinf k)
    obtain ⟨c1, c2, c3⟩ := Q_to (Nat.nth_mem_of_infinite Qinf (k + 1))
    have hlt := Nat.nth_strictMono Qinf (Nat.lt_succ_self k)
    rw [← b3, ← c3] at hlt
    exact mono b1 c1 b2 c2 hlt

lemma g_maps (k : ℕ) : isA353654 (g k) := by
  cases k with
  | zero => exact (P_of (l := []) (by intro d hd; simp at hd) (Or.inl rfl)).1
  | succ k =>
    obtain ⟨b1, b2, b3⟩ := Q_to (Nat.nth_mem_of_infinite Qinf k)
    exact (P_of b1 (Or.inr b2)).1

lemma Pinf : (Set.ofPred isA353654).Infinite :=
  Set.infinite_of_injective_forall_mem g_strictMono.injective g_maps

lemma g_surj {x : ℕ} (hx : isA353654 x) : ∃ k, g k = x := by
  obtain ⟨h1, h2, h3⟩ := P_to hx
  rcases h2 with h2 | h2
  · refine ⟨0, ?_⟩
    rw [← h3, h2]
    rfl
  · set l := bits (A025480 (x - 1))
    obtain ⟨q1, q2⟩ := Q_of h1 h2
    obtain ⟨k, hk⟩ := Nat.subset_range_nth (show val (E l) ∈ Set.ofPred isA247648 from q1)
    refine ⟨k + 1, ?_⟩
    show Phi (Nat.nth isA247648 k) = x
    rw [hk]
    unfold Phi
    rw [q2, h3]

lemma g_eq_nth (n : ℕ) : g n = Nat.nth isA353654 n := by
  have hS : ∀ m : ℕ, m ∈ {n : ℕ | ∀ hf : Set.Finite (Set.ofPred isA353654), n < hf.toFinset.card} :=
    fun m hf => absurd hf Pinf
  refine Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn g ?_ ?_ ?_ (hS n)
  · intro x hx
    obtain ⟨k, hk⟩ := g_surj hx
    exact ⟨k, hS k, hk⟩
  · intro k _
    exact g_maps k
  · intro a _ b _ hab
    exact g_strictMono hab

end A358654Aux

open OMA.S_oeis_a358654 in
theorem OMA.solution : type_of% @OMA.S_oeis_a358654.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a A247648
  rw [← A358654Aux.g_eq_nth]
  show rewriteNat (Nat.nth isA247648 (m + 1 - 1)) =
    A025480 (A358654Aux.Phi (Nat.nth isA247648 m) - 1)
  simp only [Nat.add_sub_cancel]
  obtain ⟨b1, b2, b3⟩ := A358654Aux.Q_to (Nat.nth_mem_of_infinite A358654Aux.Qinf m)
  unfold A358654Aux.Phi
  rw [(A358654Aux.P_of b1 (Or.inr b2)).2]
  rfl

-- The statement statements/oeis-a358654.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
