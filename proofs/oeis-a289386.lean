import OMAStatements.S_oeis_a289386
open Finset Nat List

namespace OMA.S_oeis_a289386_Proof

open OMA.S_oeis_a289386

private def decode : List ℕ → List Bool
  | [] => []
  | [a] => replicate a true
  | [a, b] => replicate a true ++ replicate b false
  | a :: b :: c :: rest =>
      replicate a true ++ replicate (b + 1) false ++ [true] ++ decode (c :: rest)

private lemma decode_length :
    ∀ v : List ℕ, 2 ∣ v.length → v ≠ [] → (decode v).length = v.sum + v.length - 2
  | [], _, hne => absurd rfl hne
  | [_], hev, _ => by simp at hev
  | [a, b], _, _ => by simp [decode]
  | a :: b :: c :: rest, hev, _ => by
    have hrest_ev : 2 ∣ (c :: rest).length := by
      simp only [length_cons] at hev ⊢
      omega
    have ih := decode_length (c :: rest) hrest_ev (cons_ne_nil c rest)
    have hlen : 1 ≤ rest.length := by
      rcases rest with _ | ⟨d, rest'⟩
      · simp at hrest_ev
      · simp
    simp only [decode, length_append, length_replicate, length_cons,
      List.length_nil, List.sum_cons] at ih ⊢
    omega

private lemma roundPos_replicate_true :
    ∀ a : ℕ, roundPos (replicate a true) = replicate a false
  | 0 => rfl
  | a + 1 => by
    simp only [replicate_succ, roundPos, roundPos_replicate_true a]
    rw [← replicate_succ', replicate_succ]

private lemma roundPos_replicate_true_append_false (a : ℕ) (u : List Bool) :
    roundPos (replicate a true ++ false :: u) =
      u.map Bool.not ++ [true] ++ replicate a false := by
  induction a with
  | zero => simp [roundPos]
  | succ a ih =>
    simp only [replicate_succ, cons_append, roundPos, ih, append_assoc,
      nil_append]
    congr 1
    rw [← replicate_succ', replicate_succ]

private lemma roundPos_replicate_true_append_false_rep (a b : ℕ) :
    roundPos (replicate a true ++ replicate b false) =
      replicate b true ++ replicate a false := by
  cases b with
  | zero => simp [roundPos_replicate_true]
  | succ b =>
    rw [replicate_succ, roundPos_replicate_true_append_false, map_replicate]
    simp only [Bool.not_false]
    rw [← replicate_succ']

private lemma decode_step_aux :
    ∀ rest : List ℕ, 2 ∣ rest.length → rest ≠ [] → ∀ b a : ℕ,
      replicate b true ++ [false] ++ (decode rest).map Bool.not ++ [true] ++
        replicate a false = decode (b :: rest ++ [a])
  | [], _, hne, _, _ => absurd rfl hne
  | [_], hev, _, _, _ => by simp at hev
  | [c, d], _, _, b, a => by
    simp only [decode, map_append, map_replicate, Bool.not_true, Bool.not_false,
      cons_append, nil_append, append_assoc]
    congr 1
    rw [replicate_succ, cons_append]
    congr 2
    rw [← singleton_append, ← append_assoc, ← replicate_succ',
      replicate_succ, cons_append]
  | c :: d :: e :: rest', hev, _, b, a => by
    have hrest_ev : 2 ∣ (e :: rest').length := by
      simp only [length_cons] at hev ⊢
      omega
    have ih := decode_step_aux (e :: rest') hrest_ev (cons_ne_nil e rest') d a
    simp only [decode, List.map_append, List.map_replicate, List.map_cons,
      Bool.not_true, Bool.not_false, cons_append, nil_append,
      append_assoc] at ih ⊢
    rw [← ih]
    simp only [replicate_succ, cons_append]

private lemma roundPos_decode :
    ∀ v : List ℕ, 2 ∣ v.length → v ≠ [] → roundPos (decode v) = decode (v.rotate 1)
  | [], _, hne => absurd rfl hne
  | [_], hev, _ => by simp at hev
  | [a, b], _, _ => by
    simp only [decode, rotate_cons_succ, rotate_zero]
    exact roundPos_replicate_true_append_false_rep a b
  | a :: b :: c :: rest, hev, _ => by
    have hrest_ev : 2 ∣ (c :: rest).length := by
      simp only [length_cons] at hev ⊢
      omega
    rw [decode, replicate_succ, append_assoc, append_assoc, cons_append,
      roundPos_replicate_true_append_false]
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      Bool.not_false, Bool.not_true, append_assoc]
    have h := decode_step_aux (c :: rest) hrest_ev (cons_ne_nil c rest) b a
    simpa only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
      append_assoc] using h

private lemma roundPos_iterate_decode (v : List ℕ) (hev : 2 ∣ v.length) (hne : v ≠ []) (t : ℕ) :
    roundPos^[t] (decode v) = decode (v.rotate t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, roundPos_decode]
    · rw [rotate_rotate]
    · simpa using hev
    · simpa using hne

private lemma replicate_append_eq {b : Bool} {a₁ a₂ : ℕ} {u₁ u₂ : List Bool}
    (h1 : u₁.head? ≠ some b) (h2 : u₂.head? ≠ some b)
    (heq : replicate a₁ b ++ u₁ = replicate a₂ b ++ u₂) :
    a₁ = a₂ ∧ u₁ = u₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => simpa using heq
    | succ a₂ =>
      simp only [replicate_zero, nil_append, replicate_succ, cons_append] at heq
      rw [heq] at h1
      exact absurd rfl h1
  | succ a₁ ih =>
    cases a₂ with
    | zero =>
      simp only [replicate_zero, nil_append, replicate_succ, cons_append] at heq
      rw [← heq] at h2
      exact absurd rfl h2
    | succ a₂ =>
      simp only [replicate_succ, cons_append, cons.injEq, true_and] at heq
      obtain ⟨rfl, rfl⟩ := ih heq
      exact ⟨rfl, rfl⟩

private lemma head?_replicate_false (b : ℕ) :
    (replicate b false).head? ≠ some true := by
  cases b <;> simp [replicate_succ]

private lemma head?_replicate_false_succ_append (b : ℕ) (u : List Bool) :
    (replicate (b + 1) false ++ u).head? ≠ some true := by
  simp [replicate_succ]

private lemma decode_injective :
    ∀ v₁ v₂ : List ℕ, 2 ∣ v₁.length → v₁ ≠ [] → 2 ∣ v₂.length → v₂ ≠ [] →
      decode v₁ = decode v₂ → v₁ = v₂
  | [], _, _, h1, _, _, _ => absurd rfl h1
  | [_], _, hev1, _, _, _, _ => by simp at hev1
  | _, [], _, _, _, h2, _ => absurd rfl h2
  | _, [_], _, _, hev2, _, _ => by simp at hev2
  | [a₁, b₁], [a₂, b₂], _, _, _, _, heq => by
    simp only [decode] at heq
    obtain ⟨rfl, htail⟩ := replicate_append_eq
      (head?_replicate_false b₁) (head?_replicate_false b₂) heq
    have hlen : b₁ = b₂ := by
      have := congrArg length htail
      simpa using this
    rw [hlen]
  | [a₁, b₁], a₂ :: b₂ :: c₂ :: rest₂, _, _, _, _, heq => by
    simp only [decode, append_assoc] at heq
    obtain ⟨rfl, htail⟩ := replicate_append_eq
      (head?_replicate_false b₁) (head?_replicate_false_succ_append b₂ _) heq
    have hmem : true ∈ replicate b₁ false := by
      rw [htail]
      simp
    simp at hmem
  | a₁ :: b₁ :: c₁ :: rest₁, [a₂, b₂], _, _, _, _, heq => by
    simp only [decode, append_assoc] at heq
    obtain ⟨rfl, htail⟩ := replicate_append_eq
      (head?_replicate_false_succ_append b₁ _) (head?_replicate_false b₂) heq
    have hmem : true ∈ replicate b₂ false := by
      rw [← htail]
      simp
    simp at hmem
  | a₁ :: b₁ :: c₁ :: rest₁, a₂ :: b₂ :: c₂ :: rest₂, hev1, _, hev2, _, heq => by
    simp only [decode, append_assoc] at heq
    obtain ⟨rfl, htail1⟩ := replicate_append_eq
      (head?_replicate_false_succ_append b₁ _) (head?_replicate_false_succ_append b₂ _) heq
    obtain ⟨hb, htail2⟩ := replicate_append_eq (b := false)
      (by simp : ([true] ++ decode (c₁ :: rest₁)).head? ≠ some false)
      (by simp : ([true] ++ decode (c₂ :: rest₂)).head? ≠ some false) htail1
    have hb' : b₁ = b₂ := by omega
    subst hb'
    simp only [singleton_append, cons.injEq, true_and] at htail2
    have hrest1_ev : 2 ∣ (c₁ :: rest₁).length := by
      simp only [length_cons] at hev1 ⊢; omega
    have hrest2_ev : 2 ∣ (c₂ :: rest₂).length := by
      simp only [length_cons] at hev2 ⊢; omega
    have hrest_eq := decode_injective (c₁ :: rest₁) (c₂ :: rest₂)
      hrest1_ev (cons_ne_nil _ _) hrest2_ev (cons_ne_nil _ _) htail2
    rw [hrest_eq]

private lemma takeWhile_eq_replicate (p : Bool) (w : List Bool) :
    w.takeWhile (· == p) = replicate (w.takeWhile (· == p)).length p := by
  apply eq_replicate_iff.mpr
  refine ⟨rfl, fun x hx => ?_⟩
  have := mem_takeWhile_imp hx
  simpa using this

private lemma exists_decode (w : List Bool) :
    ∃ v : List ℕ, 2 ∣ v.length ∧ v ≠ [] ∧ decode v = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    let a := (w.takeWhile (· == true)).length
    let w₁ := w.dropWhile (· == true)
    have hw1 : w = replicate a true ++ w₁ := by
      have h := (takeWhile_append_dropWhile (p := (· == true)) (l := w)).symm
      rwa [takeWhile_eq_replicate] at h
    let b := (w₁.takeWhile (· == false)).length
    let w₂ := w₁.dropWhile (· == false)
    have hw2 : w₁ = replicate b false ++ w₂ := by
      have h := (takeWhile_append_dropWhile (p := (· == false)) (l := w₁)).symm
      rwa [takeWhile_eq_replicate] at h
    cases hw2_eq : w₂ with
    | nil =>
      refine ⟨[a, b], by simp, by simp, ?_⟩
      simp [decode, hw1, hw2, hw2_eq]
    | cons y w₃ =>
      have hy : y = true := by
        have hdrop := head?_dropWhile_not (p := (· == false)) (l := w₁)
        rw [show w₁.dropWhile (· == false) = y :: w₃ from hw2_eq] at hdrop
        simp only [head?_cons] at hdrop
        cases y <;> simp_all
      subst hy
      have hb_pos : 0 < b := by
        cases hw1_eq : w₁ with
        | nil =>
          have : w₂ = [] := by simp [w₂, hw1_eq]
          rw [hw2_eq] at this
          exact absurd this (cons_ne_nil _ _)
        | cons x xs =>
          have hx : x = false := by
            have hdrop := head?_dropWhile_not (p := (· == true)) (l := w)
            rw [show w.dropWhile (· == true) = x :: xs from hw1_eq] at hdrop
            simp only [head?_cons] at hdrop
            cases x <;> simp_all
          subst hx
          simp [b, hw1_eq]
      obtain ⟨b', hb'⟩ := exists_eq_succ_of_ne_zero hb_pos.ne'
      have hlen_lt : w₃.length < n := by
        rw [← hn, hw1, hw2, hw2_eq]
        simp only [length_append, length_replicate, length_cons]
        omega
      obtain ⟨rest, hrest_ev, hrest_ne, hrest_dec⟩ := ih w₃.length hlen_lt w₃ rfl
      rcases rest with _ | ⟨c, rest'⟩
      · exact absurd rfl hrest_ne
      · refine ⟨a :: b' :: c :: rest', ?_, by simp, ?_⟩
        · simp only [length_cons] at hrest_ev ⊢
          omega
        · simp only [decode, hrest_dec, hw1, hw2, hw2_eq, hb', append_assoc]
          rfl

private lemma restores_iff (k t : ℕ) (hk : 0 < k) :
    restores k t ↔ 2 * lcmUpto ((k + 1) / 2) ∣ t := by
  constructor
  · intro hrest
    have hdvd : ∀ m : ℕ, 1 ≤ m → m ≤ (k + 1) / 2 → 2 * m ∣ t := by
      intro m hm1 hm2
      let d := k - (2 * m - 2)
      have hd_pos : 0 < d := by omega
      let v : List ℕ := d :: replicate (2 * m - 1) 0
      have hv_len : v.length = 2 * m := by
        simp only [v, length_cons, length_replicate]
        omega
      have hv_ev : 2 ∣ v.length := by rw [hv_len]; exact dvd_mul_right 2 m
      have hv_ne : v ≠ [] := cons_ne_nil _ _
      have hdec_len : (decode v).length = k := by
        rw [decode_length v hv_ev hv_ne, hv_len]
        have hsum : v.sum = d := by simp [v]
        rw [hsum]
        omega
      have hfix : decode (v.rotate t) = decode v := by
        rw [← roundPos_iterate_decode v hv_ev hv_ne t]
        exact hrest (decode v) hdec_len
      have hrot : v.rotate t = v :=
        decode_injective (v.rotate t) v (by simpa using hv_ev) (by simp [hv_ne])
          hv_ev hv_ne hfix
      have hidx : (v.rotate t)[0]'(by rw [length_rotate, hv_len]; omega) =
          v[0]'(by rw [hv_len]; omega) := by
        simp [hrot]
      rw [getElem_rotate] at hidx
      simp only [zero_add, hv_len] at hidx
      by_contra hndvd
      have hmod_ne : t % (2 * m) ≠ 0 := by
        intro h0
        exact hndvd (dvd_of_mod_eq_zero h0)
      have hmod_lt : t % (2 * m) < 2 * m := mod_lt t (by omega)
      have hget_zero : v[t % (2 * m)]'(by rw [hv_len]; exact hmod_lt) = 0 := by
        obtain ⟨j, hj⟩ := exists_eq_succ_of_ne_zero hmod_ne
        simp only [v, hj, getElem_cons_succ, getElem_replicate]
      rw [hget_zero] at hidx
      simp only [v, getElem_cons_zero] at hidx
      omega
    have h2 : 2 ∣ t := by simpa using hdvd 1 le_rfl (by omega)
    obtain ⟨s, rfl⟩ := h2
    apply mul_dvd_mul_left 2
    rw [lcmUpto]
    apply Finset.lcm_dvd
    intro m hm
    rw [mem_Icc] at hm
    have h2m : 2 * m ∣ 2 * s := hdvd m hm.1 hm.2
    exact (mul_dvd_mul_iff_left (by omega : 2 ≠ 0)).mp h2m
  · intro hdvd w hw
    obtain ⟨v, hv_ev, hv_ne, rfl⟩ := exists_decode w
    rw [roundPos_iterate_decode v hv_ev hv_ne t]
    obtain ⟨m, hm_len⟩ := hv_ev
    have hm_pos : 0 < m := by
      cases m with
      | zero =>
        have : v = [] := eq_nil_of_length_eq_zero (by simpa using hm_len)
        exact absurd this hv_ne
      | succ m => exact succ_pos m
    have hdec_len := decode_length v ⟨m, hm_len⟩ hv_ne
    rw [hw, hm_len] at hdec_len
    by_cases hm_le : m ≤ (k + 1) / 2
    · have hm_dvd : m ∣ lcmUpto ((k + 1) / 2) := by
        rw [lcmUpto]
        exact dvd_lcm (mem_Icc.mpr ⟨hm_pos, hm_le⟩)
      have hv_dvd : v.length ∣ t := by
        rw [hm_len]
        exact dvd_trans (mul_dvd_mul_left 2 hm_dvd) hdvd
      have hrot : v.rotate t = v := by
        rw [← rotate_mod, mod_eq_zero_of_dvd hv_dvd, rotate_zero]
      rw [hrot]
    · have hsum_zero : v.sum = 0 := by omega
      have hall_zero : ∀ x ∈ v, x = 0 := by
        intro x hx
        have hle : x ≤ v.sum := le_sum_of_mem hx
        omega
      have hv_rep : v = replicate v.length 0 := eq_replicate_iff.mpr ⟨rfl, hall_zero⟩
      rw [hv_rep, rotate_replicate]

private def multinom6 (m : ℕ) : ℕ := (6 * m).choose (3 * m) * (3 * m).choose m

private lemma multinom6_mul_fac (m : ℕ) :
    multinom6 m * (3 * m).factorial * (2 * m).factorial * m.factorial = (6 * m).factorial := by
  have h1 : (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial = (6 * m).factorial := by
    have := choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m by omega)
    simpa [show 6 * m - 3 * m = 3 * m by omega] using this
  have h2 : (3 * m).choose m * m.factorial * (2 * m).factorial = (3 * m).factorial := by
    have := choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    simpa [show 3 * m - m = 2 * m by omega] using this
  calc multinom6 m * (3 * m).factorial * (2 * m).factorial * m.factorial
      = (6 * m).choose (3 * m) * (3 * m).factorial *
          ((3 * m).choose m * m.factorial * (2 * m).factorial) := by
        simp only [multinom6]; ring
    _ = (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial := by rw [h2]
    _ = (6 * m).factorial := h1

private lemma multinom6_le (m : ℕ) : multinom6 m ≤ 432 ^ m := by
  have h1 : (6 * m).choose (3 * m) ≤ 2 ^ (6 * m) := by
    calc (6 * m).choose (3 * m)
        ≤ ∑ k ∈ range (6 * m + 1), (6 * m).choose k :=
          Finset.single_le_sum (f := fun k => (6 * m).choose k)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (6 * m) := sum_range_choose (6 * m)
  have h2 : (3 * m).choose m * 2 ^ (2 * m) ≤ 3 ^ (3 * m) := by
    have hsub : 3 * m - m = 2 * m := by omega
    calc (3 * m).choose m * 2 ^ (2 * m)
        = 1 ^ m * 2 ^ (3 * m - m) * (3 * m).choose m := by rw [hsub, one_pow, one_mul, mul_comm]
      _ ≤ ∑ k ∈ range (3 * m + 1), 1 ^ k * 2 ^ (3 * m - k) * (3 * m).choose k :=
          Finset.single_le_sum (f := fun k => 1 ^ k * 2 ^ (3 * m - k) * (3 * m).choose k)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = (1 + 2) ^ (3 * m) := (add_pow 1 2 (3 * m)).symm
      _ = 3 ^ (3 * m) := by norm_num
  have hmul : multinom6 m * 4 ^ m ≤ 432 ^ m * 4 ^ m := by
    calc multinom6 m * 4 ^ m
        = (6 * m).choose (3 * m) * ((3 * m).choose m * 2 ^ (2 * m)) := by
          simp only [multinom6, show 4 ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
          ring
      _ ≤ 2 ^ (6 * m) * 3 ^ (3 * m) := Nat.mul_le_mul h1 h2
      _ = 432 ^ m * 4 ^ m := by
          rw [show 2 ^ (6 * m) = (2 ^ 6) ^ m by rw [← pow_mul],
            show 3 ^ (3 * m) = (3 ^ 3) ^ m by rw [← pow_mul],
            ← mul_pow, ← mul_pow]
          norm_num
  exact le_of_mul_le_mul_right hmul (by positivity)

private lemma div_add_div_le_add_div (a b d : ℕ) : a / d + b / d ≤ (a + b) / d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  · rw [le_div_iff_mul_le hd, add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)

private lemma div6_ineq_nonneg (m d : ℕ) :
    3 * m / d + 2 * m / d + m / d ≤ 6 * m / d := by
  calc 3 * m / d + 2 * m / d + m / d
      ≤ (3 * m + 2 * m) / d + m / d := Nat.add_le_add_right (div_add_div_le_add_div _ _ _) _
    _ ≤ (3 * m + 2 * m + m) / d := div_add_div_le_add_div _ _ _
    _ = 6 * m / d := by ring_nf

private lemma div6_ineq_ge_one (m d : ℕ) (h1 : m < d) (h2 : d ≤ 6 * m) :
    3 * m / d + 2 * m / d + m / d + 1 ≤ 6 * m / d := by
  have hd_pos : 0 < d := by omega
  have hm0 : m / d = 0 := div_eq_of_lt h1
  rw [hm0, add_zero]
  have hq_ge : 1 ≤ 6 * m / d := (le_div_iff_mul_le hd_pos).mpr (by omega)
  have hq_lt : 6 * m / d < 6 := (div_lt_iff_lt_mul hd_pos).mpr (by omega)
  have hq_mul : (6 * m / d) * d ≤ 6 * m := div_mul_le_self (6 * m) d
  have hq_succ : 6 * m < (6 * m / d + 1) * d := by
    have := lt_mul_div_succ (6 * m) hd_pos
    linarith
  set q := 6 * m / d
  have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq_cases with hq | hq | hq | hq | hq
  · have h3 : 3 * m / d = 0 := div_eq_of_lt (by nlinarith)
    have h2' : 2 * m / d = 0 := div_eq_of_lt (by nlinarith)
    omega
  · have h3 : 3 * m / d ≤ 1 := le_of_lt_succ ((div_lt_iff_lt_mul hd_pos).mpr (by nlinarith))
    have h2' : 2 * m / d = 0 := div_eq_of_lt (by nlinarith)
    omega
  · have h3 : 3 * m / d ≤ 1 := le_of_lt_succ ((div_lt_iff_lt_mul hd_pos).mpr (by nlinarith))
    have h2' : 2 * m / d ≤ 1 := le_of_lt_succ ((div_lt_iff_lt_mul hd_pos).mpr (by nlinarith))
    omega
  · have h3 : 3 * m / d ≤ 2 := le_of_lt_succ ((div_lt_iff_lt_mul hd_pos).mpr (by nlinarith))
    have h2' : 2 * m / d ≤ 1 := le_of_lt_succ ((div_lt_iff_lt_mul hd_pos).mpr (by nlinarith))
    omega
  · have h3 : 3 * m / d ≤ 2 := le_of_lt_succ ((div_lt_iff_lt_mul hd_pos).mpr (by nlinarith))
    have h2' : 2 * m / d ≤ 1 := le_of_lt_succ ((div_lt_iff_lt_mul hd_pos).mpr (by nlinarith))
    omega

private lemma lcmUpto_six_mul_dvd (m : ℕ) (hm : 0 < m) :
    Nat.lcmUpto (6 * m) ∣ multinom6 m * Nat.lcmUpto m := by
  have hM_ne : multinom6 m ≠ 0 := by
    have h := multinom6_mul_fac m
    intro h0
    rw [h0, zero_mul, zero_mul, zero_mul] at h
    exact factorial_ne_zero (6 * m) h.symm
  rw [← factorization_prime_le_iff_dvd (lcmUpto_ne_zero _)
      (mul_ne_zero hM_ne (lcmUpto_ne_zero _))]
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_mul hM_ne (Nat.lcmUpto_ne_zero _), Finsupp.add_apply,
    factorization_lcmUpto (6 * m) hp, factorization_lcmUpto m hp]
  have hfac_eq : (multinom6 m).factorization p +
      ((3 * m).factorial).factorization p +
      ((2 * m).factorial).factorization p +
      (m.factorial).factorization p = ((6 * m).factorial).factorization p := by
    have h := congrArg (fun n => n.factorization p) (multinom6_mul_fac m)
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hM_ne (Nat.factorial_ne_zero _))
          (factorial_ne_zero _)) (factorial_ne_zero _),
      Nat.factorization_mul (mul_ne_zero hM_ne (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      Nat.factorization_mul hM_ne (Nat.factorial_ne_zero _)] at h
    simpa only [Finsupp.add_apply] using h
  let b := log p (6 * m) + 1
  have hb6 : log p (6 * m) < b := lt_succ_self _
  have hb3 : log p (3 * m) < b :=
    lt_of_le_of_lt (log_mono_right (by omega)) hb6
  have hb2 : log p (2 * m) < b :=
    lt_of_le_of_lt (log_mono_right (by omega)) hb6
  have hb1 : log p m < b :=
    lt_of_le_of_lt (log_mono_right (by omega)) hb6
  simp only [factorization_def _ hp] at hfac_eq
  rw [padicValNat_factorial hb6, padicValNat_factorial hb3,
    padicValNat_factorial hb2, padicValNat_factorial hb1] at hfac_eq
  rw [factorization_def _ hp]
  have hsum_ge : ∑ i ∈ Finset.Ico 1 b,
      (6 * m / p ^ i - (3 * m / p ^ i + 2 * m / p ^ i + m / p ^ i)) ≤
      padicValNat p (multinom6 m) := by
    have hadd : ∑ i ∈ Finset.Ico 1 b,
        (6 * m / p ^ i - (3 * m / p ^ i + 2 * m / p ^ i + m / p ^ i)) +
        (∑ i ∈ Finset.Ico 1 b, 3 * m / p ^ i +
         ∑ i ∈ Finset.Ico 1 b, 2 * m / p ^ i +
         ∑ i ∈ Finset.Ico 1 b, m / p ^ i) =
        ∑ i ∈ Finset.Ico 1 b, 6 * m / p ^ i := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have := div6_ineq_nonneg m (p ^ i)
      omega
    omega
  have hsub : Finset.Ioc (log p m) (log p (6 * m)) ⊆ Finset.Ico 1 b := by
    intro i hi
    rw [mem_Ioc] at hi
    rw [mem_Ico]
    exact ⟨by omega, by omega⟩
  have hcard : log p (6 * m) - log p m ≤
      ∑ i ∈ Finset.Ioc (log p m) (log p (6 * m)),
        (6 * m / p ^ i - (3 * m / p ^ i + 2 * m / p ^ i + m / p ^ i)) := by
    calc log p (6 * m) - log p m
        = ∑ _i ∈ Finset.Ioc (log p m) (log p (6 * m)), 1 := by simp
      _ ≤ ∑ i ∈ Finset.Ioc (log p m) (log p (6 * m)),
            (6 * m / p ^ i - (3 * m / p ^ i + 2 * m / p ^ i + m / p ^ i)) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [mem_Ioc] at hi
          have h1 : m < p ^ i := by
            by_contra hle
            exact absurd (Nat.le_log_of_pow_le hp.one_lt (Nat.le_of_not_lt hle)) (not_le.mpr hi.1)
          have h2 : p ^ i ≤ 6 * m := pow_le_of_le_log (by omega) hi.2
          have := div6_ineq_ge_one m (p ^ i) h1 h2
          omega
  have hmono : ∑ i ∈ Finset.Ioc (log p m) (log p (6 * m)),
        (6 * m / p ^ i - (3 * m / p ^ i + 2 * m / p ^ i + m / p ^ i)) ≤
      ∑ i ∈ Finset.Ico 1 b,
        (6 * m / p ^ i - (3 * m / p ^ i + 2 * m / p ^ i + m / p ^ i)) :=
    sum_le_sum_of_subset hsub
  omega

private lemma two_mul_lcmUpto_six_pow_lt (r : ℕ) :
    2 * lcmUpto (6 ^ r) < 4 ^ (6 ^ r) := by
  induction r with
  | zero =>
    simp [lcmUpto]
  | succ r ih =>
    have hpos : 0 < 6 ^ r := by positivity
    have hdvd := lcmUpto_six_mul_dvd (6 ^ r) hpos
    have hM_pos : 0 < multinom6 (6 ^ r) := pos_of_ne_zero fun hz => by
      have h := multinom6_mul_fac (6 ^ r)
      rw [hz, zero_mul, zero_mul, zero_mul] at h
      exact factorial_ne_zero _ h.symm
    have hle : lcmUpto (6 * 6 ^ r) ≤ multinom6 (6 ^ r) * lcmUpto (6 ^ r) :=
      le_of_dvd (mul_pos hM_pos (lcmUpto_pos _)) hdvd
    calc 2 * lcmUpto (6 ^ (r + 1))
        = 2 * Nat.lcmUpto (6 * 6 ^ r) := by rw [pow_succ']
      _ ≤ 2 * (multinom6 (6 ^ r) * lcmUpto (6 ^ r)) := mul_le_mul_left 2 hle
      _ = multinom6 (6 ^ r) * (2 * lcmUpto (6 ^ r)) := by ring
      _ ≤ 432 ^ (6 ^ r) * (2 * lcmUpto (6 ^ r)) :=
          mul_le_mul_right _ (multinom6_le (6 ^ r))
      _ < 432 ^ (6 ^ r) * 4 ^ (6 ^ r) :=
          mul_lt_mul_of_pos_left ih (by positivity)
      _ = 1728 ^ (6 ^ r) := by rw [← mul_pow]; norm_num
      _ ≤ 4096 ^ (6 ^ r) := Nat.pow_le_pow_left (by norm_num) _
      _ = 4 ^ (6 ^ (r + 1)) := by
          rw [pow_succ', pow_mul]
          norm_num

theorem main_proof : type_of% @OMA.S_oeis_a289386.main := by
  refine ⟨restores_iff, ?_⟩
  intro M
  refine ⟨2 * 6 ^ M, ?_, 2 * lcmUpto (6 ^ M), ?_, ?_, ?_⟩
  · have hM : M < 6 ^ M := Nat.lt_pow_self (by norm_num)
    omega
  · exact mul_pos (by norm_num) (lcmUpto_pos _)
  · calc 2 * lcmUpto (6 ^ M)
        < 4 ^ (6 ^ M) := two_mul_lcmUpto_six_pow_lt M
      _ = 2 ^ (2 * 6 ^ M) := by rw [pow_mul]; norm_num
  · rw [restores_iff (2 * 6 ^ M) (2 * lcmUpto (6 ^ M)) (by positivity)]
    have hdiv : (2 * 6 ^ M + 1) / 2 = 6 ^ M := by omega
    rw [hdiv]

end OMA.S_oeis_a289386_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a289386.main :=
  OMA.S_oeis_a289386_Proof.main_proof
