import OMAStatements.S_oeis_a306517

open OMA.S_oeis_a306517

namespace OMA.P_oeis_a306517

/-- Every entry of `l` is a binary digit (`0` or `1`). -/
private def Bits (l : List ℕ) : Prop :=
  ∀ d ∈ l, d < 2

/-- Value of an MSB-first binary digit list. -/
private def val (l : List ℕ) : ℕ :=
  Nat.ofDigits 2 l.reverse

private def pad10 (s : List ℕ) : List ℕ :=
  [1, 0] ++ s ++ [0, 0]

private def pad11 (s : List ℕ) : List ℕ :=
  [1, 1] ++ s ++ [0, 1]

private def wrap10 (m : ℕ) (s : List ℕ) : List ℕ :=
  List.replicate m 1 ++ s ++ List.replicate m 0

private def wrap11 (m : ℕ) (s : List ℕ) : List ℕ :=
  List.replicate m 0 ++ s ++ List.replicate m 1

private lemma bits_append {l₁ l₂ : List ℕ} (h₁ : Bits l₁) (h₂ : Bits l₂) : Bits (l₁ ++ l₂) := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact h₁ d h
  · exact h₂ d h

private lemma bits_append_left {l₁ l₂ : List ℕ} (h : Bits (l₁ ++ l₂)) : Bits l₁ :=
  fun d hd => h d (List.mem_append_left l₂ hd)

private lemma bits_append_right {l₁ l₂ : List ℕ} (h : Bits (l₁ ++ l₂)) : Bits l₂ :=
  fun d hd => h d (List.mem_append_right l₁ hd)

private lemma bits_cons {d : ℕ} {l : List ℕ} (hd : d < 2) (hl : Bits l) : Bits (d :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact hd
  · exact hl x h

private lemma bits_reverse {l : List ℕ} (h : Bits l) : Bits l.reverse :=
  fun d hd => h d (List.mem_reverse.mp hd)

private lemma bits_replicate (m d : ℕ) (hd : d < 2) : Bits (List.replicate m d) := by
  intro x hx
  rw [List.mem_replicate] at hx
  exact hx.2 ▸ hd

private lemma bits_pad10 {s : List ℕ} (hs : Bits s) : Bits (pad10 s) := by
  unfold pad10
  refine bits_append (bits_append ?_ hs) ?_ <;> intro d hd <;> simp at hd <;> omega

private lemma bits_pad11 {s : List ℕ} (hs : Bits s) : Bits (pad11 s) := by
  unfold pad11
  refine bits_append (bits_append ?_ hs) ?_ <;> intro d hd <;> simp at hd <;> omega

private lemma bits_wrap10 (m : ℕ) {s : List ℕ} (hs : Bits s) : Bits (wrap10 m s) :=
  bits_append (bits_append (bits_replicate m 1 (by omega)) hs) (bits_replicate m 0 (by omega))

private lemma bits_wrap11 (m : ℕ) {s : List ℕ} (hs : Bits s) : Bits (wrap11 m s) :=
  bits_append (bits_append (bits_replicate m 0 (by omega)) hs) (bits_replicate m 1 (by omega))

private lemma bits_digits_reverse (n : ℕ) : Bits (Nat.digits 2 n).reverse := by
  intro d hd
  exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)

private lemma val_nil : val [] = 0 := by
  simp [val]

private lemma val_append (l₁ l₂ : List ℕ) :
    val (l₁ ++ l₂) = val l₁ * 2 ^ l₂.length + val l₂ := by
  unfold val
  rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse]
  ring

private lemma val_cons (d : ℕ) (l : List ℕ) :
    val (d :: l) = d * 2 ^ l.length + val l := by
  have h := val_append [d] l
  simpa [val] using h

private lemma val_concat (l : List ℕ) (d : ℕ) :
    val (l ++ [d]) = 2 * val l + d := by
  have h := val_append l [d]
  simpa [val, mul_comm] using h

private lemma val_cons_concat (a : ℕ) (l : List ℕ) (b : ℕ) :
    val (a :: l ++ [b]) = a * 2 ^ (l.length + 1) + 2 * val l + b := by
  rw [val_concat, val_cons]; ring

private lemma val_cons_concat_rev (a : ℕ) (l : List ℕ) (b : ℕ) :
    val (a :: l ++ [b]).reverse = b * 2 ^ (l.length + 1) + 2 * val l.reverse + a := by
  have hr : (a :: l ++ [b]).reverse = b :: l.reverse ++ [a] := by simp
  rw [hr, val_cons_concat, List.length_reverse]

private lemma bits_cons_concat {a b : ℕ} {l : List ℕ} (ha : a < 2) (hl : Bits l) (hb : b < 2) :
    Bits (a :: l ++ [b]) :=
  bits_append (bits_cons ha hl) (by intro d hd; simp at hd; omega)

private lemma val_lt {l : List ℕ} (h : Bits l) : val l < 2 ^ l.length := by
  unfold val
  have hrev : ∀ d ∈ l.reverse, d < 2 := fun d hd => h d (List.mem_reverse.mp hd)
  simpa [List.length_reverse] using Nat.ofDigits_lt_base_pow_length (b := 2) (by norm_num) hrev

private lemma val_digits_reverse (n : ℕ) : val (Nat.digits 2 n).reverse = n := by
  unfold val
  rw [List.reverse_reverse, Nat.ofDigits_digits]

private lemma digits_val_of_head_one {l : List ℕ} (hl : Bits l) (hne : l ≠ [])
    (hhead : l.head hne = 1) : (Nat.digits 2 (val l)).reverse = l := by
  have hrev_ne : l.reverse ≠ [] := by simpa using hne
  have hlast : l.reverse.getLast hrev_ne ≠ 0 := by
    rw [List.getLast_reverse]
    omega
  have hd : Nat.digits 2 (val l) = l.reverse := by
    unfold val
    exact Nat.digits_ofDigits 2 (by norm_num) l.reverse
      (fun d hd => hl d (List.mem_reverse.mp hd)) (fun _ => hlast)
  rw [hd, List.reverse_reverse]

private lemma rev2_val_of_head_one {l : List ℕ} (hl : Bits l) (hne : l ≠ [])
    (hhead : l.head hne = 1) : rev2 (val l) = val l.reverse := by
  unfold rev2
  rw [digits_val_of_head_one hl hne hhead]
  unfold val
  rw [List.reverse_reverse]

private lemma digits_val_pad10 {s : List ℕ} (hs : Bits s) :
    (Nat.digits 2 (val (pad10 s))).reverse = pad10 s :=
  digits_val_of_head_one (bits_pad10 hs) (by simp [pad10]) (by simp [pad10])

private lemma digits_val_pad11 {s : List ℕ} (hs : Bits s) :
    (Nat.digits 2 (val (pad11 s))).reverse = pad11 s :=
  digits_val_of_head_one (bits_pad11 hs) (by simp [pad11]) (by simp [pad11])

private lemma rev2_val_pad10 {s : List ℕ} (hs : Bits s) :
    rev2 (val (pad10 s)) = val (pad10 s).reverse :=
  rev2_val_of_head_one (bits_pad10 hs) (by simp [pad10]) (by simp [pad10])

private lemma rev2_val_pad11 {s : List ℕ} (hs : Bits s) :
    rev2 (val (pad11 s)) = val (pad11 s).reverse :=
  rev2_val_of_head_one (bits_pad11 hs) (by simp [pad11]) (by simp [pad11])

private lemma val_pad10 (s : List ℕ) :
    val (pad10 s) = 2 ^ (s.length + 3) + 4 * val s := by
  unfold pad10
  rw [val_append, val_append]
  have h10 : val [1, 0] = 2 := by simp [val, Nat.ofDigits]
  have h00 : val [0, 0] = 0 := by simp [val, Nat.ofDigits]
  simp only [h10, h00, List.length_cons, List.length_nil, pow_add]
  ring

private lemma val_pad10_rev (s : List ℕ) :
    val (pad10 s).reverse = 1 + 4 * val s.reverse := by
  have hr : (pad10 s).reverse = [0, 0] ++ s.reverse ++ [0, 1] := by
    simp [pad10, List.append_assoc]
  rw [hr, val_append, val_append]
  have h00 : val [0, 0] = 0 := by simp [val, Nat.ofDigits]
  have h01 : val [0, 1] = 1 := by simp [val, Nat.ofDigits]
  simp only [h00, h01, List.length_cons, List.length_nil]
  ring

private lemma val_pad11 (s : List ℕ) :
    val (pad11 s) = 3 * 2 ^ (s.length + 2) + 4 * val s + 1 := by
  unfold pad11
  rw [val_append, val_append]
  have h11 : val [1, 1] = 3 := by simp [val, Nat.ofDigits]
  have h01 : val [0, 1] = 1 := by simp [val, Nat.ofDigits]
  simp only [h11, h01, List.length_cons, List.length_nil, pow_add]
  ring

private lemma val_pad11_rev (s : List ℕ) :
    val (pad11 s).reverse = 2 ^ (s.length + 3) + 4 * val s.reverse + 3 := by
  have hr : (pad11 s).reverse = [1, 0] ++ s.reverse ++ [1, 1] := by
    simp [pad11, List.append_assoc]
  rw [hr, val_append, val_append]
  have h10 : val [1, 0] = 2 := by simp [val, Nat.ofDigits]
  have h11 : val [1, 1] = 3 := by simp [val, Nat.ofDigits]
  simp only [h10, h11, List.length_cons, List.length_nil, List.length_reverse, pow_add]
  ring

private lemma revAdd2_pad10_eq_pad11_iff {s u : List ℕ} (hs : Bits s)
    (hlen : u.length = s.length) :
    revAdd2 (val (pad10 s)) = val (pad11 u) ↔ val s + val s.reverse = 2 ^ s.length + val u := by
  unfold revAdd2
  rw [rev2_val_pad10 hs, val_pad10, val_pad10_rev, val_pad11, hlen]
  have hpow1 : 2 ^ (s.length + 3) = 8 * 2 ^ s.length := by ring
  have hpow2 : 2 ^ (s.length + 2) = 4 * 2 ^ s.length := by ring
  rw [hpow1, hpow2]
  omega

private lemma revAdd2_pad11_eq_pad10_iff {u v : List ℕ} (hu : Bits u)
    (hlen : v.length = u.length + 1) :
    revAdd2 (val (pad11 u)) = val (pad10 v) ↔
      2 ^ u.length + 1 + val u + val u.reverse = val v := by
  unfold revAdd2
  rw [rev2_val_pad11 hu, val_pad11, val_pad11_rev, val_pad10, hlen]
  have hpow1 : 2 ^ (u.length + 2) = 4 * 2 ^ u.length := by ring
  have hpow2 : 2 ^ (u.length + 3) = 8 * 2 ^ u.length := by ring
  have hpow3 : 2 ^ (u.length + 1 + 3) = 16 * 2 ^ u.length := by ring
  rw [hpow1, hpow2, hpow3]
  omega

private lemma val_wrap10_step (s : List ℕ) :
    val (1 :: s ++ [0]) = 2 ^ (s.length + 1) + 2 * val s := by
  rw [val_cons_concat]; ring

private lemma val_wrap10_step_rev (s : List ℕ) :
    val (1 :: s ++ [0]).reverse = 2 * val s.reverse + 1 := by
  rw [val_cons_concat_rev]; ring

private lemma val_wrap11_step (u : List ℕ) :
    val (0 :: u ++ [1]) = 2 * val u + 1 := by
  rw [val_cons_concat]; ring

private lemma val_wrap11_step_rev (u : List ℕ) :
    val (0 :: u ++ [1]).reverse = 2 ^ (u.length + 1) + 2 * val u.reverse := by
  rw [val_cons_concat_rev]; ring

private lemma lift_pad10_to_pad11 {s u : List ℕ} (hs : Bits s) (hlen : u.length = s.length) :
    revAdd2 (val (pad10 (1 :: s ++ [0]))) = val (pad11 (0 :: u ++ [1])) ↔
      revAdd2 (val (pad10 s)) = val (pad11 u) := by
  have hs' : Bits (1 :: s ++ [0]) := bits_cons_concat (by omega) hs (by omega)
  have hlen' : (0 :: u ++ [1]).length = (1 :: s ++ [0]).length := by simp [hlen]
  rw [revAdd2_pad10_eq_pad11_iff hs' hlen', revAdd2_pad10_eq_pad11_iff hs hlen,
    val_wrap10_step, val_wrap10_step_rev, val_wrap11_step]
  have hpow : 2 ^ (1 :: s ++ [0]).length = 4 * 2 ^ s.length := by simp [pow_add]; ring
  have hpow1 : 2 ^ (s.length + 1) = 2 * 2 ^ s.length := by ring
  rw [hpow, hpow1]
  omega

private lemma lift_pad11_to_pad10 {u v : List ℕ} (hu : Bits u)
    (hlen : v.length = u.length + 1) :
    revAdd2 (val (pad11 (0 :: u ++ [1]))) = val (pad10 (1 :: v ++ [0])) ↔
      revAdd2 (val (pad11 u)) = val (pad10 v) := by
  have hu' : Bits (0 :: u ++ [1]) := bits_cons_concat (by omega) hu (by omega)
  have hlen' : (1 :: v ++ [0]).length = (0 :: u ++ [1]).length + 1 := by simp [hlen]
  rw [revAdd2_pad11_eq_pad10_iff hu' hlen', revAdd2_pad11_eq_pad10_iff hu hlen,
    val_wrap11_step, val_wrap11_step_rev, val_wrap10_step]
  have hpow : 2 ^ (0 :: u ++ [1]).length = 4 * 2 ^ u.length := by simp [pow_add]; ring
  have hpow1 : 2 ^ (u.length + 1) = 2 * 2 ^ u.length := by ring
  have hpow2 : 2 ^ (v.length + 1) = 4 * 2 ^ u.length := by rw [hlen]; ring
  rw [hpow, hpow1, hpow2]
  omega

private lemma wrap10_succ (m : ℕ) (s : List ℕ) :
    wrap10 (m + 1) s = 1 :: wrap10 m s ++ [0] := by
  unfold wrap10
  rw [List.replicate_succ, List.replicate_succ']
  simp [List.append_assoc]

private lemma wrap11_succ (m : ℕ) (s : List ℕ) :
    wrap11 (m + 1) s = 0 :: wrap11 m s ++ [1] := by
  unfold wrap11
  rw [List.replicate_succ, List.replicate_succ']
  simp [List.append_assoc]

private lemma not_isPal2_pad10 {s : List ℕ} (hs : Bits s) : ¬ IsPal2 (val (pad10 s)) := by
  unfold IsPal2
  intro h
  have hd : (Nat.digits 2 (val (pad10 s))).reverse = pad10 s := digits_val_pad10 hs
  have hrev : (pad10 s).reverse = pad10 s :=
    calc (pad10 s).reverse = (Nat.digits 2 (val (pad10 s))).reverse.reverse := by rw [hd]
      _ = Nat.digits 2 (val (pad10 s)) := List.reverse_reverse _
      _ = (Nat.digits 2 (val (pad10 s))).reverse := h.symm
      _ = pad10 s := hd
  have h2 := congrArg List.head? hrev
  simp [pad10] at h2

private lemma not_isPal2_pad11 {s : List ℕ} (hs : Bits s) : ¬ IsPal2 (val (pad11 s)) := by
  unfold IsPal2
  intro h
  have hd : (Nat.digits 2 (val (pad11 s))).reverse = pad11 s := digits_val_pad11 hs
  have hrev : (pad11 s).reverse = pad11 s :=
    calc (pad11 s).reverse = (Nat.digits 2 (val (pad11 s))).reverse.reverse := by rw [hd]
      _ = Nat.digits 2 (val (pad11 s)) := List.reverse_reverse _
      _ = (Nat.digits 2 (val (pad11 s))).reverse := h.symm
      _ = pad11 s := hd
  have h2 := congrArg (fun l => l.tail.head?) hrev
  simp [pad11] at h2

private lemma inFourCycle_of_base {sa sb sc sd : List ℕ}
    (hsa : Bits sa) (hsb : Bits sb) (hsc : Bits sc) (hsd : Bits sd)
    (hlb : sb.length = sa.length)
    (hlc : sc.length = sa.length + 1)
    (hld : sd.length = sa.length + 1)
    (h1 : revAdd2 (val (pad10 sa)) = val (pad11 sb))
    (h2 : revAdd2 (val (pad11 sb)) = val (pad10 sc))
    (h3 : revAdd2 (val (pad10 sc)) = val (pad11 sd))
    (h4 : revAdd2 (val (pad11 sd)) = val (pad10 (1 :: sa ++ [0]))) :
    InFourCycle (val (pad10 sa)) := by
  have hstep : ∀ m : ℕ,
      revAdd2 (val (pad10 (wrap10 m sa))) = val (pad11 (wrap11 m sb)) ∧
      revAdd2 (val (pad11 (wrap11 m sb))) = val (pad10 (wrap10 m sc)) ∧
      revAdd2 (val (pad10 (wrap10 m sc))) = val (pad11 (wrap11 m sd)) ∧
      revAdd2 (val (pad11 (wrap11 m sd))) = val (pad10 (wrap10 (m + 1) sa)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [wrap10, wrap11, h1, h2, h3, h4]
    | succ m ih =>
      rcases ih with ⟨ih1, ih2, ih3, ih4⟩
      have hlb_m : (wrap11 m sb).length = (wrap10 m sa).length := by
        simp [wrap10, wrap11, hlb]
      have hlc_m : (wrap10 m sc).length = (wrap11 m sb).length + 1 := by
        simp [wrap10, wrap11, hlb, hlc]; omega
      have hld_m : (wrap11 m sd).length = (wrap10 m sc).length := by
        simp [wrap10, wrap11, hlc, hld]
      have hla_m : (wrap10 (m + 1) sa).length = (wrap11 m sd).length + 1 := by
        simp [wrap10, wrap11, hld]; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [wrap10_succ, wrap11_succ, lift_pad10_to_pad11 (bits_wrap10 m hsa) hlb_m]
        exact ih1
      · rw [wrap11_succ, wrap10_succ, lift_pad11_to_pad10 (bits_wrap11 m hsb) hlc_m]
        exact ih2
      · rw [wrap10_succ, wrap11_succ, lift_pad10_to_pad11 (bits_wrap10 m hsc) hld_m]
        exact ih3
      · rw [wrap11_succ, wrap10_succ (m + 1), lift_pad11_to_pad10 (bits_wrap11 m hsd) hla_m]
        exact ih4
  have hiter : ∀ m : ℕ,
      revAdd2^[4 * m] (val (pad10 sa)) = val (pad10 (wrap10 m sa)) ∧
      revAdd2^[4 * m + 1] (val (pad10 sa)) = val (pad11 (wrap11 m sb)) ∧
      revAdd2^[4 * m + 2] (val (pad10 sa)) = val (pad10 (wrap10 m sc)) ∧
      revAdd2^[4 * m + 3] (val (pad10 sa)) = val (pad11 (wrap11 m sd)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [wrap10], ?_, ?_, ?_⟩
      · show revAdd2 (val (pad10 sa)) = _
        simp [wrap11, h1]
      · show revAdd2 (revAdd2 (val (pad10 sa))) = _
        simp [wrap10, h1, h2]
      · show revAdd2 (revAdd2 (revAdd2 (val (pad10 sa)))) = _
        simp [wrap11, h1, h2, h3]
    | succ m ih =>
      rcases ih with ⟨_, _, _, ih3⟩
      rcases hstep m with ⟨_, _, _, sm4⟩
      rcases hstep (m + 1) with ⟨t1, t2, t3, _⟩
      have h0 : revAdd2^[4 * (m + 1)] (val (pad10 sa)) = val (pad10 (wrap10 (m + 1) sa)) := by
        rw [show 4 * (m + 1) = (4 * m + 3) + 1 by omega, Function.iterate_succ_apply', ih3, sm4]
      refine ⟨h0, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', h0, t1]
      · rw [show 4 * (m + 1) + 2 = (4 * (m + 1) + 1) + 1 by omega,
          Function.iterate_succ_apply', Function.iterate_succ_apply', h0, t1, t2]
      · rw [show 4 * (m + 1) + 3 = (4 * (m + 1) + 2) + 1 by omega,
          Function.iterate_succ_apply',
          show 4 * (m + 1) + 2 = (4 * (m + 1) + 1) + 1 by omega,
          Function.iterate_succ_apply', Function.iterate_succ_apply', h0, t1, t2, t3]
  refine ⟨sa, sb, sc, sd, ?_, ?_⟩
  · intro t
    have ht : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
    have hmod : t % 4 < 4 := Nat.mod_lt t (by omega)
    rcases hiter (t / 4) with ⟨e0, e1, e2, e3⟩
    rw [ht]
    interval_cases (t % 4)
    · simpa [e0] using not_isPal2_pad10 (bits_wrap10 (t / 4) hsa)
    · simpa [e1] using not_isPal2_pad11 (bits_wrap11 (t / 4) hsb)
    · simpa [e2] using not_isPal2_pad10 (bits_wrap10 (t / 4) hsc)
    · simpa [e3] using not_isPal2_pad11 (bits_wrap11 (t / 4) hsd)
  · intro m
    rcases hiter m with ⟨e0, e1, e2, e3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e0, digits_val_pad10 (bits_wrap10 m hsa)]
      simp [pad10, wrap10, List.append_assoc]
    · rw [e1, digits_val_pad11 (bits_wrap11 m hsb)]
      simp [pad11, wrap11, List.append_assoc]
    · rw [e2, digits_val_pad10 (bits_wrap10 m hsc)]
      simp [pad10, wrap10, List.append_assoc]
    · rw [e3, digits_val_pad11 (bits_wrap11 m hsd)]
      simp [pad11, wrap11, List.append_assoc]

/-! ### Part 1: Every cycle seed in A306517 satisfies `n % 8 = 4` -/

private lemma len_eq_of_revAdd2_pad10_pad11 {s u : List ℕ} (hs : Bits s) (hu : Bits u)
    (heq : revAdd2 (val (pad10 s)) = val (pad11 u)) : u.length = s.length := by
  have hlo1 : 2 ^ (s.length + 3) ≤ revAdd2 (val (pad10 s)) := by
    unfold revAdd2; rw [val_pad10]; omega
  have hhi1 : revAdd2 (val (pad10 s)) < 2 ^ (s.length + 4) := by
    unfold revAdd2
    rw [rev2_val_pad10 hs, val_pad10, val_pad10_rev]
    have h1 : val s < 2 ^ s.length := val_lt hs
    have h2 : val s.reverse < 2 ^ s.length := by
      simpa [List.length_reverse] using val_lt (bits_reverse hs)
    have hp1 : 2 ^ (s.length + 3) = 8 * 2 ^ s.length := by ring
    have hp2 : 2 ^ (s.length + 4) = 16 * 2 ^ s.length := by ring
    rw [hp1, hp2]; omega
  have hlo2 : 2 ^ (u.length + 3) ≤ val (pad11 u) := by
    rw [val_pad11]
    have hp1 : 2 ^ (u.length + 3) = 2 * 2 ^ (u.length + 2) := by ring
    rw [hp1]; omega
  have hhi2 : val (pad11 u) < 2 ^ (u.length + 4) := by
    rw [val_pad11]
    have h1 : val u < 2 ^ u.length := val_lt hu
    have hp1 : 2 ^ (u.length + 2) = 4 * 2 ^ u.length := by ring
    have hp2 : 2 ^ (u.length + 4) = 16 * 2 ^ u.length := by ring
    rw [hp1, hp2]; omega
  rw [heq] at hlo1 hhi1
  have hlt1 : u.length + 3 < s.length + 4 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (lt_of_le_of_lt hlo2 hhi1)
  have hlt2 : s.length + 3 < u.length + 4 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (lt_of_le_of_lt hlo1 hhi2)
  omega

private lemma len_eq_of_revAdd2_pad11_pad10 {u v : List ℕ} (hu : Bits u) (hv : Bits v)
    (heq : revAdd2 (val (pad11 u)) = val (pad10 v)) : v.length = u.length + 1 := by
  have hlo1 : 2 ^ (u.length + 4) ≤ revAdd2 (val (pad11 u)) := by
    unfold revAdd2
    rw [rev2_val_pad11 hu, val_pad11, val_pad11_rev]
    have hp1 : 2 ^ (u.length + 2) = 4 * 2 ^ u.length := by ring
    have hp2 : 2 ^ (u.length + 3) = 8 * 2 ^ u.length := by ring
    have hp3 : 2 ^ (u.length + 4) = 16 * 2 ^ u.length := by ring
    rw [hp1, hp2, hp3]; omega
  have hhi1 : revAdd2 (val (pad11 u)) < 2 ^ (u.length + 5) := by
    unfold revAdd2
    rw [rev2_val_pad11 hu, val_pad11, val_pad11_rev]
    have h1 : val u < 2 ^ u.length := val_lt hu
    have h2 : val u.reverse < 2 ^ u.length := by
      simpa [List.length_reverse] using val_lt (bits_reverse hu)
    have hp1 : 2 ^ (u.length + 2) = 4 * 2 ^ u.length := by ring
    have hp2 : 2 ^ (u.length + 3) = 8 * 2 ^ u.length := by ring
    have hp3 : 2 ^ (u.length + 5) = 32 * 2 ^ u.length := by ring
    rw [hp1, hp2, hp3]; omega
  have hlo2 : 2 ^ (v.length + 3) ≤ val (pad10 v) := by
    rw [val_pad10]; omega
  have hhi2 : val (pad10 v) < 2 ^ (v.length + 4) := by
    rw [val_pad10]
    have h1 : val v < 2 ^ v.length := val_lt hv
    have hp1 : 2 ^ (v.length + 3) = 8 * 2 ^ v.length := by ring
    have hp2 : 2 ^ (v.length + 4) = 16 * 2 ^ v.length := by ring
    rw [hp1, hp2]; omega
  rw [heq] at hlo1 hhi1
  have hlt1 : v.length + 3 < u.length + 5 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (lt_of_le_of_lt hlo2 hhi1)
  have hlt2 : u.length + 4 < v.length + 4 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (lt_of_le_of_lt hlo1 hhi2)
  omega

private lemma split_ends {l : List ℕ} (hl : 2 ≤ l.length) :
    ∃ a mid b, l = a :: mid ++ [b] := by
  cases l with
  | nil => simp at hl
  | cons a rest =>
    rcases List.eq_nil_or_concat rest with rfl | ⟨mid, b, rfl⟩
    · simp at hl
    · exact ⟨a, mid, b, by simp⟩

private lemma downward_pad10_to_pad11 {s0 sb : List ℕ} (hs0 : Bits s0) (hsb : Bits sb)
    (hlen : sb.length = s0.length + 2)
    (heq : revAdd2 (val (pad10 (1 :: s0 ++ [0]))) = val (pad11 sb)) :
    ∃ u0, Bits u0 ∧ u0.length = s0.length ∧ sb = 0 :: u0 ++ [1] ∧
      revAdd2 (val (pad10 s0)) = val (pad11 u0) := by
  obtain ⟨a, u0, b, rfl⟩ := split_ends (by omega : 2 ≤ sb.length)
  have ha : a < 2 := hsb a (by simp)
  have hb : b < 2 := hsb b (by simp)
  have hu0 : Bits u0 := fun d hd => hsb d (by simp [hd])
  have hlen_u0 : u0.length = s0.length := by simp at hlen; omega
  have hs' : Bits (1 :: s0 ++ [0]) := bits_cons_concat (by omega) hs0 (by omega)
  have hlen' : (a :: u0 ++ [b]).length = (1 :: s0 ++ [0]).length := by simp [hlen_u0]
  have hsum := (revAdd2_pad10_eq_pad11_iff hs' hlen').mp heq
  rw [val_wrap10_step, val_wrap10_step_rev, val_cons_concat, hlen_u0] at hsum
  have hpow : 2 ^ (1 :: s0 ++ [0]).length = 4 * 2 ^ s0.length := by simp [pow_add]; ring
  have hpow1 : 2 ^ (s0.length + 1) = 2 * 2 ^ s0.length := by ring
  rw [hpow, hpow1] at hsum
  have hlt1 : val s0 < 2 ^ s0.length := val_lt hs0
  have hlt2 : val s0.reverse < 2 ^ s0.length := by
    simpa [List.length_reverse] using val_lt (bits_reverse hs0)
  have ha_cases : a = 0 ∨ a = 1 := by omega
  have hb_cases : b = 0 ∨ b = 1 := by omega
  rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
  · omega
  · refine ⟨u0, hu0, hlen_u0, rfl, ?_⟩
    exact (lift_pad10_to_pad11 hs0 hlen_u0).mp heq
  · omega
  · omega

private lemma downward_pad11_to_pad10 {u0 sc : List ℕ} (hu0 : Bits u0) (hsc : Bits sc)
    (hlen : sc.length = u0.length + 3)
    (heq : revAdd2 (val (pad11 (0 :: u0 ++ [1]))) = val (pad10 sc)) :
    ∃ v0, Bits v0 ∧ v0.length = u0.length + 1 ∧ sc = 1 :: v0 ++ [0] ∧
      revAdd2 (val (pad11 u0)) = val (pad10 v0) := by
  obtain ⟨a, v0, b, rfl⟩ := split_ends (by omega : 2 ≤ sc.length)
  have ha : a < 2 := hsc a (by simp)
  have hb : b < 2 := hsc b (by simp)
  have hv0 : Bits v0 := fun d hd => hsc d (by simp [hd])
  have hlen_v0 : v0.length = u0.length + 1 := by simp at hlen; omega
  have hu' : Bits (0 :: u0 ++ [1]) := bits_cons_concat (by omega) hu0 (by omega)
  have hlen' : (a :: v0 ++ [b]).length = (0 :: u0 ++ [1]).length + 1 := by simp [hlen_v0]
  have hsum := (revAdd2_pad11_eq_pad10_iff hu' hlen').mp heq
  rw [val_wrap11_step, val_wrap11_step_rev, val_cons_concat, hlen_v0] at hsum
  have hpow : 2 ^ (0 :: u0 ++ [1]).length = 4 * 2 ^ u0.length := by simp [pow_add]; ring
  have hpow1 : 2 ^ (u0.length + 1) = 2 * 2 ^ u0.length := by ring
  have hpow2 : 2 ^ (u0.length + 1 + 1) = 4 * 2 ^ u0.length := by ring
  rw [hpow, hpow1, hpow2] at hsum
  have hlt_v0 : val v0 < 2 * 2 ^ u0.length := by
    have := hlen_v0 ▸ val_lt hv0
    rw [hpow1] at this; exact this
  have ha_cases : a = 0 ∨ a = 1 := by omega
  have hb_cases : b = 0 ∨ b = 1 := by omega
  rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
  · omega
  · omega
  · refine ⟨v0, hv0, hlen_v0, rfl, ?_⟩
    exact (lift_pad11_to_pad10 hu0 hlen_v0).mp heq
  · omega

private lemma part1_mod8 : ∀ n : ℕ, InA306517 n → n % 8 = 4 := by
  intro n ⟨⟨sa, sb, sc, sd, _, hcyc⟩, hmin⟩
  have hm0 := hcyc 0
  have hm1 := hcyc 1
  simp only [mul_zero, zero_add, List.replicate_zero, List.append_nil,
    Function.iterate_zero, id_eq, Function.iterate_one] at hm0
  have hn_eq : n = val (pad10 sa) := by
    have := congrArg val hm0.1
    rw [val_digits_reverse] at this
    exact this
  have hn1_eq : revAdd2 n = val (pad11 sb) := by
    have := congrArg val hm0.2.1
    rw [val_digits_reverse] at this
    exact this
  have hn2_eq : revAdd2^[2] n = val (pad10 sc) := by
    have := congrArg val hm0.2.2.1
    rw [val_digits_reverse] at this
    exact this
  have hn3_eq : revAdd2^[3] n = val (pad11 sd) := by
    have := congrArg val hm0.2.2.2
    rw [val_digits_reverse] at this
    exact this
  have hn4_eq : revAdd2^[4] n = val (pad10 (1 :: sa ++ [0])) := by
    have := congrArg val hm1.1
    rw [val_digits_reverse] at this
    simpa [pad10, List.append_assoc] using this
  have hsa : Bits sa := by
    have h := bits_digits_reverse n
    rw [hm0.1] at h
    exact bits_append_right (bits_append_left h)
  have hsb : Bits sb := by
    have h := bits_digits_reverse (revAdd2 n)
    rw [hm0.2.1] at h
    exact bits_append_right (bits_append_left h)
  have hsc : Bits sc := by
    have h := bits_digits_reverse (revAdd2^[2] n)
    rw [hm0.2.2.1] at h
    exact bits_append_right (bits_append_left h)
  have hsd : Bits sd := by
    have h := bits_digits_reverse (revAdd2^[3] n)
    rw [hm0.2.2.2] at h
    exact bits_append_right (bits_append_left h)
  have heq1 : revAdd2 (val (pad10 sa)) = val (pad11 sb) := hn_eq ▸ hn1_eq
  have heq2 : revAdd2 (val (pad11 sb)) = val (pad10 sc) := by
    rw [← hn1_eq, ← hn2_eq]; rfl
  have heq3 : revAdd2 (val (pad10 sc)) = val (pad11 sd) := by
    rw [← hn2_eq, ← hn3_eq]; rfl
  have heq4 : revAdd2 (val (pad11 sd)) = val (pad10 (1 :: sa ++ [0])) := by
    rw [← hn3_eq, ← hn4_eq]; rfl
  have hlb : sb.length = sa.length := len_eq_of_revAdd2_pad10_pad11 hsa hsb heq1
  have hlc : sc.length = sa.length + 1 := by
    rw [len_eq_of_revAdd2_pad11_pad10 hsb hsc heq2, hlb]
  have hld : sd.length = sa.length + 1 := by
    rw [len_eq_of_revAdd2_pad10_pad11 hsc hsd heq3, hlc]
  rcases List.eq_nil_or_concat sa with rfl | ⟨sa_init, last, hsa_eq⟩
  · -- `sa = []` gives `n = 8`, `revAdd2 8 = 9`, impossible since `val (pad11 sb) ≥ 13`.
    have hsum := (revAdd2_pad10_eq_pad11_iff hsa hlb).mp heq1
    simp [val] at hsum
    omega
  · rw [List.concat_eq_append] at hsa_eq
    subst hsa_eq
    have hlast : last < 2 := hsa last (by simp)
    have hcases : last = 0 ∨ last = 1 := by omega
    rcases hcases with rfl | rfl
    · exfalso
      -- Show `sa_init` starts with `1`, so `sa = 1 :: s0 ++ [0]`.
      have hsum := (revAdd2_pad10_eq_pad11_iff hsa hlb).mp heq1
      cases sa_init with
      | nil =>
        simp [val] at hsum
        omega
      | cons b s0 =>
        have hb : b < 2 := hsa b (by simp)
        have hs0 : Bits s0 := fun d hd => hsa d (by simp [hd])
        have hb1 : b = 1 := by
          by_contra hne
          have hb0 : b = 0 := by omega
          subst hb0
          have hv1 : val ((0 :: s0) ++ [0]) = 2 * val s0 := by
            rw [val_cons_concat]; ring
          have hv2 : val ((0 :: s0) ++ [0]).reverse = 2 * val s0.reverse := by
            rw [val_cons_concat_rev]; ring
          rw [hv1, hv2] at hsum
          have hlt1 : val s0 < 2 ^ s0.length := val_lt hs0
          have hlt2 : val s0.reverse < 2 ^ s0.length := by
            simpa [List.length_reverse] using val_lt (bits_reverse hs0)
          have hpow : 2 ^ ((0 :: s0) ++ [0]).length = 4 * 2 ^ s0.length := by
            simp [pow_add]; ring
          rw [hpow] at hsum
          omega
        subst hb1
        obtain ⟨u0, hu0, hlu0, rfl, hstep1⟩ :=
          downward_pad10_to_pad11 hs0 hsb (by simpa using hlb) heq1
        obtain ⟨v0, hv0, hlv0, rfl, hstep2⟩ :=
          downward_pad11_to_pad10 hu0 hsc (by simp [hlc, hlu0]) heq2
        obtain ⟨w0, hw0, hlw0, rfl, hstep3⟩ :=
          downward_pad10_to_pad11 hv0 hsd (by simp [hld, hlv0]; omega) heq3
        have hstep4 : revAdd2 (val (pad11 w0)) = val (pad10 (1 :: s0 ++ [0])) := by
          have hlen_sa : (1 :: s0 ++ [0]).length = w0.length + 1 := by
            simp [hlw0, hlv0, hlu0]
          exact (lift_pad11_to_pad10 hw0 hlen_sa).mp heq4
        have hm0_cyc : InFourCycle (val (pad10 s0)) :=
          inFourCycle_of_base hs0 hu0 hv0 hw0 hlu0 (by omega) (by omega)
            hstep1 hstep2 hstep3 hstep4
        have hm0_lt : val (pad10 s0) < n := by
          rw [hn_eq, val_pad10, val_pad10]
          have hlt : val s0 < 2 ^ s0.length := val_lt hs0
          have hp1 : 2 ^ (s0.length + 3) = 8 * 2 ^ s0.length := by ring
          have hp2 : 2 ^ ((1 :: s0 ++ [0]).length + 3) = 32 * 2 ^ s0.length := by
            simp [pow_add]; ring
          rw [hp1, hp2]; omega
        have hm0_iter : revAdd2^[4] (val (pad10 s0)) = n := by
          rw [hn_eq]
          show revAdd2 (revAdd2 (revAdd2 (revAdd2 (val (pad10 s0))))) = _
          rw [hstep1, hstep2, hstep3, hstep4]
        exact hmin (val (pad10 s0)) hm0_lt hm0_cyc 4 (by omega) hm0_iter
    · -- `last = 1`: `n = 2 ^ (L + 3) + 4 * (2 * val sa_init + 1) ≡ 4 (mod 8)`.
      rw [hn_eq, val_pad10, val_concat]
      have hp : 2 ^ ((sa_init ++ [1]).length + 3) = 8 * 2 ^ (sa_init ++ [1]).length := by ring
      rw [hp]
      omega

/-! ### Part 2: Every grammar seed `10 T_a0 00` belongs to A306517 -/

private def tb0 : ℕ → List ℕ
  | 0 => [0, 1, 0]
  | k + 1 => [0, 1, 0, 0, 1, 1, 1] ++ tb0 k

private def tc0 : ℕ → List ℕ
  | 0 => [1, 1, 0, 1]
  | k + 1 => [1, 1, 0, 1, 0, 1, 0] ++ tc0 k

private def td0 : ℕ → List ℕ
  | 0 => [1, 0, 0, 0]
  | k + 1 => [1, 0, 0, 0, 1, 0, 1] ++ td0 k

private def G : ℕ → ℕ
  | 0 => 0
  | k + 1 => 128 * G k + 1

private lemma G_spec (k : ℕ) : 127 * G k + 1 = 128 ^ k := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    simp only [G, pow_succ']
    omega

private lemma bits_ta0 (k : ℕ) : Bits (ta0 k) := by
  induction k with
  | zero => intro d hd; simp [ta0] at hd; omega
  | succ k ih =>
    exact bits_append (by intro d hd; simp at hd; omega) ih

private lemma bits_tb0 (k : ℕ) : Bits (tb0 k) := by
  induction k with
  | zero => intro d hd; simp [tb0] at hd; omega
  | succ k ih =>
    exact bits_append (by intro d hd; simp at hd; omega) ih

private lemma bits_tc0 (k : ℕ) : Bits (tc0 k) := by
  induction k with
  | zero => intro d hd; simp [tc0] at hd; omega
  | succ k ih =>
    exact bits_append (by intro d hd; simp at hd; omega) ih

private lemma bits_td0 (k : ℕ) : Bits (td0 k) := by
  induction k with
  | zero => intro d hd; simp [td0] at hd; omega
  | succ k ih =>
    exact bits_append (by intro d hd; simp at hd; omega) ih

private lemma len_ta0 (k : ℕ) : (ta0 k).length = 7 * k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ta0, ih]; omega

private lemma len_tb0 (k : ℕ) : (tb0 k).length = 7 * k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tb0, ih]; omega

private lemma len_tc0 (k : ℕ) : (tc0 k).length = 7 * k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tc0, ih]; omega

private lemma len_td0 (k : ℕ) : (td0 k).length = 7 * k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [td0, ih]; omega

private lemma pow2_7k (k : ℕ) : 2 ^ (7 * k) = 128 ^ k := by
  rw [pow_mul]; norm_num

private lemma val_ta0 (k : ℕ) : val (ta0 k) = 656 * G k + 5 := by
  induction k with
  | zero => simp [ta0, val, G, Nat.ofDigits]
  | succ k ih =>
    simp only [ta0, val_append, len_ta0, ih, G]
    have hp : val [1, 0, 1, 0, 0, 1, 0] = 82 := by simp [val, Nat.ofDigits]
    have h2 : 2 ^ (7 * k + 3) = 8 * 128 ^ k := by rw [pow_add, pow2_7k]; ring
    have hG := G_spec k
    rw [hp, h2]; omega

private lemma val_ta0_rev (k : ℕ) : val (ta0 k).reverse = 5 * 128 ^ k + 37 * G k := by
  induction k with
  | zero => simp [ta0, val, G, Nat.ofDigits]
  | succ k ih =>
    have hr : (ta0 (k + 1)).reverse = (ta0 k).reverse ++ [0, 1, 0, 0, 1, 0, 1] := by
      simp [ta0]
    rw [hr, val_append, ih]
    have hp : val [0, 1, 0, 0, 1, 0, 1] = 37 := by simp [val, Nat.ofDigits]
    simp only [hp, List.length_cons, List.length_nil, G, pow_succ']
    ring

private lemma val_tb0 (k : ℕ) : val (tb0 k) = 312 * G k + 2 := by
  induction k with
  | zero => simp [tb0, val, G, Nat.ofDigits]
  | succ k ih =>
    simp only [tb0, val_append, len_tb0, ih, G]
    have hp : val [0, 1, 0, 0, 1, 1, 1] = 39 := by simp [val, Nat.ofDigits]
    have h2 : 2 ^ (7 * k + 3) = 8 * 128 ^ k := by rw [pow_add, pow2_7k]; ring
    have hG := G_spec k
    rw [hp, h2]; omega

private lemma val_tb0_rev (k : ℕ) : val (tb0 k).reverse = 2 * 128 ^ k + 114 * G k := by
  induction k with
  | zero => simp [tb0, val, G, Nat.ofDigits]
  | succ k ih =>
    have hr : (tb0 (k + 1)).reverse = (tb0 k).reverse ++ [1, 1, 1, 0, 0, 1, 0] := by
      simp [tb0]
    rw [hr, val_append, ih]
    have hp : val [1, 1, 1, 0, 0, 1, 0] = 114 := by simp [val, Nat.ofDigits]
    simp only [hp, List.length_cons, List.length_nil, G, pow_succ']
    ring

private lemma val_tc0 (k : ℕ) : val (tc0 k) = 1696 * G k + 13 := by
  induction k with
  | zero => simp [tc0, val, G, Nat.ofDigits]
  | succ k ih =>
    simp only [tc0, val_append, len_tc0, ih, G]
    have hp : val [1, 1, 0, 1, 0, 1, 0] = 106 := by simp [val, Nat.ofDigits]
    have h2 : 2 ^ (7 * k + 4) = 16 * 128 ^ k := by rw [pow_add, pow2_7k]; ring
    have hG := G_spec k
    rw [hp, h2]; omega

private lemma val_tc0_rev (k : ℕ) : val (tc0 k).reverse = 11 * 128 ^ k + 43 * G k := by
  induction k with
  | zero => simp [tc0, val, G, Nat.ofDigits]
  | succ k ih =>
    have hr : (tc0 (k + 1)).reverse = (tc0 k).reverse ++ [0, 1, 0, 1, 0, 1, 1] := by
      simp [tc0]
    rw [hr, val_append, ih]
    have hp : val [0, 1, 0, 1, 0, 1, 1] = 43 := by simp [val, Nat.ofDigits]
    simp only [hp, List.length_cons, List.length_nil, G, pow_succ']
    ring

private lemma val_td0 (k : ℕ) : val (td0 k) = 1104 * G k + 8 := by
  induction k with
  | zero => simp [td0, val, G, Nat.ofDigits]
  | succ k ih =>
    simp only [td0, val_append, len_td0, ih, G]
    have hp : val [1, 0, 0, 0, 1, 0, 1] = 69 := by simp [val, Nat.ofDigits]
    have h2 : 2 ^ (7 * k + 4) = 16 * 128 ^ k := by rw [pow_add, pow2_7k]; ring
    have hG := G_spec k
    rw [hp, h2]; omega

private lemma val_td0_rev (k : ℕ) : val (td0 k).reverse = 128 ^ k + 81 * G k := by
  induction k with
  | zero => simp [td0, val, G, Nat.ofDigits]
  | succ k ih =>
    have hr : (td0 (k + 1)).reverse = (td0 k).reverse ++ [1, 0, 1, 0, 0, 0, 1] := by
      simp [td0]
    rw [hr, val_append, ih]
    have hp : val [1, 0, 1, 0, 0, 0, 1] = 81 := by simp [val, Nat.ofDigits]
    simp only [hp, List.length_cons, List.length_nil, G, pow_succ']
    ring

private lemma grammarSeed_eq_val (k : ℕ) : grammarSeed k = val (pad10 (ta0 k)) := rfl

private lemma grammarSeed_inFourCycle (k : ℕ) : InFourCycle (grammarSeed k) := by
  rw [grammarSeed_eq_val]
  have hG := G_spec k
  have h1 : revAdd2 (val (pad10 (ta0 k))) = val (pad11 (tb0 k)) := by
    rw [revAdd2_pad10_eq_pad11_iff (bits_ta0 k) (by rw [len_tb0, len_ta0]),
      val_ta0, val_ta0_rev, val_tb0, len_ta0, pow_add, pow2_7k]
    omega
  have h2 : revAdd2 (val (pad11 (tb0 k))) = val (pad10 (tc0 k)) := by
    rw [revAdd2_pad11_eq_pad10_iff (bits_tb0 k) (by rw [len_tc0, len_tb0]),
      val_tb0, val_tb0_rev, val_tc0, len_tb0, pow_add, pow2_7k]
    omega
  have h3 : revAdd2 (val (pad10 (tc0 k))) = val (pad11 (td0 k)) := by
    rw [revAdd2_pad10_eq_pad11_iff (bits_tc0 k) (by rw [len_td0, len_tc0]),
      val_tc0, val_tc0_rev, val_td0, len_tc0, pow_add, pow2_7k]
    omega
  have h4 : revAdd2 (val (pad11 (td0 k))) = val (pad10 (1 :: ta0 k ++ [0])) := by
    rw [revAdd2_pad11_eq_pad10_iff (bits_td0 k) (by simp [len_ta0, len_td0]),
      val_td0, val_td0_rev, val_wrap10_step, val_ta0, len_td0, len_ta0, pow_add, pow2_7k]
    omega
  exact inFourCycle_of_base (bits_ta0 k) (bits_tb0 k) (bits_tc0 k) (bits_td0 k)
    (by rw [len_tb0, len_ta0]) (by rw [len_tc0, len_ta0]) (by rw [len_td0, len_ta0])
    h1 h2 h3 h4

/-- No `pad10 s'` can reach `grammarSeed k` in two `revAdd2` steps via `pad11 u'`. -/
private lemma no_two_step_predecessor {k : ℕ} {s' u' : List ℕ}
    (hs' : Bits s') (hu' : Bits u')
    (h1 : revAdd2 (val (pad10 s')) = val (pad11 u'))
    (h2 : revAdd2 (val (pad11 u')) = val (pad10 (ta0 k))) : False := by
  have hlu : u'.length = 7 * k + 2 := by
    have := len_eq_of_revAdd2_pad11_pad10 hu' (bits_ta0 k) h2
    rw [len_ta0] at this; omega
  have hls : s'.length = 7 * k + 2 := by
    have := len_eq_of_revAdd2_pad10_pad11 hs' hu' h1
    omega
  have heq1 : val s' + val s'.reverse = 2 ^ (7 * k + 2) + val u' := by
    have := (revAdd2_pad10_eq_pad11_iff hs' (by omega)).mp h1
    simpa [hls] using this
  have heq2 : 2 ^ (7 * k + 2) + 1 + val u' + val u'.reverse = 656 * G k + 5 := by
    have := (revAdd2_pad11_eq_pad10_iff hu' (by rw [len_ta0, hlu])).mp h2
    simpa [hlu, val_ta0] using this
  have hG := G_spec k
  have h2_7k2 : 2 ^ (7 * k + 2) = 4 * 128 ^ k := by rw [pow_add, pow2_7k]; ring
  have h2_7k1 : 2 ^ (7 * k + 1) = 2 * 128 ^ k := by rw [pow_add, pow2_7k]; ring
  -- Step 1: `u'` starts and ends with `0`, so `u' = 0 :: u1 ++ [0]`.
  obtain ⟨ua, u1, ub, rfl⟩ := split_ends (by omega : 2 ≤ u'.length)
  have hua : ua < 2 := hu' ua (by simp)
  have hub : ub < 2 := hu' ub (by simp)
  have hu1 : Bits u1 := fun d hd => hu' d (by simp [hd])
  have hlu1 : u1.length = 7 * k := by simp at hlu; omega
  rw [val_cons_concat, val_cons_concat_rev, hlu1, h2_7k2, h2_7k1] at heq2
  have hua_cases : ua = 0 ∨ ua = 1 := by omega
  have hub_cases : ub = 0 ∨ ub = 1 := by omega
  rcases hua_cases with rfl | rfl <;> rcases hub_cases with rfl | rfl
  · have hu1_sum : val u1 + val u1.reverse = 74 * G k := by omega
    -- Step 2: `s' = 1 :: s1 ++ [1]` and `1 + val s1 + val s1.reverse = val u1`.
    obtain ⟨sa, s1, sb, rfl⟩ := split_ends (by omega : 2 ≤ s'.length)
    have hsa : sa < 2 := hs' sa (by simp)
    have hsb : sb < 2 := hs' sb (by simp)
    have hs1 : Bits s1 := fun d hd => hs' d (by simp [hd])
    have hls1 : s1.length = 7 * k := by simp at hls; omega
    rw [val_cons_concat, val_cons_concat_rev, val_cons_concat, hls1, hlu1, h2_7k2, h2_7k1] at heq1
    have hlt1 : val s1 < 128 ^ k := by
      rw [← pow2_7k, ← hls1]; exact val_lt hs1
    have hlt2 : val s1.reverse < 128 ^ k := by
      rw [← pow2_7k, ← hls1]; simpa [List.length_reverse] using val_lt (bits_reverse hs1)
    have hsa_cases : sa = 0 ∨ sa = 1 := by omega
    have hsb_cases : sb = 0 ∨ sb = 1 := by omega
    rcases hsa_cases with rfl | rfl <;> rcases hsb_cases with rfl | rfl
    · omega
    · omega
    · omega
    · have hs1_sum : 1 + val s1 + val s1.reverse = val u1 := by omega
      -- Step 3: Case split on `k = 0` vs `k ≥ 1`.
      cases k with
      | zero =>
        have hu1_nil : u1 = [] := List.eq_nil_of_length_eq_zero (by simpa using hlu1)
        subst hu1_nil
        simp [val] at hs1_sum
      | succ k' =>
        -- Both `u1` and `s1` have length `7 * (k' + 1) ≥ 7 ≥ 2`.
        obtain ⟨c, u2, d, rfl⟩ := split_ends (by omega : 2 ≤ u1.length)
        have hc : c < 2 := hu1 c (by simp)
        have hd : d < 2 := hu1 d (by simp)
        have hlu2 : u2.length = 7 * k' + 5 := by simp at hlu1; omega
        have hu2 : Bits u2 := fun x hx => hu1 x (by simp [hx])
        have h2_7k6 : 2 ^ (7 * k' + 5 + 1) = 64 * 128 ^ k' := by
          rw [show 7 * k' + 5 + 1 = 7 * k' + 6 by omega, pow_add, pow2_7k]; ring
        have hGk : G (k' + 1) = 128 * G k' + 1 := rfl
        have hG' := G_spec k'
        rw [val_cons_concat, val_cons_concat_rev, hlu2, h2_7k6, hGk] at hu1_sum
        have hc_cases : c = 0 ∨ c = 1 := by omega
        have hd_cases : d = 0 ∨ d = 1 := by omega
        rcases hc_cases with rfl | rfl <;> rcases hd_cases with rfl | rfl
        · have hvu1_even_lt : val (0 :: u2 ++ [0]) = 2 * val u2 ∧
              val (0 :: u2 ++ [0]) < 64 * 128 ^ k' := by
            rw [val_cons_concat, hlu2, h2_7k6]
            have hlt : val u2 < 2 ^ (7 * k' + 5) := hlu2 ▸ val_lt hu2
            have h2_7k5 : 2 ^ (7 * k' + 5) = 32 * 128 ^ k' := by rw [pow_add, pow2_7k]; ring
            rw [h2_7k5] at hlt
            omega
          obtain ⟨e, s2, f, rfl⟩ := split_ends (by omega : 2 ≤ s1.length)
          have he : e < 2 := hs1 e (by simp)
          have hf : f < 2 := hs1 f (by simp)
          have hls2 : s2.length = 7 * k' + 5 := by simp at hls1; omega
          rw [val_cons_concat, val_cons_concat_rev, hls2, h2_7k6] at hs1_sum
          have he_cases : e = 0 ∨ e = 1 := by omega
          have hf_cases : f = 0 ∨ f = 1 := by omega
          rcases he_cases with rfl | rfl <;> rcases hf_cases with rfl | rfl <;> omega
        · omega
        · omega
        · omega
  · omega
  · omega
  · omega

private lemma part2_grammarSeed (k : ℕ) : InA306517 (grammarSeed k) := by
  refine ⟨grammarSeed_inFourCycle k, ?_⟩
  intro m _ ⟨sa, sb, sc, sd, _, hcyc⟩ t ht heq
  have hdiv : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
  have hmod : t % 4 < 4 := Nat.mod_lt t (by omega)
  set r := t / 4
  have hr := hcyc r
  have hz_eq : revAdd2^[4 * r] m = val (pad10 (wrap10 r sa)) := by
    have := congrArg val hr.1
    rw [val_digits_reverse] at this
    simpa [pad10, wrap10, List.append_assoc] using this
  have hgs_mod8 : grammarSeed k % 8 = 4 := by
    rw [grammarSeed_eq_val, val_pad10, val_ta0, len_ta0]
    have hp : 2 ^ (7 * k + 3 + 3) = 8 * 2 ^ (7 * k + 3) := by ring
    rw [hp]; omega
  rw [hdiv] at heq
  interval_cases (t % 4)
  · -- `q = 0`, so `r ≥ 1`, hence `revAdd2^[4 * r] m` ends in `000` (divisible by 8).
    have hr1 : 1 ≤ r := by omega
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [add_zero, hz_eq, hr', wrap10_succ, val_pad10, val_wrap10_step] at heq
    have hp : 2 ^ ((1 :: wrap10 r' sa ++ [0]).length + 3) =
        8 * 2 ^ (1 :: wrap10 r' sa ++ [0]).length := by ring
    have hp1 : 2 ^ ((wrap10 r' sa).length + 1) = 2 * 2 ^ (wrap10 r' sa).length := by ring
    rw [hp, hp1] at heq
    omega
  · -- `q = 1`: `revAdd2^[4 * r + 1] m` ends in `01` (odd), whereas `grammarSeed k` is even.
    have hx_eq : revAdd2^[4 * r + 1] m = val (pad11 (wrap11 r sb)) := by
      have := congrArg val hr.2.1
      rw [val_digits_reverse] at this
      simpa [pad11, wrap11, List.append_assoc] using this
    rw [hx_eq, val_pad11] at heq
    have hp : 2 ^ ((wrap11 r sb).length + 2) = 4 * 2 ^ (wrap11 r sb).length := by ring
    rw [hp] at heq
    omega
  · -- `q = 2`: `revAdd2^[2] z = grammarSeed k`, ruled out by `no_two_step_predecessor`.
    have hx_eq : revAdd2^[4 * r + 1] m = val (pad11 (wrap11 r sb)) := by
      have := congrArg val hr.2.1
      rw [val_digits_reverse] at this
      simpa [pad11, wrap11, List.append_assoc] using this
    have hz_bits : Bits (wrap10 r sa) := by
      have h := bits_digits_reverse (revAdd2^[4 * r] m)
      rw [hr.1] at h
      have h' : Bits (pad10 (wrap10 r sa)) := by simpa [pad10, wrap10, List.append_assoc] using h
      exact bits_append_right (bits_append_left h')
    have hx_bits : Bits (wrap11 r sb) := by
      have h := bits_digits_reverse (revAdd2^[4 * r + 1] m)
      rw [hr.2.1] at h
      have h' : Bits (pad11 (wrap11 r sb)) := by simpa [pad11, wrap11, List.append_assoc] using h
      exact bits_append_right (bits_append_left h')
    have hstep1 : revAdd2 (val (pad10 (wrap10 r sa))) = val (pad11 (wrap11 r sb)) := by
      rw [← hz_eq, ← hx_eq, Function.iterate_succ_apply']
    have hstep2 : revAdd2 (val (pad11 (wrap11 r sb))) = val (pad10 (ta0 k)) := by
      have h := (Function.iterate_succ_apply' revAdd2 (4 * r + 1) m).symm
      rw [Nat.succ_eq_add_one, show (4 * r + 1) + 1 = 4 * r + 2 by omega, hx_eq, heq,
        grammarSeed_eq_val] at h
      exact h
    exact no_two_step_predecessor hz_bits hx_bits hstep1 hstep2
  · -- `q = 3`: `revAdd2 (grammarSeed k)` is odd, whereas `revAdd2^[4 * (r + 1)] m` is even.
    have hnext : revAdd2 (grammarSeed k) = revAdd2^[4 * (r + 1)] m := by
      have h := (Function.iterate_succ_apply' revAdd2 (4 * r + 3) m).symm
      rw [Nat.succ_eq_add_one, show (4 * r + 3) + 1 = 4 * (r + 1) by omega, heq] at h
      exact h
    have hnext_even : revAdd2^[4 * (r + 1)] m = val (pad10 (wrap10 (r + 1) sa)) := by
      have := congrArg val (hcyc (r + 1)).1
      rw [val_digits_reverse] at this
      simpa [pad10, wrap10, List.append_assoc] using this
    have hgs_odd : revAdd2 (grammarSeed k) % 2 = 1 := by
      rw [grammarSeed_eq_val]
      unfold revAdd2
      rw [rev2_val_pad10 (bits_ta0 k), val_pad10, val_pad10_rev, len_ta0]
      have hp : 2 ^ (7 * k + 3 + 3) = 2 * 2 ^ (7 * k + 5) := by ring
      rw [hp]; omega
    rw [hnext_even, val_pad10] at hnext
    have hp : 2 ^ ((wrap10 (r + 1) sa).length + 3) = 2 * 2 ^ ((wrap10 (r + 1) sa).length + 2) := by
      ring
    rw [hp] at hnext
    omega

/-! ### Part 3: The set of base-2 cycle seeds A306517 is infinite -/

private lemma grammarSeed_strictMono : StrictMono grammarSeed := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  rw [grammarSeed_eq_val, grammarSeed_eq_val, val_pad10, val_pad10, val_ta0, val_ta0,
    len_ta0, len_ta0]
  have h1 : 2 ^ (7 * k + 3 + 3) = 64 * 128 ^ k := by
    rw [show 7 * k + 3 + 3 = 7 * k + 6 by omega, pow_add, pow2_7k]; ring
  have h2 : 2 ^ (7 * (k + 1) + 3 + 3) = 64 * 128 * 128 ^ k := by
    rw [show 7 * (k + 1) + 3 + 3 = 7 * k + 13 by omega, pow_add, pow2_7k]; ring
  have hGk : G (k + 1) = 128 * G k + 1 := rfl
  rw [h1, h2, hGk]
  omega

private lemma part3_infinite : Set.Infinite {n : ℕ | InA306517 n} :=
  Set.infinite_of_injective_forall_mem grammarSeed_strictMono.injective part2_grammarSeed

end OMA.P_oeis_a306517

theorem OMA.solution : type_of% @OMA.S_oeis_a306517.main :=
  ⟨OMA.P_oeis_a306517.part1_mod8,
   OMA.P_oeis_a306517.part2_grammarSeed,
   OMA.P_oeis_a306517.part3_infinite⟩
