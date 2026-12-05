import OMAStatements.S_oeis_a218976

/-!
Disproof of OMA.S_oeis_a218976.main (oeis-a218976) AS FORMALIZED.

Note for reviewers: the Lean definition `f` takes the plain `sInf` of the admissible x at each
stage, so repeated values are allowed (a(4) = a(5) = 241, a(13) = a(14) = 78116). The OEIS
sequence A218976 may differ from this reading; this file refutes the Lean statement only.

Outline (all inside namespace A218):
* `dvd_of_le4` / `le4_of_dvd`: 10^e divides N! iff 4e <= N - s5(N) (Legendre, v2 >= v5).
* `chk`: a kernel-evaluated base-5 block certificate. `chk_sound` proves that `chk j u (s5 u)`
  implies s5(N) + 4 * sum floor((N-9)/a_i) <= N - 8 for every N >= 10 in the block
  [u*5^j, (u+1)*5^j) (31 terms a_1..a_31). `cert : chk 14 0 0 = true` covers N < 5^14.
  `cert` is assembled inside one theorem from 249 subtree facts `chk j u su = true` (each by
  decide +kernel, at most ~2000 checker nodes) joined by `chk_of_children`; kept in one theorem
  so that the kernel memory of each subtree check is reused (separate theorems retained it).
* `tail`: the same inequality for N >= 5^14 (s5(N) <= 4 digits, sum 4/a_i < 1 - 11694/2^40).
* `f_eq`: f m = first m terms for m <= 31, via sInf (membership + one witness per stage).
* a 31 = 356249233, which is 3 mod 5, so main fails at n = 31.
-/

namespace A218

def SH : ℕ := 1099511627776

def TL : List (ℕ × ℕ) := [(6, 733007751851), (16, 274877906944), (116, 37914194062), (241, 18249155648), (241, 18249155648), (491, 8957324870), (991, 4437988407), (2491, 1765574674), (3746, 1174064739), (15441, 284829125), (15556, 282723484), (33991, 129388560), (78116, 56301482), (78116, 56301482), (156241, 28149120), (342241, 12850730), (356241, 12345706), (717491, 6129759), (1484341, 2962963), (1562491, 2814766), (1992186, 2207649), (8906161, 493821), (10781191, 407937), (18905491, 232634), (46093681, 95416), (46405591, 94775), (58202491, 75565), (97656241, 45037), (233124866, 18866), (244124341, 18016), (356249233, 12346)]

def AL : List ℕ := [6, 16, 116, 241, 241, 491, 991, 2491, 3746, 15441, 15556, 33991, 78116, 78116, 156241, 342241, 356241, 717491, 1484341, 1562491, 1992186, 8906161, 10781191, 18905491, 46093681, 46405591, 58202491, 97656241, 233124866, 244124341, 356249233]

def Q : ℕ → ℕ → ℕ
  | _, 0 => 0
  | w, j + 1 => Nat.add (Nat.mul 4 (Nat.sub SH w)) (Q (Nat.mul 5 w) j)

def fin (klo su j C L : ℕ) : Bool :=
  Nat.ble L SH && Nat.ble (Nat.add (Nat.add (Nat.mul SH (Nat.add su (Nat.mul 4 C))) (Nat.mul klo L)) (Q (Nat.sub SH L) j)) (Nat.mul SH (Nat.add klo 1))

def stp (klo khi a i : ℕ) (k : ℕ → ℕ → Bool) (C L : ℕ) : Bool :=
  cond (Nat.ble (Nat.add klo 1) (Nat.mul a (Nat.div khi a))) (k C (Nat.add L i)) (k (Nat.add C (Nat.div khi a)) L)

def bgo (klo khi su j : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], C, L => fin klo su j C L
  | p :: t, C, L => stp klo khi p.1 p.2 (bgo klo khi su j t) C L

def bndu (j u su : ℕ) : Bool :=
  let klo := Nat.sub (Nat.mul u (Nat.pow 5 j)) 9
  let khi := Nat.sub (Nat.mul (Nat.add u 1) (Nat.pow 5 j)) 10

  (stp klo khi 6 733007751851
    (stp klo khi 16 274877906944
    (stp klo khi 116 37914194062
    (stp klo khi 241 18249155648
    (stp klo khi 241 18249155648
    (stp klo khi 491 8957324870
    (stp klo khi 991 4437988407
    (stp klo khi 2491 1765574674
    (stp klo khi 3746 1174064739
    (stp klo khi 15441 284829125
    (stp klo khi 15556 282723484
    (stp klo khi 33991 129388560
    (stp klo khi 78116 56301482
    (stp klo khi 78116 56301482
    (stp klo khi 156241 28149120
    (stp klo khi 342241 12850730
    (stp klo khi 356241 12345706
    (stp klo khi 717491 6129759
    (stp klo khi 1484341 2962963
    (stp klo khi 1562491 2814766
    (stp klo khi 1992186 2207649
    (stp klo khi 8906161 493821
    (stp klo khi 10781191 407937
    (stp klo khi 18905491 232634
    (stp klo khi 46093681 95416
    (stp klo khi 46405591 94775
    (stp klo khi 58202491 75565
    (stp klo khi 97656241 45037
    (stp klo khi 233124866 18866
    (stp klo khi 244124341 18016
    (stp klo khi 356249233 12346
    (fun C L => fin klo su j C L)))))))))))))))))))))))))))))))) 0 0


def S (k : ℕ) : ℕ := (AL.map (fun d => k / d)).sum

def chk : ℕ → ℕ → ℕ → Bool
  | 0, u, su => Nat.blt u 10 || Nat.ble (su + 4 * S (u - 9)) (u - 8)
  | 1, u, su => Nat.blt u 2 || Nat.ble (su + 4 + 4 * S (5 * u - 5)) (5 * u - 4)
  | j + 2, u, su =>
    (Nat.ble 10 (Nat.mul u (Nat.pow 5 (j + 2))) && bndu (j + 2) u su) ||
    (chk (j + 1) (5 * u) su && chk (j + 1) (5 * u + 1) (su + 1) && chk (j + 1) (5 * u + 2) (su + 2) &&
     chk (j + 1) (5 * u + 3) (su + 3) && chk (j + 1) (5 * u + 4) (su + 4))

def ds (n : ℕ) : ℕ := (Nat.digits 5 n).sum

theorem ds_zero : ds 0 = 0 := by simp [ds]

theorem ds_step (n : ℕ) : ds n = n % 5 + ds (n / 5) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [ds]
  · have hx : n % 5 ≠ 0 ∨ n / 5 ≠ 0 := by omega
    have e := Nat.digits_add 5 (by norm_num) (n % 5) (n / 5) (Nat.mod_lt _ (by norm_num)) hx
    rw [Nat.mod_add_div] at e
    unfold ds
    rw [e, List.sum_cons]

theorem ds_5 (x d : ℕ) (hd : d < 5) : ds (5 * x + d) = d + ds x := by
  rw [ds_step (5 * x + d)]
  have h1 : (5 * x + d) % 5 = d := by omega
  have h2 : (5 * x + d) / 5 = x := by omega
  rw [h1, h2]

theorem ds_blk : ∀ m u r, r < 5 ^ m → ds (u * 5 ^ m + r) = ds u + ds r := by
  intro m
  induction m with
  | zero =>
    intro u r hr
    have h0 : r = 0 := by simpa using hr
    rw [h0, pow_zero, mul_one, add_zero, ds_zero, add_zero]
  | succ m ih =>
    intro u r hr
    have hr' : r / 5 < 5 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact hr
    have e : u * 5 ^ (m + 1) + r = 5 * (u * 5 ^ m + r / 5) + r % 5 := by
      conv_lhs => rw [← Nat.mod_add_div r 5]
      ring
    rw [e, ds_5 _ _ (Nat.mod_lt _ (by norm_num)), ih u (r / 5) hr', ds_step r]
    ring

theorem Q_succ (w j : ℕ) : Q w (j + 1) = 4 * (SH - w) + Q (5 * w) j := rfl

theorem Q_sound : ∀ j w r, r < 5 ^ j → SH * ds r ≤ w * r + Q w j := by
  intro j
  induction j with
  | zero =>
    intro w r hr
    have h0 : r = 0 := by simpa using hr
    rw [h0, ds_zero]; simp
  | succ j ih =>
    intro w r hr
    have hr' : r / 5 < 5 ^ j := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact hr
    have h1 := ih (5 * w) (r / 5) hr'
    have hd : r % 5 ≤ 4 := by omega
    have h2 : SH * (r % 5) ≤ w * (r % 5) + 4 * (SH - w) := by
      rcases le_total w SH with h | h
      · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
        rw [hc, Nat.add_sub_cancel_left]
        have := Nat.mul_le_mul_left c hd
        nlinarith
      · rw [Nat.sub_eq_zero_of_le h]
        have := Nat.mul_le_mul_right (r % 5) h
        omega
    have hr2 : r % 5 + 5 * (r / 5) = r := Nat.mod_add_div r 5
    rw [ds_step r, Q_succ]
    calc SH * (r % 5 + ds (r / 5)) = SH * (r % 5) + SH * ds (r / 5) := by ring
      _ ≤ (w * (r % 5) + 4 * (SH - w)) + (5 * w * (r / 5) + Q (5 * w) j) := add_le_add h2 h1
      _ = w * (r % 5 + 5 * (r / 5)) + (4 * (SH - w) + Q (5 * w) j) := by ring
      _ = w * r + (4 * (SH - w) + Q (5 * w) j) := by rw [hr2]

theorem lin_le (a i k : ℕ) (h : 4 * SH ≤ a * i) : 4 * SH * (k / a) ≤ k * i := by
  calc 4 * SH * (k / a) ≤ a * i * (k / a) := Nat.mul_le_mul_right _ h
    _ = i * ((k / a) * a) := by ring
    _ ≤ i * k := Nat.mul_le_mul_left _ (Nat.div_mul_le_self k a)
    _ = k * i := by ring

def Sl (l : List (ℕ × ℕ)) (k : ℕ) : ℕ := (l.map (fun p => k / p.1)).sum

theorem stp_eq (klo khi a i : ℕ) (k : ℕ → ℕ → Bool) (C L : ℕ) :
    stp klo khi a i k C L = cond (Nat.ble (klo + 1) (a * (khi / a))) (k C (L + i)) (k (C + khi / a) L) := rfl

theorem fin_true {klo su j C L : ℕ} (h : fin klo su j C L = true) :
    L ≤ SH ∧ SH * (su + 4 * C) + klo * L + Q (SH - L) j ≤ SH * (klo + 1) := by
  have e : fin klo su j C L =
      (Nat.ble L SH && Nat.ble (SH * (su + 4 * C) + klo * L + Q (SH - L) j) (SH * (klo + 1))) := rfl
  rw [e] at h
  simpa [Bool.and_eq_true, Nat.ble_eq] using h

theorem bgo_sound (klo khi su j : ℕ) : ∀ (l : List (ℕ × ℕ)) (C L : ℕ), (∀ p ∈ l, 4 * SH ≤ p.1 * p.2) →
    bgo klo khi su j l C L = true → ∃ C' L', fin klo su j C' L' = true ∧
      ∀ k, k ≤ khi → 4 * SH * C + k * L + 4 * SH * Sl l k ≤ 4 * SH * C' + k * L' := by
  intro l
  induction l with
  | nil => intro C L _ h; exact ⟨C, L, h, fun k _ => by simp [Sl]⟩
  | cons p t ih =>
    intro C L hp h
    obtain ⟨a, i⟩ := p
    have hai : 4 * SH ≤ a * i := hp (a, i) (by simp)
    have ht : ∀ p ∈ t, 4 * SH ≤ p.1 * p.2 := fun p hp' => hp p (by simp [hp'])
    have e : bgo klo khi su j ((a, i) :: t) C L = stp klo khi a i (bgo klo khi su j t) C L := rfl
    rw [e, stp_eq] at h
    have hS : ∀ k, Sl ((a, i) :: t) k = k / a + Sl t k := fun k => by simp [Sl]
    cases hc : Nat.ble (klo + 1) (a * (khi / a))
    · rw [hc] at h
      have h' : bgo klo khi su j t (C + khi / a) L = true := h
      obtain ⟨C', L', hf, hk⟩ := ih (C + khi / a) L ht h'
      refine ⟨C', L', hf, fun k hk' => ?_⟩
      have h1 := hk k hk'
      have h3 := Nat.mul_le_mul_left (4 * SH) (Nat.div_le_div_right (c := a) hk')
      rw [hS]
      nlinarith
    · rw [hc] at h
      have h' : bgo klo khi su j t C (L + i) = true := h
      obtain ⟨C', L', hf, hk⟩ := ih C (L + i) ht h'
      refine ⟨C', L', hf, fun k hk' => ?_⟩
      have h1 := hk k hk'
      have h2 := lin_le a i k hai
      rw [hS]
      nlinarith

theorem bndu_eq (j u su : ℕ) : bndu j u su = bgo (u * 5 ^ j - 9) ((u + 1) * 5 ^ j - 10) su j TL 0 0 := rfl

theorem hTL : ∀ p ∈ TL, 4 * SH ≤ p.1 * p.2 := by decide +kernel

theorem S_eq (k : ℕ) : S k = Sl TL k := by
  simp only [S, Sl]
  rw [show AL = TL.map Prod.fst from rfl, List.map_map]
  rfl

def good (N : ℕ) : Prop := ds N + 4 * S (N - 9) ≤ N - 8

theorem SH_pos : 0 < SH := by decide

theorem bnd_sound (j u su : ℕ) (hb : bndu j u su = true) (h10 : 10 ≤ u * 5 ^ j) (hsu : su = ds u) :
    ∀ r, r < 5 ^ j → good (u * 5 ^ j + r) := by
  intro r hr
  rw [bndu_eq] at hb
  obtain ⟨C', L', hf, hk⟩ := bgo_sound _ _ _ _ TL 0 0 hTL hb
  obtain ⟨hL, hF⟩ := fin_true hf
  have hds : ds (u * 5 ^ j + r) = su + ds r := by rw [ds_blk j u r hr, hsu]
  have hQ := Q_sound j (SH - L') r hr
  have hsub : (SH - L') * r + L' * r = SH * r := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hL]
  generalize hP : 5 ^ j = P at *
  have hP1 : (u + 1) * P = u * P + P := by ring
  generalize hX : u * P = X at *
  have hk' := hk (X + r - 9) (by omega)
  unfold good
  rw [hds, S_eq]
  have e1 : X + r - 9 = (X - 9) + r := by omega
  have e2 : X + r - 8 = (X - 9) + r + 1 := by omega
  rw [e2]
  rw [e1] at hk' ⊢
  generalize Sl TL (X - 9 + r) = T at *
  generalize X - 9 = K at *
  have hgoal : SH * (su + ds r + 4 * T) ≤ SH * (K + r + 1) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hgoal SH_pos

theorem sum_mono (l : List ℕ) {k k' : ℕ} (h : k ≤ k') :
    (l.map (fun d => k / d)).sum ≤ (l.map (fun d => k' / d)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.div_le_div_right h) ih

theorem S_mono {k k' : ℕ} (h : k ≤ k') : S k ≤ S k' := sum_mono AL h

theorem chk_sound : ∀ j u su, chk j u su = true → su = ds u → ∀ r, r < 5 ^ j → 10 ≤ u * 5 ^ j + r →
    good (u * 5 ^ j + r)
  | 0, u, su, h, hsu, r, hr, h10 => by
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp only [pow_zero, mul_one, add_zero] at h10 ⊢
    simp only [chk, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    unfold good
    rcases h with h | h
    · omega
    · rw [← hsu]; exact h
  | 1, u, su, h, hsu, r, hr, h10 => by
    simp only [chk, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    simp only [pow_one] at hr h10 ⊢
    rcases h with h | h
    · omega
    · unfold good
      rw [mul_comm, ds_5 u r hr, ← hsu]
      have hm := S_mono (show 5 * u + r - 9 ≤ 5 * u - 5 by omega)
      omega
  | j + 2, u, su, h, hsu, r, hr, h10 => by
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩
    · have h1' : 10 ≤ u * 5 ^ (j + 2) := h1
      exact bnd_sound (j + 2) u su h2 h1' hsu r hr
    · have hc : ∀ d, d < 5 → chk (j + 1) (5 * u + d) (su + d) = true := by
        intro d hd
        interval_cases d
        · simpa using c0
        · exact c1
        · exact c2
        · exact c3
        · exact c4
      have hP : 5 ^ (j + 2) = 5 * 5 ^ (j + 1) := by rw [pow_succ]; ring
      have hPpos : 0 < 5 ^ (j + 1) := by positivity
      have hd : r / 5 ^ (j + 1) < 5 := by
        rw [Nat.div_lt_iff_lt_mul hPpos, ← hP]; exact hr
      have e : u * 5 ^ (j + 2) + r = (5 * u + r / 5 ^ (j + 1)) * 5 ^ (j + 1) + r % 5 ^ (j + 1) := by
        conv_lhs => rw [← Nat.div_add_mod r (5 ^ (j + 1))]
        rw [hP]; ring
      rw [e]
      exact chk_sound (j + 1) (5 * u + r / 5 ^ (j + 1)) (su + r / 5 ^ (j + 1)) (hc _ hd)
        (by rw [ds_5 u _ hd, hsu]; ring) (r % 5 ^ (j + 1)) (Nat.mod_lt _ hPpos) (by rw [← e]; exact h10)

theorem chk_of_children (j u su : ℕ) (h0 : chk (j + 1) (5 * u) su = true)
    (h1 : chk (j + 1) (5 * u + 1) (su + 1) = true) (h2 : chk (j + 1) (5 * u + 2) (su + 2) = true)
    (h3 : chk (j + 1) (5 * u + 3) (su + 3) = true) (h4 : chk (j + 1) (5 * u + 4) (su + 4) = true) :
    chk (j + 2) u su = true := by
  rw [chk]
  simp [h0, h1, h2, h3, h4]

set_option maxHeartbeats 0 in
theorem cert : chk 14 0 0 = true := by
  have c_6_0 : chk 6 0 0 = true := by decide +kernel
  have c_6_1 : chk 6 1 1 = true := by decide +kernel
  have c_6_2 : chk 6 2 2 = true := by decide +kernel
  have c_6_3 : chk 6 3 3 = true := by decide +kernel
  have c_6_4 : chk 6 4 4 = true := by decide +kernel
  have c_7_1 : chk 7 1 1 = true := by decide +kernel
  have c_7_2 : chk 7 2 2 = true := by decide +kernel
  have c_7_3 : chk 7 3 3 = true := by decide +kernel
  have c_7_4 : chk 7 4 4 = true := by decide +kernel
  have c_7_20 : chk 7 20 4 = true := by decide +kernel
  have c_7_21 : chk 7 21 5 = true := by decide +kernel
  have c_7_22 : chk 7 22 6 = true := by decide +kernel
  have c_7_23 : chk 7 23 7 = true := by decide +kernel
  have c_7_24 : chk 7 24 8 = true := by decide +kernel
  have c_8_1 : chk 8 1 1 = true := by decide +kernel
  have c_8_2 : chk 8 2 2 = true := by decide +kernel
  have c_8_3 : chk 8 3 3 = true := by decide +kernel
  have c_8_5 : chk 8 5 1 = true := by decide +kernel
  have c_8_6 : chk 8 6 2 = true := by decide +kernel
  have c_8_7 : chk 8 7 3 = true := by decide +kernel
  have c_8_8 : chk 8 8 4 = true := by decide +kernel
  have c_8_9 : chk 8 9 5 = true := by decide +kernel
  have c_8_10 : chk 8 10 2 = true := by decide +kernel
  have c_8_11 : chk 8 11 3 = true := by decide +kernel
  have c_8_12 : chk 8 12 4 = true := by decide +kernel
  have c_8_13 : chk 8 13 5 = true := by decide +kernel
  have c_8_14 : chk 8 14 6 = true := by decide +kernel
  have c_8_20 : chk 8 20 4 = true := by decide +kernel
  have c_8_21 : chk 8 21 5 = true := by decide +kernel
  have c_8_22 : chk 8 22 6 = true := by decide +kernel
  have c_8_23 : chk 8 23 7 = true := by decide +kernel
  have c_8_24 : chk 8 24 8 = true := by decide +kernel
  have c_8_45 : chk 8 45 5 = true := by decide +kernel
  have c_8_46 : chk 8 46 6 = true := by decide +kernel
  have c_8_47 : chk 8 47 7 = true := by decide +kernel
  have c_8_48 : chk 8 48 8 = true := by decide +kernel
  have c_8_49 : chk 8 49 9 = true := by decide +kernel
  have c_8_120 : chk 8 120 8 = true := by decide +kernel
  have c_8_121 : chk 8 121 9 = true := by decide +kernel
  have c_8_122 : chk 8 122 10 = true := by decide +kernel
  have c_8_123 : chk 8 123 11 = true := by decide +kernel
  have c_8_124 : chk 8 124 12 = true := by decide +kernel
  have c_8_595 : chk 8 595 11 = true := by decide +kernel
  have c_8_596 : chk 8 596 12 = true := by decide +kernel
  have c_8_597 : chk 8 597 13 = true := by decide +kernel
  have c_8_598 : chk 8 598 14 = true := by decide +kernel
  have c_8_599 : chk 8 599 15 = true := by decide +kernel
  have c_9_3 : chk 9 3 3 = true := by decide +kernel
  have c_9_5 : chk 9 5 1 = true := by decide +kernel
  have c_9_6 : chk 9 6 2 = true := by decide +kernel
  have c_9_7 : chk 9 7 3 = true := by decide +kernel
  have c_9_8 : chk 9 8 4 = true := by decide +kernel
  have c_9_10 : chk 9 10 2 = true := by decide +kernel
  have c_9_11 : chk 9 11 3 = true := by decide +kernel
  have c_9_12 : chk 9 12 4 = true := by decide +kernel
  have c_9_13 : chk 9 13 5 = true := by decide +kernel
  have c_9_14 : chk 9 14 6 = true := by decide +kernel
  have c_9_15 : chk 9 15 3 = true := by decide +kernel
  have c_9_16 : chk 9 16 4 = true := by decide +kernel
  have c_9_17 : chk 9 17 5 = true := by decide +kernel
  have c_9_18 : chk 9 18 6 = true := by decide +kernel
  have c_9_19 : chk 9 19 7 = true := by decide +kernel
  have c_9_20 : chk 9 20 4 = true := by decide +kernel
  have c_9_21 : chk 9 21 5 = true := by decide +kernel
  have c_9_22 : chk 9 22 6 = true := by decide +kernel
  have c_9_23 : chk 9 23 7 = true := by decide +kernel
  have c_9_25 : chk 9 25 1 = true := by decide +kernel
  have c_9_26 : chk 9 26 2 = true := by decide +kernel
  have c_9_27 : chk 9 27 3 = true := by decide +kernel
  have c_9_28 : chk 9 28 4 = true := by decide +kernel
  have c_9_29 : chk 9 29 5 = true := by decide +kernel
  have c_9_30 : chk 9 30 2 = true := by decide +kernel
  have c_9_31 : chk 9 31 3 = true := by decide +kernel
  have c_9_32 : chk 9 32 4 = true := by decide +kernel
  have c_9_33 : chk 9 33 5 = true := by decide +kernel
  have c_9_34 : chk 9 34 6 = true := by decide +kernel
  have c_9_45 : chk 9 45 5 = true := by decide +kernel
  have c_9_46 : chk 9 46 6 = true := by decide +kernel
  have c_9_47 : chk 9 47 7 = true := by decide +kernel
  have c_9_48 : chk 9 48 8 = true := by decide +kernel
  have c_9_49 : chk 9 49 9 = true := by decide +kernel
  have c_9_50 : chk 9 50 2 = true := by decide +kernel
  have c_9_51 : chk 9 51 3 = true := by decide +kernel
  have c_9_52 : chk 9 52 4 = true := by decide +kernel
  have c_9_53 : chk 9 53 5 = true := by decide +kernel
  have c_9_54 : chk 9 54 6 = true := by decide +kernel
  have c_9_60 : chk 9 60 4 = true := by decide +kernel
  have c_9_61 : chk 9 61 5 = true := by decide +kernel
  have c_9_62 : chk 9 62 6 = true := by decide +kernel
  have c_9_63 : chk 9 63 7 = true := by decide +kernel
  have c_9_64 : chk 9 64 8 = true := by decide +kernel
  have c_9_70 : chk 9 70 6 = true := by decide +kernel
  have c_9_71 : chk 9 71 7 = true := by decide +kernel
  have c_9_72 : chk 9 72 8 = true := by decide +kernel
  have c_9_73 : chk 9 73 9 = true := by decide +kernel
  have c_9_74 : chk 9 74 10 = true := by decide +kernel
  have c_9_95 : chk 9 95 7 = true := by decide +kernel
  have c_9_96 : chk 9 96 8 = true := by decide +kernel
  have c_9_97 : chk 9 97 9 = true := by decide +kernel
  have c_9_98 : chk 9 98 10 = true := by decide +kernel
  have c_9_99 : chk 9 99 11 = true := by decide +kernel
  have c_9_115 : chk 9 115 7 = true := by decide +kernel
  have c_9_116 : chk 9 116 8 = true := by decide +kernel
  have c_9_117 : chk 9 117 9 = true := by decide +kernel
  have c_9_118 : chk 9 118 10 = true := by decide +kernel
  have c_9_120 : chk 9 120 8 = true := by decide +kernel
  have c_9_121 : chk 9 121 9 = true := by decide +kernel
  have c_9_122 : chk 9 122 10 = true := by decide +kernel
  have c_9_123 : chk 9 123 11 = true := by decide +kernel
  have c_9_124 : chk 9 124 12 = true := by decide +kernel
  have c_9_165 : chk 9 165 5 = true := by decide +kernel
  have c_9_166 : chk 9 166 6 = true := by decide +kernel
  have c_9_167 : chk 9 167 7 = true := by decide +kernel
  have c_9_168 : chk 9 168 8 = true := by decide +kernel
  have c_9_169 : chk 9 169 9 = true := by decide +kernel
  have c_9_190 : chk 9 190 6 = true := by decide +kernel
  have c_9_191 : chk 9 191 7 = true := by decide +kernel
  have c_9_192 : chk 9 192 8 = true := by decide +kernel
  have c_9_193 : chk 9 193 9 = true := by decide +kernel
  have c_9_194 : chk 9 194 10 = true := by decide +kernel
  have c_9_210 : chk 9 210 6 = true := by decide +kernel
  have c_9_211 : chk 9 211 7 = true := by decide +kernel
  have c_9_212 : chk 9 212 8 = true := by decide +kernel
  have c_9_213 : chk 9 213 9 = true := by decide +kernel
  have c_9_214 : chk 9 214 10 = true := by decide +kernel
  have c_9_215 : chk 9 215 7 = true := by decide +kernel
  have c_9_216 : chk 9 216 8 = true := by decide +kernel
  have c_9_217 : chk 9 217 9 = true := by decide +kernel
  have c_9_218 : chk 9 218 10 = true := by decide +kernel
  have c_9_219 : chk 9 219 11 = true := by decide +kernel
  have c_9_240 : chk 9 240 8 = true := by decide +kernel
  have c_9_241 : chk 9 241 9 = true := by decide +kernel
  have c_9_242 : chk 9 242 10 = true := by decide +kernel
  have c_9_243 : chk 9 243 11 = true := by decide +kernel
  have c_9_244 : chk 9 244 12 = true := by decide +kernel
  have c_9_360 : chk 9 360 8 = true := by decide +kernel
  have c_9_361 : chk 9 361 9 = true := by decide +kernel
  have c_9_362 : chk 9 362 10 = true := by decide +kernel
  have c_9_363 : chk 9 363 11 = true := by decide +kernel
  have c_9_364 : chk 9 364 12 = true := by decide +kernel
  have c_9_365 : chk 9 365 9 = true := by decide +kernel
  have c_9_366 : chk 9 366 10 = true := by decide +kernel
  have c_9_367 : chk 9 367 11 = true := by decide +kernel
  have c_9_368 : chk 9 368 12 = true := by decide +kernel
  have c_9_369 : chk 9 369 13 = true := by decide +kernel
  have c_10_7 : chk 10 7 3 = true := by decide +kernel
  have c_10_8 : chk 10 8 4 = true := by decide +kernel
  have c_10_11 : chk 10 11 3 = true := by decide +kernel
  have c_10_13 : chk 10 13 5 = true := by decide +kernel
  have c_10_15 : chk 10 15 3 = true := by decide +kernel
  have c_10_16 : chk 10 16 4 = true := by decide +kernel
  have c_10_17 : chk 10 17 5 = true := by decide +kernel
  have c_10_18 : chk 10 18 6 = true := by decide +kernel
  have c_10_20 : chk 10 20 4 = true := by decide +kernel
  have c_10_21 : chk 10 21 5 = true := by decide +kernel
  have c_10_22 : chk 10 22 6 = true := by decide +kernel
  have c_10_25 : chk 10 25 1 = true := by decide +kernel
  have c_10_26 : chk 10 26 2 = true := by decide +kernel
  have c_10_27 : chk 10 27 3 = true := by decide +kernel
  have c_10_28 : chk 10 28 4 = true := by decide +kernel
  have c_10_29 : chk 10 29 5 = true := by decide +kernel
  have c_10_30 : chk 10 30 2 = true := by decide +kernel
  have c_10_31 : chk 10 31 3 = true := by decide +kernel
  have c_10_32 : chk 10 32 4 = true := by decide +kernel
  have c_10_34 : chk 10 34 6 = true := by decide +kernel
  have c_10_35 : chk 10 35 3 = true := by decide +kernel
  have c_10_36 : chk 10 36 4 = true := by decide +kernel
  have c_10_37 : chk 10 37 5 = true := by decide +kernel
  have c_10_39 : chk 10 39 7 = true := by decide +kernel
  have c_10_40 : chk 10 40 4 = true := by decide +kernel
  have c_10_41 : chk 10 41 5 = true := by decide +kernel
  have c_10_44 : chk 10 44 8 = true := by decide +kernel
  have c_10_45 : chk 10 45 5 = true := by decide +kernel
  have c_10_46 : chk 10 46 6 = true := by decide +kernel
  have c_10_47 : chk 10 47 7 = true := by decide +kernel
  have c_10_49 : chk 10 49 9 = true := by decide +kernel
  have c_10_50 : chk 10 50 2 = true := by decide +kernel
  have c_10_51 : chk 10 51 3 = true := by decide +kernel
  have c_10_52 : chk 10 52 4 = true := by decide +kernel
  have c_10_53 : chk 10 53 5 = true := by decide +kernel
  have c_10_54 : chk 10 54 6 = true := by decide +kernel
  have c_10_55 : chk 10 55 3 = true := by decide +kernel
  have c_10_56 : chk 10 56 4 = true := by decide +kernel
  have c_10_57 : chk 10 57 5 = true := by decide +kernel
  have c_10_58 : chk 10 58 6 = true := by decide +kernel
  have c_10_59 : chk 10 59 7 = true := by decide +kernel
  have c_10_60 : chk 10 60 4 = true := by decide +kernel
  have c_10_61 : chk 10 61 5 = true := by decide +kernel
  have c_10_62 : chk 10 62 6 = true := by decide +kernel
  have c_10_63 : chk 10 63 7 = true := by decide +kernel
  have c_10_64 : chk 10 64 8 = true := by decide +kernel
  have c_10_70 : chk 10 70 6 = true := by decide +kernel
  have c_10_71 : chk 10 71 7 = true := by decide +kernel
  have c_10_74 : chk 10 74 10 = true := by decide +kernel
  have c_10_75 : chk 10 75 3 = true := by decide +kernel
  have c_10_76 : chk 10 76 4 = true := by decide +kernel
  have c_10_77 : chk 10 77 5 = true := by decide +kernel
  have c_10_78 : chk 10 78 6 = true := by decide +kernel
  have c_10_79 : chk 10 79 7 = true := by decide +kernel
  have c_10_80 : chk 10 80 4 = true := by decide +kernel
  have c_10_81 : chk 10 81 5 = true := by decide +kernel
  have c_10_82 : chk 10 82 6 = true := by decide +kernel
  have c_10_83 : chk 10 83 7 = true := by decide +kernel
  have c_10_84 : chk 10 84 8 = true := by decide +kernel
  have c_10_85 : chk 10 85 5 = true := by decide +kernel
  have c_10_86 : chk 10 86 6 = true := by decide +kernel
  have c_10_87 : chk 10 87 7 = true := by decide +kernel
  have c_10_88 : chk 10 88 8 = true := by decide +kernel
  have c_10_89 : chk 10 89 9 = true := by decide +kernel
  have c_10_95 : chk 10 95 7 = true := by decide +kernel
  have c_10_96 : chk 10 96 8 = true := by decide +kernel
  have c_10_97 : chk 10 97 9 = true := by decide +kernel
  have c_10_98 : chk 10 98 10 = true := by decide +kernel
  have c_10_99 : chk 10 99 11 = true := by decide +kernel
  have c_10_100 : chk 10 100 4 = true := by decide +kernel
  have c_10_101 : chk 10 101 5 = true := by decide +kernel
  have c_10_102 : chk 10 102 6 = true := by decide +kernel
  have c_10_103 : chk 10 103 7 = true := by decide +kernel
  have c_10_104 : chk 10 104 8 = true := by decide +kernel
  have c_10_110 : chk 10 110 6 = true := by decide +kernel
  have c_10_111 : chk 10 111 7 = true := by decide +kernel
  have c_10_112 : chk 10 112 8 = true := by decide +kernel
  have c_10_113 : chk 10 113 9 = true := by decide +kernel
  have c_10_114 : chk 10 114 10 = true := by decide +kernel
  have c_10_120 : chk 10 120 8 = true := by decide +kernel
  have c_10_121 : chk 10 121 9 = true := by decide +kernel
  have c_10_122 : chk 10 122 10 = true := by decide +kernel
  have c_10_123 : chk 10 123 11 = true := by decide +kernel
  have c_10_124 : chk 10 124 12 = true := by decide +kernel
  have c_11_13 : chk 11 13 5 = true := by decide +kernel
  have c_11_18 : chk 11 18 6 = true := by decide +kernel
  have c_11_21 : chk 11 21 5 = true := by decide +kernel
  have c_11_23 : chk 11 23 7 = true := by decide +kernel
  have c_11_25 : chk 11 25 1 = true := by decide +kernel
  have c_11_26 : chk 11 26 2 = true := by decide +kernel
  have c_11_27 : chk 11 27 3 = true := by decide +kernel
  have c_11_28 : chk 11 28 4 = true := by decide +kernel
  have c_11_29 : chk 11 29 5 = true := by decide +kernel
  have c_11_30 : chk 11 30 2 = true := by decide +kernel
  have c_11_31 : chk 11 31 3 = true := by decide +kernel
  have c_11_32 : chk 11 32 4 = true := by decide +kernel
  have c_11_33 : chk 11 33 5 = true := by decide +kernel
  have c_11_34 : chk 11 34 6 = true := by decide +kernel
  have c_12_7 : chk 12 7 3 = true := by decide +kernel
  have c_12_8 : chk 12 8 4 = true := by decide +kernel
  have c_12_9 : chk 12 9 5 = true := by decide +kernel
  have c_13_2 : chk 13 2 2 = true := by decide +kernel
  have c_13_3 : chk 13 3 3 = true := by decide +kernel
  have c_13_4 : chk 13 4 4 = true := by decide +kernel
  have c_7_0 : chk 7 0 0 = true := chk_of_children 5 0 0 c_6_0 c_6_1 c_6_2 c_6_3 c_6_4
  have c_8_0 : chk 8 0 0 = true := chk_of_children 6 0 0 c_7_0 c_7_1 c_7_2 c_7_3 c_7_4
  have c_8_4 : chk 8 4 4 = true := chk_of_children 6 4 4 c_7_20 c_7_21 c_7_22 c_7_23 c_7_24
  have c_9_0 : chk 9 0 0 = true := chk_of_children 7 0 0 c_8_0 c_8_1 c_8_2 c_8_3 c_8_4
  have c_9_1 : chk 9 1 1 = true := chk_of_children 7 1 1 c_8_5 c_8_6 c_8_7 c_8_8 c_8_9
  have c_9_2 : chk 9 2 2 = true := chk_of_children 7 2 2 c_8_10 c_8_11 c_8_12 c_8_13 c_8_14
  have c_9_4 : chk 9 4 4 = true := chk_of_children 7 4 4 c_8_20 c_8_21 c_8_22 c_8_23 c_8_24
  have c_9_9 : chk 9 9 5 = true := chk_of_children 7 9 5 c_8_45 c_8_46 c_8_47 c_8_48 c_8_49
  have c_9_24 : chk 9 24 8 = true := chk_of_children 7 24 8 c_8_120 c_8_121 c_8_122 c_8_123 c_8_124
  have c_9_119 : chk 9 119 11 = true := chk_of_children 7 119 11 c_8_595 c_8_596 c_8_597 c_8_598 c_8_599
  have c_10_0 : chk 10 0 0 = true := chk_of_children 8 0 0 c_9_0 c_9_1 c_9_2 c_9_3 c_9_4
  have c_10_1 : chk 10 1 1 = true := chk_of_children 8 1 1 c_9_5 c_9_6 c_9_7 c_9_8 c_9_9
  have c_10_2 : chk 10 2 2 = true := chk_of_children 8 2 2 c_9_10 c_9_11 c_9_12 c_9_13 c_9_14
  have c_10_3 : chk 10 3 3 = true := chk_of_children 8 3 3 c_9_15 c_9_16 c_9_17 c_9_18 c_9_19
  have c_10_4 : chk 10 4 4 = true := chk_of_children 8 4 4 c_9_20 c_9_21 c_9_22 c_9_23 c_9_24
  have c_10_5 : chk 10 5 1 = true := chk_of_children 8 5 1 c_9_25 c_9_26 c_9_27 c_9_28 c_9_29
  have c_10_6 : chk 10 6 2 = true := chk_of_children 8 6 2 c_9_30 c_9_31 c_9_32 c_9_33 c_9_34
  have c_10_9 : chk 10 9 5 = true := chk_of_children 8 9 5 c_9_45 c_9_46 c_9_47 c_9_48 c_9_49
  have c_10_10 : chk 10 10 2 = true := chk_of_children 8 10 2 c_9_50 c_9_51 c_9_52 c_9_53 c_9_54
  have c_10_12 : chk 10 12 4 = true := chk_of_children 8 12 4 c_9_60 c_9_61 c_9_62 c_9_63 c_9_64
  have c_10_14 : chk 10 14 6 = true := chk_of_children 8 14 6 c_9_70 c_9_71 c_9_72 c_9_73 c_9_74
  have c_10_19 : chk 10 19 7 = true := chk_of_children 8 19 7 c_9_95 c_9_96 c_9_97 c_9_98 c_9_99
  have c_10_23 : chk 10 23 7 = true := chk_of_children 8 23 7 c_9_115 c_9_116 c_9_117 c_9_118 c_9_119
  have c_10_24 : chk 10 24 8 = true := chk_of_children 8 24 8 c_9_120 c_9_121 c_9_122 c_9_123 c_9_124
  have c_10_33 : chk 10 33 5 = true := chk_of_children 8 33 5 c_9_165 c_9_166 c_9_167 c_9_168 c_9_169
  have c_10_38 : chk 10 38 6 = true := chk_of_children 8 38 6 c_9_190 c_9_191 c_9_192 c_9_193 c_9_194
  have c_10_42 : chk 10 42 6 = true := chk_of_children 8 42 6 c_9_210 c_9_211 c_9_212 c_9_213 c_9_214
  have c_10_43 : chk 10 43 7 = true := chk_of_children 8 43 7 c_9_215 c_9_216 c_9_217 c_9_218 c_9_219
  have c_10_48 : chk 10 48 8 = true := chk_of_children 8 48 8 c_9_240 c_9_241 c_9_242 c_9_243 c_9_244
  have c_10_72 : chk 10 72 8 = true := chk_of_children 8 72 8 c_9_360 c_9_361 c_9_362 c_9_363 c_9_364
  have c_10_73 : chk 10 73 9 = true := chk_of_children 8 73 9 c_9_365 c_9_366 c_9_367 c_9_368 c_9_369
  have c_11_0 : chk 11 0 0 = true := chk_of_children 9 0 0 c_10_0 c_10_1 c_10_2 c_10_3 c_10_4
  have c_11_1 : chk 11 1 1 = true := chk_of_children 9 1 1 c_10_5 c_10_6 c_10_7 c_10_8 c_10_9
  have c_11_2 : chk 11 2 2 = true := chk_of_children 9 2 2 c_10_10 c_10_11 c_10_12 c_10_13 c_10_14
  have c_11_3 : chk 11 3 3 = true := chk_of_children 9 3 3 c_10_15 c_10_16 c_10_17 c_10_18 c_10_19
  have c_11_4 : chk 11 4 4 = true := chk_of_children 9 4 4 c_10_20 c_10_21 c_10_22 c_10_23 c_10_24
  have c_11_5 : chk 11 5 1 = true := chk_of_children 9 5 1 c_10_25 c_10_26 c_10_27 c_10_28 c_10_29
  have c_11_6 : chk 11 6 2 = true := chk_of_children 9 6 2 c_10_30 c_10_31 c_10_32 c_10_33 c_10_34
  have c_11_7 : chk 11 7 3 = true := chk_of_children 9 7 3 c_10_35 c_10_36 c_10_37 c_10_38 c_10_39
  have c_11_8 : chk 11 8 4 = true := chk_of_children 9 8 4 c_10_40 c_10_41 c_10_42 c_10_43 c_10_44
  have c_11_9 : chk 11 9 5 = true := chk_of_children 9 9 5 c_10_45 c_10_46 c_10_47 c_10_48 c_10_49
  have c_11_10 : chk 11 10 2 = true := chk_of_children 9 10 2 c_10_50 c_10_51 c_10_52 c_10_53 c_10_54
  have c_11_11 : chk 11 11 3 = true := chk_of_children 9 11 3 c_10_55 c_10_56 c_10_57 c_10_58 c_10_59
  have c_11_12 : chk 11 12 4 = true := chk_of_children 9 12 4 c_10_60 c_10_61 c_10_62 c_10_63 c_10_64
  have c_11_14 : chk 11 14 6 = true := chk_of_children 9 14 6 c_10_70 c_10_71 c_10_72 c_10_73 c_10_74
  have c_11_15 : chk 11 15 3 = true := chk_of_children 9 15 3 c_10_75 c_10_76 c_10_77 c_10_78 c_10_79
  have c_11_16 : chk 11 16 4 = true := chk_of_children 9 16 4 c_10_80 c_10_81 c_10_82 c_10_83 c_10_84
  have c_11_17 : chk 11 17 5 = true := chk_of_children 9 17 5 c_10_85 c_10_86 c_10_87 c_10_88 c_10_89
  have c_11_19 : chk 11 19 7 = true := chk_of_children 9 19 7 c_10_95 c_10_96 c_10_97 c_10_98 c_10_99
  have c_11_20 : chk 11 20 4 = true := chk_of_children 9 20 4 c_10_100 c_10_101 c_10_102 c_10_103 c_10_104
  have c_11_22 : chk 11 22 6 = true := chk_of_children 9 22 6 c_10_110 c_10_111 c_10_112 c_10_113 c_10_114
  have c_11_24 : chk 11 24 8 = true := chk_of_children 9 24 8 c_10_120 c_10_121 c_10_122 c_10_123 c_10_124
  have c_12_0 : chk 12 0 0 = true := chk_of_children 10 0 0 c_11_0 c_11_1 c_11_2 c_11_3 c_11_4
  have c_12_1 : chk 12 1 1 = true := chk_of_children 10 1 1 c_11_5 c_11_6 c_11_7 c_11_8 c_11_9
  have c_12_2 : chk 12 2 2 = true := chk_of_children 10 2 2 c_11_10 c_11_11 c_11_12 c_11_13 c_11_14
  have c_12_3 : chk 12 3 3 = true := chk_of_children 10 3 3 c_11_15 c_11_16 c_11_17 c_11_18 c_11_19
  have c_12_4 : chk 12 4 4 = true := chk_of_children 10 4 4 c_11_20 c_11_21 c_11_22 c_11_23 c_11_24
  have c_12_5 : chk 12 5 1 = true := chk_of_children 10 5 1 c_11_25 c_11_26 c_11_27 c_11_28 c_11_29
  have c_12_6 : chk 12 6 2 = true := chk_of_children 10 6 2 c_11_30 c_11_31 c_11_32 c_11_33 c_11_34
  have c_13_0 : chk 13 0 0 = true := chk_of_children 11 0 0 c_12_0 c_12_1 c_12_2 c_12_3 c_12_4
  have c_13_1 : chk 13 1 1 = true := chk_of_children 11 1 1 c_12_5 c_12_6 c_12_7 c_12_8 c_12_9
  exact chk_of_children 12 0 0 c_13_0 c_13_1 c_13_2 c_13_3 c_13_4

theorem five_four (N : ℕ) : 4 * padicValNat 5 (Nat.factorial N) = N - ds N := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have := sub_one_mul_padicValNat_factorial (p := 5) N
  simpa [ds] using this

theorem v25 (N : ℕ) : padicValNat 5 (Nat.factorial N) ≤ padicValNat 2 (Nat.factorial N) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [padicValNat_factorial (p := 5) (b := N + 1) (Nat.lt_succ_of_le (Nat.log_le_self 5 N)),
    padicValNat_factorial (p := 2) (b := N + 1) (Nat.lt_succ_of_le (Nat.log_le_self 2 N))]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.div_le_div_left (Nat.pow_le_pow_left (by norm_num) i) (by positivity)

theorem dvd_of_le4 (N e : ℕ) (h : 4 * e ≤ N - ds N) : 10 ^ e ∣ Nat.factorial N := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h5 : e ≤ padicValNat 5 (Nat.factorial N) := by have := five_four N; omega
  have hne : Nat.factorial N ≠ 0 := Nat.factorial_ne_zero N
  have d5 : 5 ^ e ∣ Nat.factorial N := (padicValNat_dvd_iff_le hne).2 h5
  have d2 : 2 ^ e ∣ Nat.factorial N := (padicValNat_dvd_iff_le hne).2 (h5.trans (v25 N))
  rw [show (10 : ℕ) ^ e = 2 ^ e * 5 ^ e by rw [← mul_pow]; norm_num]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow _ _ (by norm_num)) d2 d5

theorem le4_of_dvd (N e : ℕ) (h : 10 ^ e ∣ Nat.factorial N) : 4 * e ≤ N - ds N := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have d5 : 5 ^ e ∣ Nat.factorial N := (pow_dvd_pow_of_dvd (by norm_num : (5 : ℕ) ∣ 10) e).trans h
  have h1 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero N)).1 d5
  have h2 := five_four N
  omega

theorem ds_le : ∀ D N, N < 5 ^ D → ds N ≤ 4 * D := by
  intro D
  induction D with
  | zero =>
    intro N h
    have h0 : N = 0 := by simpa using h
    rw [h0, ds_zero]
  | succ D ih =>
    intro N h
    rw [ds_step]
    have h1 : N / 5 < 5 ^ D := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact h
    have h2 := ih _ h1
    omega

theorem lin_all : ∀ (l : List (ℕ × ℕ)) (k : ℕ), (∀ p ∈ l, 4 * SH ≤ p.1 * p.2) →
    4 * SH * Sl l k ≤ k * (l.map Prod.snd).sum
  | [], k, _ => by simp [Sl]
  | (a, i) :: t, k, h => by
    have h1 := lin_le a i k (h (a, i) (by simp))
    have h2 := lin_all t k (fun p hp => h p (by simp [hp]))
    simp only [Sl, List.map_cons, List.sum_cons] at h2 ⊢
    nlinarith

theorem TLsum : (TL.map Prod.snd).sum + 11694 = SH := by decide +kernel

theorem FD : ∀ D, 14 ≤ D → SH * (4 * (D + 1)) ≤ 11694 * (5 ^ D - 9) + SH := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => decide +kernel
  | succ D hD ih =>
    have h5 : 6103515625 ≤ 5 ^ D :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 5 > 0) hD)
    rw [pow_succ]
    generalize 5 ^ D = X at *
    unfold SH at *
    omega

theorem tail_one (D : ℕ) (hD : 14 ≤ D) (N : ℕ) (h1 : 5 ^ D ≤ N) (h2 : N < 5 ^ (D + 1)) : good N := by
  have hds := ds_le (D + 1) N h2
  have hF := FD D hD
  have h5 : 6103515625 ≤ 5 ^ D :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 5 > 0) hD)
  have hlin := lin_all TL (N - 9) hTL
  have hs := TLsum
  unfold good
  rw [S_eq]
  generalize Sl TL (N - 9) = T at *
  generalize (TL.map Prod.snd).sum = M at *
  generalize 5 ^ D = X at *
  have e1 : N - 8 = (N - 9) + 1 := by omega
  have e2 : (N - 9) * M + (N - 9) * 11694 = (N - 9) * SH := by rw [← mul_add, hs]
  have e3 : 11694 * (X - 9) ≤ 11694 * (N - 9) := Nat.mul_le_mul_left _ (by omega)
  have e4 : SH * ds N ≤ SH * (4 * (D + 1)) := Nat.mul_le_mul_left _ hds
  have hgoal : SH * (ds N + 4 * T) ≤ SH * ((N - 9) + 1) := by nlinarith
  rw [e1]
  exact Nat.le_of_mul_le_mul_left hgoal SH_pos

theorem tail_le : ∀ D, 14 ≤ D → ∀ N, 5 ^ 14 ≤ N → N < 5 ^ (D + 1) → good N := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => intro N h1 h2; exact tail_one 14 le_rfl N h1 h2
  | succ D hD ih =>
    intro N h1 h2
    by_cases h : N < 5 ^ (D + 1)
    · exact ih N h1 h
    · exact tail_one (D + 1) (by omega) N (by omega) h2

theorem tail (N : ℕ) (h : 5 ^ 14 ≤ N) : good N :=
  tail_le (N + 14) (by omega) N h
    (lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem goodAll (N : ℕ) (h : 10 ≤ N) : good N := by
  by_cases hN : N < 5 ^ 14
  · have := chk_sound 14 0 0 cert ds_zero.symm N hN (by simpa using h)
    simpa using this
  · exact tail N (by omega)

theorem V31 (k : ℕ) (hk : 0 < k) : 10 ^ (2 + (AL.map (fun d => k / d)).sum) ∣ Nat.factorial (k + 9) := by
  apply dvd_of_le4
  have := goodAll (k + 9) (by omega)
  unfold good S at this
  simp only [Nat.add_sub_cancel] at this
  omega

theorem take_sum_le (m k : ℕ) : ((AL.take m).map (fun d => k / d)).sum ≤ (AL.map (fun d => k / d)).sum := by
  rw [List.map_take]
  have := List.sum_take_add_sum_drop (AL.map (fun d => k / d)) m
  omega

theorem Vtake (m k : ℕ) (hk : 0 < k) :
    10 ^ (2 + ((AL.take m).map (fun d => k / d)).sum) ∣ Nat.factorial (k + 9) :=
  (pow_dvd_pow 10 (by have := take_sum_le m k; omega)).trans (V31 k hk)

theorem take_step : ∀ m, m < 31 → AL.take (m + 1) = AL.take m ++ [AL.getD m 0] := by decide +kernel

def dsf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => n % 5 + dsf f (n / 5)

theorem dsf_eq : ∀ f n, n < 5 ^ f → dsf f n = ds n := by
  intro f
  induction f with
  | zero =>
    intro n h
    have h0 : n = 0 := by simpa using h
    rw [h0, ds_zero]; rfl
  | succ f ih =>
    intro n h
    have h1 : n / 5 < 5 ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact h
    rw [ds_step n, ← ih _ h1]
    rfl

def WK : List ℕ := [5, 15, 115, 240, 240, 490, 990, 2490, 7490, 15440, 31110, 33990, 78115, 78115, 156240,
  342240, 356240, 717490, 1484340, 1562490, 7968740, 8906160, 10781190, 18905490, 46093680, 46405590,
  58202490, 97656240, 233124865, 244124340, 712498464]

theorem wit_check : ∀ m, m < 31 →
    (WK.getD m 0 + 9) - dsf 20 (WK.getD m 0 + 9) <
      4 * (2 + ((AL.take m).map (fun d => WK.getD m 0 / d)).sum + WK.getD m 0 / (AL.getD m 0 - 1)) := by
  decide +kernel

theorem wit_facts : ∀ m, m < 31 → 0 < WK.getD m 0 ∧ WK.getD m 0 + 9 < 5 ^ 20 ∧ 2 ≤ AL.getD m 0 := by
  decide +kernel

def T (m : ℕ) : Set ℕ := {x : ℕ | 0 < x ∧ ∀ k : ℕ, 0 < k →
  10 ^ (2 + ((AL.take m ++ [x]).map (fun d => k / d)).sum) ∣ (k + 9).factorial}

theorem mem_T (m : ℕ) (hm : m < 31) : AL.getD m 0 ∈ T m := by
  refine ⟨by have := (wit_facts m hm).2.2; omega, fun k hk => ?_⟩
  rw [← take_step m hm]
  exact Vtake (m + 1) k hk

theorem not_mem_T (m : ℕ) (hm : m < 31) (x : ℕ) (hx : x < AL.getD m 0) : x ∉ T m := by
  rintro ⟨hx0, hv⟩
  obtain ⟨hk0, hk5, ha2⟩ := wit_facts m hm
  have hw := wit_check m hm
  generalize WK.getD m 0 = k at *
  generalize AL.getD m 0 = a at *
  have h1 := le4_of_dvd _ _ (hv k hk0)
  rw [List.map_append, List.sum_append] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  rw [dsf_eq 20 _ hk5] at hw
  have h2 : k / (a - 1) ≤ k / x := Nat.div_le_div_left (by omega) hx0
  omega

theorem sInf_T (m : ℕ) (hm : m < 31) : sInf (T m) = AL.getD m 0 := by
  have hmem := mem_T m hm
  have h1 : sInf (T m) ∈ T m := Nat.sInf_mem ⟨_, hmem⟩
  have h2 : sInf (T m) ≤ AL.getD m 0 := Nat.sInf_le hmem
  rcases h2.lt_or_eq with h | h
  · exact absurd h1 (not_mem_T m hm _ h)
  · exact h

theorem f_eq : ∀ m, m ≤ 31 → OMA.S_oeis_a218976.f m = AL.take m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [OMA.S_oeis_a218976.f, ih (by omega)]
    show AL.take m ++ [sInf (T m)] = AL.take (m + 1)
    rw [sInf_T m (by omega), take_step m (by omega)]

theorem a31 : OMA.S_oeis_a218976.a 31 = 356249233 := by
  unfold OMA.S_oeis_a218976.a
  rw [f_eq 31 le_rfl]
  rfl

end A218

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a218976.main) := by
  intro h
  have h31 := h 31 (by norm_num) (by norm_num)
  rw [A218.a31] at h31
  norm_num at h31
