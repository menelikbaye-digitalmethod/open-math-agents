import OMAStatements.S_oeis_a280051
import Mathlib

namespace OMA.Proof_oeis_a280051

open OMA.S_oeis_a280051

private lemma digits_getD_eq {n : ℕ} (hn : 2 ≤ n) :
    ∀ (i m : ℕ), (Nat.digits n m).getD i 0 = (m / n ^ i) % n
  | 0, m => by
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hm)]
      simp
  | i + 1, m => by
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hm)]
      simp only [List.getD_cons_succ]
      rw [digits_getD_eq hn i (m / n), Nat.div_div_eq_div_mul, ← pow_succ']

private lemma noCarry_iff {n : ℕ} (hn : 2 ≤ n) (s x : ℕ) :
    NoCarry n s x ↔ ∀ i : ℕ, (s / n ^ i) % n + (x / n ^ i) % n < n := by
  unfold NoCarry
  constructor <;> intro h i
  · have hi := h i
    rwa [digits_getD_eq hn i s, digits_getD_eq hn i x] at hi
  · rw [digits_getD_eq hn i s, digits_getD_eq hn i x]
    exact h i

private lemma noCarry_zero_left {n : ℕ} (hn : 2 ≤ n) (x : ℕ) : NoCarry n 0 x := by
  rw [noCarry_iff hn]
  intro i
  simp only [Nat.zero_div, Nat.zero_mod, zero_add]
  exact Nat.mod_lt _ (by omega)

private lemma noCarry_step {n : ℕ} (hn : 2 ≤ n) (s x : ℕ) :
    NoCarry n s x ↔ s % n + x % n < n ∧ NoCarry n (s / n) (x / n) := by
  rw [noCarry_iff hn, noCarry_iff hn]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 0
    · intro i
      have hi := h (i + 1)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi
  · rintro ⟨h0, h1⟩ i
    cases i with
    | zero => simpa using h0
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact h1 i

private def leastNoCarryAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, t => t
  | fuel + 1, s, t =>
    if s = 0 then t
    else
      if s % n + t % n < n then
        let hi := leastNoCarryAux n fuel (s / n) (t / n)
        if hi = t / n then t else hi * n
      else
        leastNoCarryAux n fuel (s / n) (t / n + 1) * n

private lemma leastNoCarryAux_spec {n : ℕ} (hn : 2 ≤ n) :
    ∀ (fuel s t : ℕ), s < 2 ^ fuel →
      t ≤ leastNoCarryAux n fuel s t ∧
      NoCarry n s (leastNoCarryAux n fuel s t) ∧
      ∀ y : ℕ, t ≤ y → NoCarry n s y → leastNoCarryAux n fuel s t ≤ y := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t hs
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    refine ⟨le_rfl, noCarry_zero_left hn t, fun y hy _ => hy⟩
  | succ fuel ih =>
    intro s t hs
    unfold leastNoCarryAux
    split_ifs with hs0 hsum
    · subst hs0
      exact ⟨le_rfl, noCarry_zero_left hn t, fun y hy _ => hy⟩
    · have hs' : s / n < 2 ^ fuel := by
        have h1 : 2 * (s / n) ≤ n * (s / n) := Nat.mul_le_mul_right _ hn
        have h2 : n * (s / n) ≤ s := Nat.mul_div_le s n
        have h3 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      dsimp only
      set hi := leastNoCarryAux n fuel (s / n) (t / n)
      have ⟨hle, hnc, hmin⟩ := ih (s / n) (t / n) hs'
      split_ifs with hhi
      · change NoCarry n (s / n) hi at hnc
        rw [hhi] at hnc
        refine ⟨le_rfl, (noCarry_step hn s t).mpr ⟨hsum, hnc⟩, fun y hy _ => hy⟩
      · have hlt : t / n + 1 ≤ hi := by omega
        have hpos : 0 < n := by omega
        refine ⟨?_, ?_, ?_⟩
        · have ht : t = n * (t / n) + t % n := (Nat.div_add_mod t n).symm
          have hmod : t % n < n := Nat.mod_lt t hpos
          have hmul : (t / n + 1) * n ≤ hi * n := Nat.mul_le_mul_right n hlt
          nlinarith
        · rw [noCarry_step hn]
          refine ⟨?_, ?_⟩
          · rw [Nat.mul_mod_left, add_zero]
            exact Nat.mod_lt s hpos
          · rwa [Nat.mul_div_cancel hi hpos]
        · intro y hy hncy
          have hy' := (noCarry_step hn s y).mp hncy
          have hdiv : t / n ≤ y / n := Nat.div_le_div_right hy
          have hhi_le : hi ≤ y / n := hmin (y / n) hdiv hy'.2
          calc hi * n ≤ (y / n) * n := Nat.mul_le_mul_right n hhi_le
            _ ≤ y := by rw [mul_comm]; exact Nat.mul_div_le y n
    · have hs' : s / n < 2 ^ fuel := by
        have h1 : 2 * (s / n) ≤ n * (s / n) := Nat.mul_le_mul_right _ hn
        have h2 : n * (s / n) ≤ s := Nat.mul_div_le s n
        have h3 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      set hi := leastNoCarryAux n fuel (s / n) (t / n + 1)
      have ⟨hle, hnc, hmin⟩ := ih (s / n) (t / n + 1) hs'
      have hpos : 0 < n := by omega
      refine ⟨?_, ?_, ?_⟩
      · have ht : t = n * (t / n) + t % n := (Nat.div_add_mod t n).symm
        have hmod : t % n < n := Nat.mod_lt t hpos
        have hmul : (t / n + 1) * n ≤ hi * n := Nat.mul_le_mul_right n hle
        nlinarith
      · rw [noCarry_step hn]
        refine ⟨?_, ?_⟩
        · rw [Nat.mul_mod_left, add_zero]
          exact Nat.mod_lt s hpos
        · rwa [Nat.mul_div_cancel hi hpos]
      · intro y hy hncy
        have hy' := (noCarry_step hn s y).mp hncy
        have hdiv : t / n ≤ y / n := Nat.div_le_div_right hy
        have hne : t / n ≠ y / n := by
          intro heq
          have ht : t = n * (t / n) + t % n := (Nat.div_add_mod t n).symm
          have hy_eq : y = n * (y / n) + y % n := (Nat.div_add_mod y n).symm
          rw [heq] at ht
          have hmod_le : t % n ≤ y % n := by omega
          omega
        have hdiv_succ : t / n + 1 ≤ y / n := by omega
        have hhi_le : hi ≤ y / n := hmin (y / n) hdiv_succ hy'.2
        calc hi * n ≤ (y / n) * n := Nat.mul_le_mul_right n hhi_le
          _ ≤ y := by rw [mul_comm]; exact Nat.mul_div_le y n

private lemma exists_next {n : ℕ} (hn : 2 ≤ n) (C S : ℕ) :
    ∃ y : ℕ, C < y ∧ NoCarry n S y := by
  have ⟨hle, hnc, _⟩ := leastNoCarryAux_spec hn S S (C + 1) Nat.lt_two_pow_self
  exact ⟨leastNoCarryAux n S S (C + 1), by omega, hnc⟩

private def cap60 : ℕ := 1152921504606846976

private lemma cap60_eq : cap60 = 2 ^ 60 := by decide

private def nextComp (n prev_c s : ℕ) : ℕ :=
  leastNoCarryAux n 60 s (prev_c + 1)

private def stComp (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := stComp n k
    let x := nextComp n p.1 p.2
    (x, p.2 + x)

private lemma stComp_snd_mono (n : ℕ) :
    ∀ {k1 k2 : ℕ}, k1 ≤ k2 → (stComp n k1).2 ≤ (stComp n k2).2 := by
  intro k1 k2 h
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    simp only [stComp]
    omega

private lemma stComp_eq_st {n : ℕ} (hn : 2 ≤ n) {K : ℕ} (hK : (stComp n K).2 < cap60) :
    ∀ k ≤ K, stComp n k = st n k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk_eq : stComp n k = st n k := ih (by omega)
    have hs_lt : (st n k).2 < 2 ^ 60 := by
      rw [← hk_eq, ← cap60_eq]
      exact lt_of_le_of_lt (stComp_snd_mono n (by omega : k ≤ K)) hK
    have ⟨hle, hnc, hmin⟩ := leastNoCarryAux_spec hn 60 (st n k).2 ((st n k).1 + 1) hs_lt
    set x := leastNoCarryAux n 60 (st n k).2 ((st n k).1 + 1)
    have hx_mem : x ∈ {y : ℕ | (st n k).1 < y ∧ NoCarry n (st n k).2 y} :=
      ⟨by omega, hnc⟩
    have hx_eq : x = sInf {y : ℕ | (st n k).1 < y ∧ NoCarry n (st n k).2 y} := by
      apply le_antisymm
      · exact le_csInf ⟨x, hx_mem⟩ fun y hy => hmin y (Nat.succ_le_of_lt hy.1) hy.2
      · exact Nat.sInf_le hx_mem
    simp only [stComp, nextComp, st, hk_eq]
    change (x, (st n k).2 + x) = _
    rw [hx_eq]

private def stTableAux (n : ℕ) : ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, cur => [cur]
  | k + 1, cur =>
    let x := nextComp n cur.1 cur.2
    cur :: stTableAux n k (x, cur.2 + x)

private def stTable (n len : ℕ) : List (ℕ × ℕ) :=
  stTableAux n len (0, 0)

private lemma stTableAux_getD (n : ℕ) :
    ∀ (len m j : ℕ), j ≤ len →
      (stTableAux n len (stComp n m)).getD j (0, 0) = stComp n (m + j)
  | 0, m, 0, _ => by simp [stTableAux]
  | 0, _, j + 1, h => by omega
  | len + 1, m, 0, _ => by simp [stTableAux]
  | len + 1, m, j + 1, h => by
    simp only [stTableAux, List.getD_cons_succ]
    change (stTableAux n len (stComp n (m + 1))).getD j (0, 0) = stComp n (m + (j + 1))
    rw [stTableAux_getD n len (m + 1) j (by omega)]
    congr 1
    omega

private lemma stTable_getD (n len j : ℕ) (hj : j ≤ len) :
    (stTable n len).getD j (0, 0) = stComp n j := by
  simpa [stTable, stComp] using stTableAux_getD n len 0 j hj

private lemma noCarry_shift {n : ℕ} (hn : 2 ≤ n) :
    ∀ (b S x : ℕ),
      NoCarry n (S * n ^ b + (n ^ b - 1)) x ↔ n ^ b ∣ x ∧ NoCarry n S (x / n ^ b) := by
  intro b
  induction b with
  | zero =>
    intro S x
    simp
  | succ b ih =>
    intro S x
    have hpos : 0 < n := by omega
    have hnb_pos : 1 ≤ n ^ b := Nat.one_le_pow b n hpos
    have hdecomp : S * n ^ (b + 1) + (n ^ (b + 1) - 1) =
        (S * n ^ b + (n ^ b - 1)) * n + (n - 1) := by
      have h1 : n ^ (b + 1) = n ^ b * n := pow_succ n b
      rw [h1]
      zify [hnb_pos, hpos, Nat.one_le_pow (b + 1) n hpos,
        show 1 ≤ n ^ b * n from Nat.mul_pos hnb_pos hpos]
      ring
    rw [hdecomp, noCarry_step hn]
    have hmod : ((S * n ^ b + (n ^ b - 1)) * n + (n - 1)) % n = n - 1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv : ((S * n ^ b + (n ^ b - 1)) * n + (n - 1)) / n =
        S * n ^ b + (n ^ b - 1) := by
      rw [mul_comm (S * n ^ b + (n ^ b - 1)) n, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt (by omega : n - 1 < n), add_zero]
    rw [hmod, hdiv, ih S (x / n)]
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    constructor
    · rintro ⟨h1, ⟨k, hk⟩, hnc⟩
      have hx0 : x % n = 0 := by omega
      refine ⟨⟨k, ?_⟩, hnc⟩
      have hxn : n * (x / n) = x := by
        have := Nat.div_add_mod x n
        omega
      calc x = n * (x / n) := hxn.symm
        _ = n * (n ^ b * k) := by rw [hk]
        _ = n ^ (b + 1) * k := by rw [pow_succ', mul_assoc]
    · rintro ⟨⟨k, hk⟩, hnc⟩
      have hx_eq : x = n * (n ^ b * k) := by rw [hk, pow_succ', mul_assoc]
      have hx_mod : x % n = 0 := by rw [hx_eq, Nat.mul_mod_right]
      have hx_div : x / n = n ^ b * k := by rw [hx_eq, Nat.mul_div_cancel_left _ hpos]
      refine ⟨by omega, ⟨k, hx_div⟩, hnc⟩

private lemma sInf_shift {n : ℕ} (hn : 2 ≤ n) (b C S : ℕ) :
    sInf {x : ℕ | C * n ^ b < x ∧ NoCarry n (S * n ^ b + (n ^ b - 1)) x} =
      sInf {y : ℕ | C < y ∧ NoCarry n S y} * n ^ b := by
  set nb := n ^ b
  have hnb_pos : 0 < nb := Nat.pow_pos (by omega)
  set A := {y : ℕ | C < y ∧ NoCarry n S y}
  set B := {x : ℕ | C * nb < x ∧ NoCarry n (S * nb + (nb - 1)) x}
  have hAne : A.Nonempty := exists_next hn C S
  set y0 := sInf A
  have hy0_mem : y0 ∈ A := Nat.sInf_mem hAne
  have hmem : y0 * nb ∈ B := by
    refine ⟨Nat.mul_lt_mul_of_pos_right hy0_mem.1 hnb_pos, ?_⟩
    rw [noCarry_shift hn]
    refine ⟨dvd_mul_left nb y0, ?_⟩
    rw [Nat.mul_div_cancel y0 hnb_pos]
    exact hy0_mem.2
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf ⟨y0 * nb, hmem⟩ ?_
    intro x hx
    have hshift := (noCarry_shift hn b S x).mp hx.2
    rcases hshift.1 with ⟨k, rfl⟩
    have hdiv : nb * k / nb = k := Nat.mul_div_cancel_left k hnb_pos
    have hnc_k : NoCarry n S k := by
      have h2 := hshift.2
      rwa [hdiv] at h2
    have hlt_k : C < k := by
      have hmul : C * nb < k * nb := by simpa [mul_comm] using hx.1
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hy0_le : y0 ≤ k := Nat.sInf_le ⟨hlt_k, hnc_k⟩
    calc y0 * nb ≤ k * nb := Nat.mul_le_mul_right nb hy0_le
      _ = nb * k := mul_comm k nb

private lemma st_shift {n p b k1 : ℕ} (hn : 2 ≤ n)
    (hc : (st n (k1 + p)).1 = (st n k1).1 * n ^ b)
    (hs : (st n (k1 + p)).2 = (st n k1).2 * n ^ b + (n ^ b - 1)) :
    ∀ j : ℕ,
      (st n (k1 + j + p)).1 = (st n (k1 + j)).1 * n ^ b ∧
      (st n (k1 + j + p)).2 = (st n (k1 + j)).2 * n ^ b + (n ^ b - 1) := by
  intro j
  induction j with
  | zero => exact ⟨hc, hs⟩
  | succ j ih =>
    have heq1 : k1 + (j + 1) + p = (k1 + j + p) + 1 := by omega
    have heq2 : k1 + (j + 1) = (k1 + j) + 1 := by omega
    rw [heq1, heq2]
    have hfst : (st n ((k1 + j + p) + 1)).1 = (st n ((k1 + j) + 1)).1 * n ^ b := by
      simp only [st]
      rw [ih.1, ih.2]
      exact sInf_shift hn b (st n (k1 + j)).1 (st n (k1 + j)).2
    refine ⟨hfst, ?_⟩
    show (st n (k1 + j + p)).2 + (st n ((k1 + j + p) + 1)).1 =
      ((st n (k1 + j)).2 + (st n ((k1 + j) + 1)).1) * n ^ b + (n ^ b - 1)
    rw [ih.2, hfst]
    ring

private lemma c_shift {n p b k1 : ℕ} (hn : 2 ≤ n)
    (hc : (st n (k1 + p)).1 = (st n k1).1 * n ^ b)
    (hs : (st n (k1 + p)).2 = (st n k1).2 * n ^ b + (n ^ b - 1)) :
    ∀ k : ℕ, k1 ≤ k → c n (k + p) = c n k * n ^ b := by
  intro k hk
  have h := (st_shift hn hc hs (k - k1)).1
  have hk_eq : k1 + (k - k1) = k := by omega
  simpa [c, hk_eq] using h

private lemma c_pos {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) : 0 < c n k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hne : {x : ℕ | (st n k').1 < x ∧ NoCarry n (st n k').2 x}.Nonempty :=
    exists_next hn (st n k').1 (st n k').2
  have hmem := Nat.sInf_mem hne
  change 0 < sInf {x : ℕ | (st n k').1 < x ∧ NoCarry n (st n k').2 x}
  exact lt_of_le_of_lt (Nat.zero_le _) hmem.1

private lemma c_shift_mul {n p b K : ℕ}
    (hrec : ∀ k : ℕ, K ≤ k → c n (k + p) = c n k * n ^ b) :
    ∀ (m k : ℕ), K ≤ k → c n (k + m * p) = c n k * n ^ (m * b) := by
  intro m
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    have heq : k + (m + 1) * p = (k + m * p) + p := by ring
    rw [heq, hrec (k + m * p) (by omega), ih k hk, mul_assoc, ← pow_add,
      show m * b + b = (m + 1) * b by ring]

private lemma ord_eq {n p b k1 : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (hk1 : 1 ≤ k1)
    (hrec : ∀ k : ℕ, k1 ≤ k → c n (k + p) = c n k * n ^ b)
    (hmin : ∀ q : ℕ, 0 < q → q < p → p ∣ q * b →
      ∃ r : ℕ, c n (k1 + r + q) ≠ c n (k1 + r) * n ^ (q * b / p)) :
    ord n = p := by
  unfold ord
  set S := {q : ℕ | 0 < q ∧ ∃ k0' b' : ℕ, ∀ k, k0' < k → c n (k + q) = c n k * n ^ b'}
  have hp_mem : p ∈ S := ⟨hp, k1, b, fun k hk => hrec k (by omega)⟩
  apply le_antisymm
  · exact Nat.sInf_le hp_mem
  · refine le_csInf ⟨p, hp_mem⟩ ?_
    rintro q ⟨hq_pos, k0', b', hq⟩
    by_contra hlt
    have hqp : q < p := by omega
    set K := max k1 (k0' + 1)
    have hK_p : ∀ m k, K ≤ k → c n (k + m * p) = c n k * n ^ (m * b) :=
      c_shift_mul fun k hk => hrec k (le_trans (le_max_left _ _) hk)
    have hK_q : ∀ m k, K ≤ k → c n (k + m * q) = c n k * n ^ (m * b') :=
      c_shift_mul fun k hk => hq k (lt_of_lt_of_le (Nat.lt_succ_self k0') (le_trans (le_max_right _ _) hk))
    have h1 := hK_p q K le_rfl
    have h2 := hK_q p K le_rfl
    rw [mul_comm q p] at h1
    have heq_mul : c n K * n ^ (q * b) = c n K * n ^ (p * b') := h1.symm.trans h2
    have hcK_pos : 0 < c n K := c_pos hn (le_trans hk1 (le_max_left _ _))
    have hpow_eq : n ^ (q * b) = n ^ (p * b') := Nat.eq_of_mul_eq_mul_left hcK_pos heq_mul
    have hmul_eq : q * b = p * b' := Nat.pow_right_injective (by omega : 1 < n) hpow_eq
    have hdvd : p ∣ q * b := ⟨b', hmul_eq⟩
    have hb'_eq : q * b / p = b' := by rw [hmul_eq, Nat.mul_div_right b' hp]
    obtain ⟨r, hr⟩ := hmin q hq_pos hqp hdvd
    rw [hb'_eq] at hr
    set m := k0' + 1
    have hkm : k0' < k1 + r + m * p := by
      have : m ≤ m * p := Nat.le_mul_of_pos_right m hp
      omega
    have hstep_q := hq (k1 + r + m * p) hkm
    have hshift1 := c_shift_mul hrec m (k1 + r + q) (by omega)
    have hshift2 := c_shift_mul hrec m (k1 + r) (by omega)
    have hidx : k1 + r + m * p + q = k1 + r + q + m * p := by omega
    rw [hidx, hshift1, hshift2] at hstep_q
    have hstep_q' : c n (k1 + r + q) * n ^ (m * b) = (c n (k1 + r) * n ^ b') * n ^ (m * b) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hstep_q
    have hpow_pos : 0 < n ^ (m * b) := Nat.pow_pos (by omega)
    exact hr (Nat.eq_of_mul_eq_mul_right hpow_pos hstep_q')

private def anyBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | m + 1, f => f m || anyBelow m f

private def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | m + 1, f => f m && allBelow m f

private lemma allBelow_spec {m : ℕ} {f : ℕ → Bool} (h : allBelow m f = true) :
    ∀ i < m, f i = true := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1

private lemma anyBelow_spec {m : ℕ} {f : ℕ → Bool} (h : anyBelow m f = true) :
    ∃ i < m, f i = true := by
  induction m with
  | zero => simp [anyBelow] at h
  | succ m ih =>
    simp only [anyBelow, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨m, Nat.lt_succ_self m, h1⟩
    · rcases ih h2 with ⟨i, hi, hf⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hf⟩

private def checkBase (n p b k0 : ℕ) : Bool :=
  if p == 0 then false
  else
    let k1 := k0 + 1
    let len := k1 + p
    let tbl := stTable n len
    let getC := fun i => (tbl.getD i (0, 0)).1
    let getS := fun i => (tbl.getD i (0, 0)).2
    let nb := n ^ b
    decide (getS len < cap60) &&
    (getC len == getC k1 * nb) &&
    (getS len == getS k1 * nb + (nb - 1)) &&
    (k0 == 0 || getC (k0 + p) != getC k0 * nb) &&
    allBelow p fun q =>
      if q == 0 || (q * b) % p != 0 then true
      else
        let nbp := n ^ (q * b / p)
        anyBelow (p - q) fun r => getC (k1 + r + q) != getC (k1 + r) * nbp

private lemma checkBase_sound (n p b k0 : ℕ) (hn : 2 ≤ n) (h : checkBase n p b k0 = true) :
    ord n = p ∧
    (∀ k : ℕ, k0 < k → c n (k + p) = c n k * n ^ b) ∧
    (k0 = 0 ∨ c n (k0 + p) ≠ c n k0 * n ^ b) := by
  unfold checkBase at h
  by_cases hp0 : p = 0
  · simp [hp0] at h
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
  have hp_beq : (p == 0) = false := beq_false_of_ne hp0
  rw [hp_beq] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨hcap, hc_eq⟩, hs_eq⟩, hk0_check⟩, hord_check⟩
  set k1 := k0 + 1
  set len := k1 + p
  have hget_comp : ∀ j ≤ len, (stTable n len).getD j (0, 0) = stComp n j :=
    fun j hj => stTable_getD n len j hj
  have hcap' : (stComp n len).2 < cap60 := by
    rwa [hget_comp len le_rfl] at hcap
  have hget_st : ∀ j ≤ len, (stTable n len).getD j (0, 0) = st n j := fun j hj =>
    (hget_comp j hj).trans (stComp_eq_st hn hcap' j hj)
  have hc_st : (st n (k1 + p)).1 = (st n k1).1 * n ^ b := by
    simpa only [hget_st len le_rfl, hget_st k1 (by omega)] using hc_eq
  have hs_st : (st n (k1 + p)).2 = (st n k1).2 * n ^ b + (n ^ b - 1) := by
    simpa only [hget_st len le_rfl, hget_st k1 (by omega)] using hs_eq
  have hrec_k1 : ∀ k : ℕ, k1 ≤ k → c n (k + p) = c n k * n ^ b :=
    c_shift hn hc_st hs_st
  have hrec : ∀ k : ℕ, k0 < k → c n (k + p) = c n k * n ^ b :=
    fun k hk => hrec_k1 k (by omega)
  have hk0_min : k0 = 0 ∨ c n (k0 + p) ≠ c n k0 * n ^ b := by
    rcases hk0_check with h0 | hne
    · exact Or.inl h0
    · right
      simpa only [c, hget_st (k0 + p) (by omega), hget_st k0 (by omega)] using hne
  have hord : ord n = p := by
    refine ord_eq hn hp_pos (by omega : 1 ≤ k1) hrec_k1 ?_
    intro q hq_pos hqp hdvd
    have hq_chk := allBelow_spec hord_check q hqp
    have hcond : ¬ (q = 0 ∨ ¬ q * b % p = 0) := by
      rintro (h1 | h2)
      · omega
      · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
    rw [if_neg hcond] at hq_chk
    obtain ⟨r, hr_lt, hr_ne⟩ := anyBelow_spec hq_chk
    simp only [bne_iff_ne, ne_eq] at hr_ne
    refine ⟨r, ?_⟩
    simpa only [c, hget_st (k1 + r + q) (by omega), hget_st (k1 + r) (by omega)] using hr_ne
  exact ⟨hord, hrec, hk0_min⟩

private def pbData : List (ℕ × ℕ) :=
  [ (1, 1), (3, 2), (2, 1), (5, 2), (9, 3), (3, 1), (7, 2), (4, 1), (17, 4), (4, 1),
    (9, 2), (15, 3), (21, 4), (11, 2), (5, 1), (11, 2), (25, 4), (25, 4), (13, 2), (7, 1),
    (6, 1), (13, 2), (7, 1), (29, 4), (15, 2), (16, 2), (25, 3), (7, 1), (15, 2), (9, 1),
    (33, 4), (17, 2), (10, 1), (28, 3), (57, 6), (8, 1), (17, 2), (49, 5), (37, 4), (19, 2),
    (10, 1), (31, 3), (63, 6), (21, 2), (9, 1), (19, 2), (43, 4), (41, 4), (21, 2), (34, 3),
    (34, 3), (69, 6), (23, 2), (12, 1), (10, 1), (21, 2), (13, 1), (45, 4), (23, 2), (51, 4),
    (37, 3), (75, 6), (25, 2), (13, 1), (67, 5), (11, 1), (23, 2), (42, 3), (49, 4), (25, 2),
    (15, 1), (40, 3), (81, 6), (27, 2), (14, 1), (72, 5), (88, 6), (12, 1), (25, 2), (46, 3) ]

private def checkIndex (i : ℕ) : Bool :=
  let pb := pbData.getD i (0, 0)
  checkBase (i + 2) pb.1 pb.2 (k0Data.getD i 0)

private lemma checkChunk0 : allBelow 20 (fun i => checkIndex i) = true := by decide
private lemma checkChunk1 : allBelow 20 (fun i => checkIndex (i + 20)) = true := by decide
private lemma checkChunk2 : allBelow 20 (fun i => checkIndex (i + 40)) = true := by decide
set_option maxRecDepth 2000 in
private lemma checkChunk3 : allBelow 20 (fun i => checkIndex (i + 60)) = true := by decide

private lemma checkAll (i : ℕ) (hi : i < 80) : checkIndex i = true := by
  by_cases h1 : i < 20
  · exact allBelow_spec checkChunk0 i h1
  · by_cases h2 : i < 40
    · simpa [show i - 20 + 20 = i by omega] using allBelow_spec checkChunk1 (i - 20) (by omega)
    · by_cases h3 : i < 60
      · simpa [show i - 40 + 40 = i by omega] using allBelow_spec checkChunk2 (i - 40) (by omega)
      · simpa [show i - 60 + 60 = i by omega] using allBelow_spec checkChunk3 (i - 60) (by omega)

lemma main_proof :
    ∀ n : ℕ, 2 ≤ n → n < 82 →
      ∃ b : ℕ, (∀ k, k0Data.getD (n - 2) 0 < k → c n (k + ord n) = c n k * n ^ b) ∧
        (k0Data.getD (n - 2) 0 = 0 ∨
          c n (k0Data.getD (n - 2) 0 + ord n) ≠ c n (k0Data.getD (n - 2) 0) * n ^ b) := by
  intro n hn1 hn2
  have hi : n - 2 < 80 := by omega
  have hchk := checkAll (n - 2) hi
  unfold checkIndex at hchk
  have hn_eq : n - 2 + 2 = n := by omega
  rw [hn_eq] at hchk
  set pb := pbData.getD (n - 2) (0, 0)
  have ⟨hord, hrec, hmin⟩ := checkBase_sound n pb.1 pb.2 (k0Data.getD (n - 2) 0) hn1 hchk
  refine ⟨pb.2, ?_, ?_⟩
  · simpa only [hord] using hrec
  · simpa only [hord] using hmin

end OMA.Proof_oeis_a280051

theorem OMA.solution : type_of% @OMA.S_oeis_a280051.main :=
  OMA.Proof_oeis_a280051.main_proof
