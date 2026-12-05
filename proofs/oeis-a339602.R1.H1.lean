import OMAReductions.R_oeis_a339602_R1

open OMA.S_oeis_a339602

namespace XorEvenOccurrence

private def step (s : ℕ × ℕ) : ℕ × ℕ := (s.2, Nat.xor s.1 (reverseBits s.2) + 1)
private def state (n : ℕ) : ℕ × ℕ := (term n, term (n+1))

private theorem step_injective : Function.Injective step := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hb : b = d := congrArg Prod.fst h
  subst d
  have hc : Nat.xor a (reverseBits b) + 1 = Nat.xor c (reverseBits b) + 1 :=
    congrArg Prod.snd h
  have hx : Nat.xor a (reverseBits b) = Nat.xor c (reverseBits b) := by omega
  have ha := congrArg (fun x => Nat.xor x (reverseBits b)) hx
  change (a ^^^ reverseBits b) ^^^ reverseBits b = (c ^^^ reverseBits b) ^^^ reverseBits b at ha
  exact Prod.ext (by simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using ha) rfl

private theorem term_succ_pos (n : ℕ) : 0 < term (n+1) := by
  cases n with
  | zero => decide
  | succ n => rw [term]; positivity

private theorem state_succ (n : ℕ) : state (n+1) = step (state n) := rfl

private theorem state_iterate (n : ℕ) : state n = step^[n] (state 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state_succ, ih, Function.iterate_succ_apply']

theorem state_injective_verified : Function.Injective state := by
  intro i j h
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this (i := j) (j := i) h.symm (Ne.symm hne) (by omega)
  have hj : j = i + (j-i) := by omega
  rw [state_iterate i, state_iterate j, hj, Function.iterate_add_apply] at h
  have hzero := (step_injective.iterate i) h
  rw [← state_iterate] at hzero
  have hb := congrArg Prod.fst hzero
  change 0 = term (j-i) at hb
  have hp : 0 < term (j-i) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - i ≠ 0)
    rw [hk]
    exact term_succ_pos k
  omega

theorem term_unbounded_verified (B : ℕ) : ∃ n, B < term n := by
  by_contra! h
  let into (n : ℕ) : Fin (B+1) × Fin (B+1) :=
    (⟨term n, Nat.lt_succ_of_le (h n)⟩, ⟨term (n+1), Nat.lt_succ_of_le (h (n+1))⟩)
  have hinj : Function.Injective into := by
    intro i j hij
    apply state_injective_verified
    exact congrArg (fun q : Fin (B+1) × Fin (B+1) => (q.1.val,q.2.val)) hij
  have := Finite.of_injective into hinj
  exact not_finite ℕ

private theorem reverseBits_lt_two_pow (n r : ℕ) (h : n < 2^r) :
    reverseBits n < 2^r := by
  have hlen := (Nat.digits_length_le_iff (show 1 < 2 by decide) n).mpr h
  have hrev : reverseBits n < 2^((Nat.digits 2 n).length) := by
    unfold reverseBits
    rw [← List.length_reverse]
    apply Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2)
    intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 2) (List.mem_reverse.mp hd)
  exact hrev.trans_le (Nat.pow_le_pow_right (by decide) hlen)

theorem term_hits_every_two_power_verified (r : ℕ) : ∃ n, term n = 2^r := by
  cases r with
  | zero => exact ⟨1, by decide⟩
  | succ r =>
    have exists_ge : ∃ n, 2^(r+1) ≤ term n := by
      obtain ⟨n,h⟩ := term_unbounded_verified (2^(r+1))
      exact ⟨n,h.le⟩
    let n := Nat.find exists_ge
    have hn : 2^(r+1) ≤ term n := Nat.find_spec exists_ge
    have hearly : ∀ i < n, term i < 2^(r+1) :=
      fun i hi => lt_of_not_ge (Nat.find_min exists_ge hi)
    have hp : 1 < (2:ℕ)^(r+1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero r)
    have hnn : 2 ≤ n := by
      by_contra! hnsmall
      interval_cases n <;> norm_num [term] at hn
    obtain ⟨k, hk⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    refine ⟨n, le_antisymm ?_ hn⟩
    rw [hk, term]
    have h₁ := hearly k (by omega)
    have h₂ := reverseBits_lt_two_pow _ _ (hearly (k+1) (by omega))
    have hxor : Nat.xor (term k) (reverseBits (term (k+1))) < 2^(r+1) :=
      Nat.xor_lt_two_pow h₁ h₂
    omega

theorem term_not_eventually_periodic_verified :
    ¬ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, term (n + T) = term n := by
  rintro ⟨N, T, hT, h⟩
  have hfirst := h N le_rfl
  have hsecond := h (N+1) (by omega)
  have hstate : state (N+T) = state N := by
    apply Prod.ext hfirst
    change term (N+T+1) = term (N+1)
    rw [show N+T+1 = N+1+T by omega, hsecond]
  have := state_injective_verified hstate
  omega


private theorem reverseBits_odd {b : ℕ} (hb : 0 < b) : reverseBits b % 2 = 1 := by
  have hn : Nat.digits 2 b ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hb.ne'
  have hlast := Nat.getLast_digit_ne_zero 2 hb.ne'
  have hsmall := Nat.digits_lt_base (by decide : 1 < 2) (List.getLast_mem hn)
  have he : (Nat.digits 2 b).reverse.head! = (Nat.digits 2 b).getLast hn := by
    rw [List.head!_eq_head?_getD, List.head?_reverse, List.getLast?_eq_some_getLast hn]
    rfl
  rw [reverseBits, Nat.ofDigits_mod_eq_head!, he]
  omega

private theorem xor_succ_mod_two (a b : ℕ) (hb : 0 < b) :
    (Nat.xor a (reverseBits b) + 1) % 2 = a % 2 := by
  change ((a ^^^ reverseBits b) + 1) % 2 = a % 2
  rw [Nat.add_mod (a ^^^ reverseBits b) 1, Nat.xor_mod_two_eq,
    Nat.add_mod a (reverseBits b), reverseBits_odd hb]
  omega

theorem term_mod_two_verified (n : ℕ) : term n % 2 = n % 2 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [term, xor_succ_mod_two _ _ (term_succ_pos n), ih]
    omega

private theorem reverseBits_even_lt {b r : ℕ} (hb : 0 < b) (he : b % 2 = 0)
    (h : b < 2^(r+1)) : reverseBits b < 2^r := by
  have hdiv : b / 2 < 2^r := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
    simpa only [pow_succ] using h)
  have hh := reverseBits_lt_two_pow (b / 2) r hdiv
  unfold reverseBits at hh ⊢
  rw [Nat.digits_def' (by decide : 1 < 2) hb, he, Nat.ofDigits_reverse_zero_cons]
  exact hh

private theorem pow_two_even {r : ℕ} (hr : 0 < r) : (2^r : ℕ) % 2 = 0 :=
  Nat.even_iff.mp (Nat.even_pow.mpr ⟨even_two, hr.ne'⟩)

private theorem next_shell (k r : ℕ) (hr : 0 < r)
    (hlo : 2^r ≤ term (2*k+2)) (hhi : term (2*k+2) < 2^(r+1))
    (hod : term (2*k+3) < 2^r) :
    ∃ s ≥ r, 2^s ≤ term (2*(k+1)+2) ∧ term (2*(k+1)+2) < 2^(s+1) ∧
      term (2*(k+1)+3) < 2^s := by
  have hb := reverseBits_lt_two_pow _ _ hod
  have hnext : 2^r ≤ term (2*(k+1)+2) ∧ term (2*(k+1)+2) ≤ 2^(r+1) := by
    rw [show 2*(k+1)+2 = (2*k+2)+2 by omega, term,
      show 2*k+2+1 = 2*k+3 by omega]
    constructor
    · have hxor : 2^r ≤ Nat.xor (term (2*k+2)) (reverseBits (term (2*k+3))) := by
        by_contra! hn
        have h := Nat.xor_lt_two_pow hn hb
        change ((term (2*k+2) ^^^ reverseBits (term (2*k+3))) ^^^
          reverseBits (term (2*k+3))) < 2^r at h
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h
        omega
      omega
    · have hb' : reverseBits (term (2*k+3)) < 2^(r+1) := hb.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
      have h := Nat.xor_lt_two_pow hhi hb'
      change Nat.xor (term (2*k+2)) (reverseBits (term (2*k+3))) < 2^(r+1) at h
      omega
  have hfinish (s : ℕ) (hrs : r ≤ s) (hupper : term (2*(k+1)+2) < 2^(s+1)) :
      term (2*(k+1)+3) < 2^s := by
    have hpos : 0 < term (2*(k+1)+2) := by
      rw [show 2*(k+1)+2 = (2*(k+1)+1)+1 by omega]
      exact term_succ_pos _
    have hme : term (2*(k+1)+2) % 2 = 0 := by rw [term_mod_two_verified]; omega
    have hmo : term (2*k+3) % 2 = 1 := by rw [term_mod_two_verified]; omega
    have hp : term (2*k+3) < 2^s := hod.trans_le (Nat.pow_le_pow_right (by decide) hrs)
    have hrev := reverseBits_even_lt hpos hme hupper
    have hxor := Nat.xor_lt_two_pow hp hrev
    have hxe : (term (2*k+3) ^^^ reverseBits (term (2*(k+1)+2))) % 2 = 0 := by
      rw [Nat.xor_mod_two_eq, Nat.add_mod, hmo, reverseBits_odd hpos]
    have hpow := pow_two_even (hr.trans_le hrs)
    rw [show 2*(k+1)+3 = (2*k+3)+2 by omega, term,
      show 2*k+3+1 = 2*(k+1)+2 by omega]
    change (term (2*k+3) ^^^ reverseBits (term (2*(k+1)+2))) + 1 < 2^s
    omega
  rcases hnext.2.lt_or_eq with h | h
  · exact ⟨r, le_rfl, hnext.1, h, hfinish r le_rfl h⟩
  · have hstrict : term (2*(k+1)+2) < 2^(r+1+1) := by
      rw [h, pow_succ]
      have hpos : 0 < (2:ℕ)^(r+1) := by positivity
      omega
    exact ⟨r+1, Nat.le_succ r, h.ge, hstrict, hfinish (r+1) (Nat.le_succ r) hstrict⟩

theorem even_index_shell_verified (k : ℕ) :
    ∃ r > 0, 2^r ≤ term (2*k+2) ∧ term (2*k+2) < 2^(r+1) ∧ term (2*k+3) < 2^r := by
  induction k with
  | zero => exact ⟨1, by decide, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨r, hr, hlo, hhi, hod⟩ := ih
    obtain ⟨s, hrs, hs⟩ := next_shell k r hr hlo hhi hod
    exact ⟨s, hr.trans_le hrs, hs⟩

private theorem even_stays_above (r k : ℕ) (h : 2^r ≤ term (2*k+2)) :
    2^r ≤ term (2*(k+1)+2) := by
  obtain ⟨s, hs, hlo, hhi, hod⟩ := even_index_shell_verified k
  have hrs : r ≤ s := by
    have hlt : 2^r < 2^(s+1) := h.trans_lt hhi
    have hidx := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  obtain ⟨t, hst, ht, _⟩ := next_shell k s hs hlo hhi hod
  exact (Nat.pow_le_pow_right (by decide) (hrs.trans hst)).trans ht

theorem fixed_even_eventually_absent_verified (x : ℕ) (hx : x % 2 = 0) :
    ∃ N, ∀ n ≥ N, term n ≠ x := by
  have hr := pow_two_even (Nat.succ_pos x)
  obtain ⟨j, hj⟩ := term_hits_every_two_power_verified (x+1)
  have hp := term_mod_two_verified j
  rw [hj, hr] at hp
  have hpow : x < 2^(x+1) := (Nat.lt_two_pow_self : x < 2^x).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ x))
  have hpos : 0 < j := by
    by_contra! hn
    have hj0 : j = 0 := by omega
    rw [hj0] at hj
    change 0 = 2^(x+1) at hj
    have ht : 0 < (2:ℕ)^(x+1) := by positivity
    omega
  obtain ⟨k, hk⟩ : ∃ k, j = 2*k+2 := ⟨(j-2)/2, by omega⟩
  have hmono (a b : ℕ) (hab : a ≤ b) (ha : 2^(x+1) ≤ term (2*a+2)) :
      2^(x+1) ≤ term (2*b+2) := by
    induction b, hab using Nat.le_induction with
    | base => exact ha
    | succ b _ ih => exact even_stays_above (x+1) b ih
  refine ⟨j, fun n hn he => ?_⟩
  have hp' := term_mod_two_verified n
  rw [he, hx] at hp'
  obtain ⟨m, hm⟩ : ∃ m, n = 2*m+2 := ⟨(n-2)/2, by omega⟩
  have hge := hmono k m (by omega) (by rw [← hk, hj])
  rw [← hm, he] at hge
  omega


end XorEvenOccurrence

theorem OMA.solution : OMA.R_oeis_a339602_R1.H1 := by
  intro x hx
  exact XorEvenOccurrence.fixed_even_eventually_absent_verified x (Nat.even_iff.mp hx)
