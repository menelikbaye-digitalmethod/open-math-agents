import OMAReductions.R_OeisA181391_conjecture_R1
-- Van Eck's sequence reaches every value up to 1000 within its first 59597 terms.
--
-- The proof is a verified simulation checked by the kernel. The look-back table
-- `lastSeen` is packed into one natural number, sixteen bits per value (the stored
-- field is the last index plus one, zero meaning never seen), and the set of values
-- reached so far (capped at 1000) is a bit mask. `loop_sound` proves by induction that
-- the packed run follows `OeisA181391.state`; the kernel then evaluates the 59596
-- steps once and compares the final mask with `2^1001 - 1`.
-- `force` makes the kernel reduce every intermediate number to a literal.

namespace VanEck1000
open OeisA181391

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def loop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, seen => seen
  | f+1, n, cur, tbl, seen =>
    force ((tbl >>> (16*cur)) % 65536) fun old =>
    force (bif Nat.beq old 0 then 0 else n+1-old) fun c =>
    force (tbl + (n+1-old) <<< (16*cur)) fun t =>
    force (bif Nat.ble c 1000 then seen ||| (1 <<< c) else seen) fun s =>
    force (n+1) fun n' => loop f n' c t s

set_option maxRecDepth 10000000 in
theorem run : Nat.beq (loop 59596 0 0 0 1) (2^1001-1) = true := by decide +kernel

def fld (tbl v : ℕ) : ℕ := (tbl >>> (16*v)) % 65536

def enc : Option ℕ → ℕ
  | none => 0
  | some j => j+1

theorem fld_add (tbl c d v : ℕ) (h : fld tbl c + d < 65536) :
    fld (tbl + d <<< (16*c)) v = if v = c then fld tbl c + d else fld tbl v := by
  unfold fld at *
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at *
  rcases lt_trichotomy v c with hv | hv | hv
  · rw [if_neg (by omega)]
    obtain ⟨e, rfl⟩ : ∃ e, c = v + (e+1) := ⟨c - v - 1, by omega⟩
    have h1 : d * 2^(16*(v+(e+1))) = (d * 2^(16*e) * 65536) * 2^(16*v) := by
      rw [show 16*(v+(e+1)) = 16*e + 16 + 16*v by ring, pow_add, pow_add]; norm_num; ring
    rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
  · subst hv
    rw [if_pos rfl, Nat.add_mul_div_right _ _ (by positivity)]
    omega
  · rw [if_neg (by omega)]
    obtain ⟨e, rfl⟩ : ∃ e, v = c + (e+1) := ⟨v - c - 1, by omega⟩
    have h2 : (2:ℕ)^(16*(c+(e+1))) = 2^(16*c) * (65536 * 2^(16*e)) := by
      rw [show 16*(c+(e+1)) = 16*c + (16 + 16*e) by ring, pow_add, pow_add]; norm_num
    rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity)]
    have h3 : (tbl / 2^(16*c) + d) / 65536 = tbl / 2^(16*c) / 65536 := by omega
    rw [h3]

structure Inv (n cur tbl seen : ℕ) : Prop where
  hcur : cur = (state n).current
  htbl : ∀ v, fld tbl v = enc ((state n).lastSeen v)
  hlt : ∀ v j, (state n).lastSeen v = some j → j < n
  hseen : ∀ m, seen.testBit m = true → ∃ j, j ≤ n ∧ a j = m

theorem inv_zero : Inv 0 0 0 1 where
  hcur := rfl
  htbl := fun v => by simp [fld, state, enc]
  hlt := fun v j h => by simp [state] at h
  hseen := fun m h => by
    refine ⟨0, le_rfl, ?_⟩
    rcases m with _ | m
    · rfl
    · simp [Nat.testBit_succ] at h

theorem inv_step {n cur tbl seen : ℕ} (I : Inv n cur tbl seen) (hn : n + 1 < 65536) :
    Inv (n+1) (bif Nat.beq (fld tbl cur) 0 then 0 else n+1-fld tbl cur)
      (tbl + (n+1-fld tbl cur) <<< (16*cur))
      (bif Nat.ble (bif Nat.beq (fld tbl cur) 0 then 0 else n+1-fld tbl cur) 1000
        then seen ||| (1 <<< (bif Nat.beq (fld tbl cur) 0 then 0 else n+1-fld tbl cur))
        else seen) := by
  obtain ⟨hcur, htbl, hlt, hseen⟩ := I
  have hold : fld tbl cur = enc ((state n).lastSeen (state n).current) := by
    rw [htbl, hcur]
  have hle : fld tbl cur ≤ n + 1 := by
    rw [hold]
    cases hL : (state n).lastSeen (state n).current with
    | none => simp [enc]
    | some j => have := hlt _ _ hL; simp only [enc]; omega
  have hc : (bif Nat.beq (fld tbl cur) 0 then 0 else n+1-fld tbl cur) = (state (n+1)).current := by
    show _ = (step n (state n)).current
    simp only [step]
    rw [hold]
    cases hL : (state n).lastSeen (state n).current with
    | none => simp [enc]
    | some j =>
      have := hlt _ _ hL
      have hb : Nat.beq (j+1) 0 = false := rfl
      simp only [enc, hb, cond_false]
      omega
  have hc' : a (n+1) = (bif Nat.beq (fld tbl cur) 0 then 0 else n+1-fld tbl cur) := hc.symm
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro v
    rw [fld_add _ _ _ _ (by omega)]
    show _ = enc ((step n (state n)).lastSeen v)
    simp only [step, Function.update_apply, ← hcur]
    split_ifs with hv
    · simp only [enc]; omega
    · exact htbl v
  · intro v j h
    have h' : (step n (state n)).lastSeen v = some j := h
    simp only [step, Function.update_apply] at h'
    split_ifs at h' with hv
    · simp only [Option.some.injEq] at h'; omega
    · have := hlt v j h'; omega
  · intro m hm
    rw [← hc'] at hm
    cases hb : Nat.ble (a (n+1)) 1000 with
    | false =>
      rw [hb, cond_false] at hm
      obtain ⟨j, hj, e⟩ := hseen m hm
      exact ⟨j, by omega, e⟩
    | true =>
      rw [hb, cond_true, Nat.testBit_lor, Bool.or_eq_true] at hm
      rcases hm with hm | hm
      · obtain ⟨j, hj, e⟩ := hseen m hm
        exact ⟨j, by omega, e⟩
      · refine ⟨n+1, le_rfl, ?_⟩
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hm
        simpa using hm

theorem loop_sound : ∀ (f n cur tbl seen : ℕ), Inv n cur tbl seen → n + f < 65536 →
    ∀ m, (loop f n cur tbl seen).testBit m = true → ∃ j, j ≤ n + f ∧ a j = m
  | 0, n, cur, tbl, seen, I, _, m, hm => I.hseen m hm
  | f+1, n, cur, tbl, seen, I, hb, m, hm => by
    simp only [loop, force_eq] at hm
    obtain ⟨j, hj, e⟩ := loop_sound f (n+1) _ _ _ (inv_step I (by omega)) (by omega) m hm
    exact ⟨j, by omega, e⟩

end VanEck1000

open VanEck1000 in
theorem OMA.solution : OMA.R_OeisA181391_conjecture_R1.H1 := by
  intro m hm
  have hrun := Nat.eq_of_beq_eq_true run
  have hbit : (loop 59596 0 0 0 1).testBit m = true := by
    rw [hrun, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨j, hj, e⟩ := loop_sound 59596 0 0 0 1 inv_zero (by norm_num) m hbit
  exact ⟨j, by omega, e⟩
