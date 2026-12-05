import OMAReductions.R_oeis_a202940_R1
import Mathlib

namespace OMAcube

def go : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | f+1, m, a, b, c =>
    cond (Nat.beq m 0) true
      (cond (Nat.beq (Nat.mod m 10) a || Nat.beq (Nat.mod m 10) b || Nat.beq (Nat.mod m 10) c)
        (go f (Nat.div m 10) a b c)
        (cond (Nat.beq a 10) (go f (Nat.div m 10) (Nat.mod m 10) b c)
          (cond (Nat.beq b 10) (go f (Nat.div m 10) a (Nat.mod m 10) c)
            (cond (Nat.beq c 10) (go f (Nat.div m 10) a b (Nat.mod m 10)) false))))

def isExc (n : ℕ) : Bool :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 36, 62, 92, 101, 173, 192, 211, 888, 1001, 3543,
    10001, 100001, 110011, 146796, 1000001].contains n

def mk (c : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor
    (Nat.pow 2 (Nat.mod c 10))
    (Nat.pow 2 (Nat.mod (Nat.div c 10) 10)))
    (Nat.pow 2 (Nat.mod (Nat.div c 100) 10)))
    (Nat.pow 2 (Nat.mod (Nat.div c 1000) 10)))
    (Nat.pow 2 (Nat.mod (Nat.div c 10000) 10)))
    (Nat.pow 2 (Nat.mod (Nat.div c 100000) 10)))
    (Nat.pow 2 (Nat.mod (Nat.div c 1000000) 10)))
    (Nat.pow 2 (Nat.mod (Nat.div c 10000000) 10)))
    (Nat.pow 2 (Nat.mod (Nat.div c 100000000) 10)))
    (Nat.pow 2 (Nat.mod (Nat.div c 1000000000) 10))

def pc (m : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mod m 2)
    (Nat.mod (Nat.div m 2) 2))
    (Nat.mod (Nat.div m 4) 2))
    (Nat.mod (Nat.div m 8) 2))
    (Nat.mod (Nat.div m 16) 2))
    (Nat.mod (Nat.div m 32) 2))
    (Nat.mod (Nat.div m 64) 2))
    (Nat.mod (Nat.div m 128) 2))
    (Nat.mod (Nat.div m 256) 2))
    (Nat.mod (Nat.div m 512) 2)

def ok (n : ℕ) : Bool :=
  cond (Nat.beq (Nat.mod n 10) 0) true
    (cond (Nat.ble 1000 n && Nat.ble 4 (pc (mk (Nat.pow n 3)))) true
      (cond (go 21 (Nat.pow n 3) 10 10 10) (isExc n) true))

def allOK : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, base => ok (Nat.add base k) && allOK k base


theorem nbeq (x y : ℕ) : Nat.beq x y = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false]
    cases hb : Nat.beq x y
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem go_succ (f m a b c : ℕ) : go (f+1) m a b c =
    cond (decide (m = 0)) true
      (cond (decide (m % 10 = a) || decide (m % 10 = b) || decide (m % 10 = c))
        (go f (m / 10) a b c)
        (cond (decide (a = 10)) (go f (m / 10) (m % 10) b c)
          (cond (decide (b = 10)) (go f (m / 10) a (m % 10) c)
            (cond (decide (c = 10)) (go f (m / 10) a b (m % 10)) false)))) := by
  rw [go]
  simp only [nbeq]
  rfl

theorem go_sound : ∀ (f m a b c : ℕ) (S : Finset ℕ), (∀ d ∈ Nat.digits 10 m, d ∈ S) →
    (a ≠ 10 → a ∈ S) → (b ≠ 10 → b ∈ S) → (c ≠ 10 → c ∈ S) →
    (a = 10 → b = 10) → (b = 10 → c = 10) → (a ≠ 10 → a ≠ b ∧ a ≠ c) → (b ≠ 10 → b ≠ c) →
    go f m a b c = false → 4 ≤ S.card := by
  intro f
  induction f with
  | zero => intro m a b c S _ _ _ _ _ _ _ _ h; simp [go] at h
  | succ f ih =>
    intro m a b c S hd ha hb hc h1 h2 h3 h4 hgo
    rw [go_succ] at hgo
    by_cases hm : m = 0
    · simp [hm] at hgo
    have hdig : Nat.digits 10 m = (m % 10) :: Nat.digits 10 (m / 10) :=
      Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm)
    have hdS : m % 10 ∈ S := hd _ (by rw [hdig]; simp)
    have hd' : ∀ d ∈ Nat.digits 10 (m / 10), d ∈ S := fun d h => hd d (by rw [hdig]; simp [h])
    have hlt : m % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have hne : m % 10 ≠ 10 := by omega
    simp only [hm, decide_false, cond_false] at hgo
    by_cases e : m % 10 = a ∨ m % 10 = b ∨ m % 10 = c
    · have : (decide (m % 10 = a) || decide (m % 10 = b) || decide (m % 10 = c)) = true := by
        simpa [or_assoc] using e
      rw [this, cond_true] at hgo
      exact ih _ _ _ _ S hd' ha hb hc h1 h2 h3 h4 hgo
    · obtain ⟨ea, e2⟩ := not_or.mp e
      obtain ⟨eb, ec⟩ := not_or.mp e2
      have : (decide (m % 10 = a) || decide (m % 10 = b) || decide (m % 10 = c)) = false := by
        simp [ea, eb, ec]
      rw [this, cond_false] at hgo
      by_cases a10 : a = 10
      · simp only [a10, decide_true, cond_true] at hgo
        exact ih _ _ _ _ S hd' (fun _ => hdS) hb hc (fun h => absurd h hne) h2
          (fun _ => ⟨eb, ec⟩) h4 hgo
      · simp only [a10, decide_false, cond_false] at hgo
        by_cases b10 : b = 10
        · simp only [b10, decide_true, cond_true] at hgo
          exact ih _ _ _ _ S hd' ha (fun _ => hdS) hc (fun h => absurd h a10)
            (fun h => absurd h hne) (fun h => ⟨fun h' => ea h'.symm, (h3 h).2⟩) (fun _ => ec) hgo
        · simp only [b10, decide_false, cond_false] at hgo
          by_cases c10 : c = 10
          · simp only [c10, decide_true, cond_true] at hgo
            exact ih _ _ _ _ S hd' ha hb (fun _ => hdS) h1 (fun h => absurd h b10)
              (fun h => ⟨(h3 h).1, fun h' => ea h'.symm⟩) (fun _ h' => eb h'.symm) hgo
          · have hsub : ({a, b, c, m % 10} : Finset ℕ) ⊆ S := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact ha a10
              · exact hb b10
              · exact hc c10
              · exact hdS
            have hcard : ({a, b, c, m % 10} : Finset ℕ).card = 4 := by
              have hab := (h3 a10).1
              have hac := (h3 a10).2
              have hbc := h4 b10
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp only [Finset.mem_singleton]; exact fun h => ec h.symm
              · simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (h | h)
                · exact hbc h
                · exact eb h.symm
              · simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (h | h | h)
                · exact hab h
                · exact hac h
                · exact ea h.symm
            calc 4 = ({a, b, c, m % 10} : Finset ℕ).card := hcard.symm
              _ ≤ S.card := Finset.card_le_card hsub

theorem mk_eq (c : ℕ) : mk c =
    2 ^ (c / 10 ^ 0 % 10) ||| 2 ^ (c / 10 ^ 1 % 10) ||| 2 ^ (c / 10 ^ 2 % 10) |||
    2 ^ (c / 10 ^ 3 % 10) ||| 2 ^ (c / 10 ^ 4 % 10) ||| 2 ^ (c / 10 ^ 5 % 10) |||
    2 ^ (c / 10 ^ 6 % 10) ||| 2 ^ (c / 10 ^ 7 % 10) ||| 2 ^ (c / 10 ^ 8 % 10) |||
    2 ^ (c / 10 ^ 9 % 10) := by
  norm_num
  rfl

theorem pc_eq (m : ℕ) : pc m = ∑ j ∈ Finset.range 10, (m.testBit j).toNat := by
  simp only [Nat.toNat_testBit, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rfl

theorem digit_mem (c i : ℕ) (hi : i < 10) (hc : 10 ^ 9 ≤ c) : c / 10 ^ i % 10 ∈ Nat.digits 10 c := by
  have hlen : 10 ≤ (Nat.digits 10 c).length := by
    by_contra h
    have h1 : c < 10 ^ (Nat.digits 10 c).length := Nat.lt_base_pow_length_digits (by norm_num)
    have h2 : 10 ^ (Nat.digits 10 c).length ≤ 10 ^ 9 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hi' : i < (Nat.digits 10 c).length := by omega
  rw [← Nat.getD_digits c i (by norm_num : 2 ≤ 10), List.getD_eq_getElem _ _ hi']
  exact List.getElem_mem hi'

theorem pc_mk_le (c : ℕ) (hc : 10 ^ 9 ≤ c) : pc (mk c) ≤ (Nat.digits 10 c).toFinset.card := by
  rw [pc_eq]
  have hterm : ∀ j ∈ Finset.range 10,
      ((mk c).testBit j).toNat ≤ if j ∈ (Nat.digits 10 c).toFinset then 1 else 0 := by
    intro j _
    cases htb : (mk c).testBit j
    · simp
    · have hmem : j ∈ (Nat.digits 10 c).toFinset := by
        rw [mk_eq] at htb
        simp only [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at htb
        rw [List.mem_toFinset]
        rcases htb with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h <;> rw [← h] <;>
          exact digit_mem c _ (by norm_num) hc
      simp [hmem]
  calc ∑ j ∈ Finset.range 10, ((mk c).testBit j).toNat
      ≤ ∑ j ∈ Finset.range 10, (if j ∈ (Nat.digits 10 c).toFinset then 1 else 0) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.range 10).filter (fun j => j ∈ (Nat.digits 10 c).toFinset)).card := by
        rw [Finset.card_filter]
    _ ≤ (Nat.digits 10 c).toFinset.card := Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)

theorem isExc_sound (n : ℕ) (h : isExc n = true) :
    n ∈ ({1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 36, 62, 92, 173, 192, 211, 888, 3543,
          110011, 146796} : Finset ℕ) ∨ ∃ k : ℕ, n = 10 ^ k + 1 := by
  simp only [isExc, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
  have e0 : (2 : ℕ) = 10 ^ 0 + 1 := by norm_num
  have e1 : (11 : ℕ) = 10 ^ 1 + 1 := by norm_num
  have e2 : (101 : ℕ) = 10 ^ 2 + 1 := by norm_num
  have e3 : (1001 : ℕ) = 10 ^ 3 + 1 := by norm_num
  have e4 : (10001 : ℕ) = 10 ^ 4 + 1 := by norm_num
  have e5 : (100001 : ℕ) = 10 ^ 5 + 1 := by norm_num
  have e6 : (1000001 : ℕ) = 10 ^ 6 + 1 := by norm_num
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  all_goals first
    | exact Or.inr ⟨0, e0⟩
    | exact Or.inr ⟨1, e1⟩
    | exact Or.inr ⟨2, e2⟩
    | exact Or.inr ⟨3, e3⟩
    | exact Or.inr ⟨4, e4⟩
    | exact Or.inr ⟨5, e5⟩
    | exact Or.inr ⟨6, e6⟩
    | (left; simp)

theorem ok_eq (n : ℕ) : ok n =
    cond (decide (n % 10 = 0)) true
      (cond (decide (1000 ≤ n) && decide (4 ≤ pc (mk (n ^ 3)))) true
        (cond (go 21 (n ^ 3) 10 10 10) (isExc n) true)) := by
  have hble : ∀ x y, Nat.ble x y = decide (x ≤ y) := by
    intro x y
    by_cases h : x ≤ y
    · simp [h]
    · simp only [h, decide_false]
      cases hb : Nat.ble x y
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h
  unfold ok
  rw [nbeq, hble, hble]
  rfl

theorem ok_sound (n : ℕ) (hok : ok n = true) (h10 : ¬ 10 ∣ n)
    (hcard : (Nat.digits 10 (n ^ 3)).toFinset.card ≤ 3) :
    n ∈ ({1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 36, 62, 92, 173, 192, 211, 888, 3543,
          110011, 146796} : Finset ℕ) ∨ ∃ k : ℕ, n = 10 ^ k + 1 := by
  rw [ok_eq] at hok
  have hmod : n % 10 ≠ 0 := fun h => h10 (Nat.dvd_of_mod_eq_zero h)
  simp only [hmod, decide_false, cond_false] at hok
  by_cases hs : 1000 ≤ n ∧ 4 ≤ pc (mk (n ^ 3))
  · exfalso
    have h9 : 10 ^ 9 ≤ n ^ 3 := by
      calc 10 ^ 9 = 1000 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hs.1 3
    have := pc_mk_le (n ^ 3) h9
    omega
  · have : (decide (1000 ≤ n) && decide (4 ≤ pc (mk (n ^ 3)))) = false := by
      simpa using hs
    rw [this, cond_false] at hok
    cases hg : go 21 (n ^ 3) 10 10 10
    · exfalso
      have := go_sound 21 (n ^ 3) 10 10 10 (Nat.digits 10 (n ^ 3)).toFinset
        (fun d hd => List.mem_toFinset.mpr hd) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun _ => rfl) (fun _ => rfl) (fun h => absurd rfl h)
        (fun h => absurd rfl h) hg
      omega
    · rw [hg, cond_true] at hok
      exact isExc_sound n hok

theorem allOK_sound : ∀ (k base : ℕ), allOK k base = true →
    ∀ n, base ≤ n → n < base + k → ok n = true := by
  intro k
  induction k with
  | zero => intro base _ n h1 h2; omega
  | succ k ih =>
    intro base h n h1 h2
    rw [allOK] at h
    have h' : ok (base + k) = true ∧ allOK k base = true := by
      simpa using h
    by_cases hn : n = base + k
    · rw [hn]; exact h'.1
    · exact ih base h'.2 n h1 (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ck (b : ℕ) (h : b < 60) : allOK 50000 (50000 * b + 1) = true := by
  interval_cases b <;> decide +kernel

end OMAcube

theorem OMA.solution : OMA.R_oeis_a202940_R1.H1 := fun n h _ =>
  OMAcube.ok_sound n (OMAcube.allOK_sound _ _ (OMAcube.ck ((n - 1) / 50000) (by omega)) n (by omega) (by omega))
