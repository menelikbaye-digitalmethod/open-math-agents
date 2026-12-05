import OMAStatements.S_oeis_a325116
import Mathlib

-- Credit: @tomkahl

namespace OMA.A325116

/-- Base-16 modular power; `f` is the number of hexadecimal digits of the exponent allowed. -/
def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => Nat.mod (Nat.mul (Nat.pow (pm a m f (Nat.div e 16)) 16) (Nat.pow a (Nat.mod e 16))) m

theorem pm_modEq (a m : ℕ) : ∀ f e : ℕ, e < 16 ^ f → pm a m f e ≡ a ^ e [MOD m] := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by
      rw [pow_zero] at he
      omega
    subst h0
    show 1 ≡ a ^ 0 [MOD m]
    rw [pow_zero]
  | succ f ih =>
    intro e he
    have h1 : e / 16 < 16 ^ f := by
      rw [pow_succ] at he
      omega
    have h2 := ih (e / 16) h1
    show (pm a m f (e / 16) ^ 16 * a ^ (e % 16)) % m ≡ a ^ e [MOD m]
    have h3 : a ^ e = (a ^ (e / 16)) ^ 16 * a ^ (e % 16) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [h3]
    exact (Nat.mod_modEq _ m).trans ((h2.pow 16).mul_right _)

/-- Product of a list of naturals. -/
def lprod : List ℕ → ℕ
  | [] => 1
  | q :: L => Nat.mul q (lprod L)

/-- `a ^ ((p - 1) / q)` is not `1` modulo `p` for every `q` of the list. -/
def lall (p a : ℕ) : List ℕ → Bool
  | [] => true
  | q :: L => (!(Nat.beq (pm a p 24 (Nat.div (Nat.sub p 1) q)) 1)) && lall p a L

/-- The Lucas/Pratt certificate check. -/
def chkP (p a : ℕ) (L : List ℕ) : Bool :=
  Nat.ble 2 p && (Nat.ble p (Nat.pow 16 24) && (Nat.beq (lprod L) (Nat.sub p 1) &&
    (Nat.beq (pm a p 24 (Nat.sub p 1)) 1 && lall p a L)))

theorem andT {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  revert h
  cases a <;> cases b <;> decide

theorem notT {a : Bool} (h : (!a) = true) : a = false := by
  revert h
  cases a <;> decide

theorem pm_lt (a m f e : ℕ) (hm : 2 ≤ m) : pm a m f e < m := by
  cases f with
  | zero =>
    show 1 < m
    omega
  | succ f => exact Nat.mod_lt _ (by omega)

theorem pm_eq_one_iff (a p e : ℕ) (hp : 2 ≤ p) (he : e < 16 ^ 24) :
    pm a p 24 e = 1 ↔ (a : ZMod p) ^ e = 1 := by
  have h1 := pm_modEq a p 24 e he
  have h2 := pm_lt a p 24 e hp
  have h3 : ((a : ZMod p) ^ e = 1) ↔ (a ^ e ≡ 1 [MOD p]) := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact Iff.rfl
  rw [h3]
  constructor
  · intro h
    rw [h] at h1
    exact h1.symm
  · intro h
    have h4 : pm a p 24 e % p = 1 % p := h1.trans h
    rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (show 1 < p by omega)] at h4
    exact h4

theorem mem_of_dvd_lprod : ∀ (L : List ℕ), (∀ q ∈ L, Nat.Prime q) →
    ∀ r : ℕ, Nat.Prime r → r ∣ lprod L → r ∈ L := by
  intro L
  induction L with
  | nil =>
    intro _ r hr hd
    exact absurd (Nat.dvd_one.1 hd) hr.one_lt.ne'
  | cons q L ih =>
    intro hL r hr hd
    have hd' : r ∣ q * lprod L := hd
    rcases (Nat.Prime.dvd_mul hr).1 hd' with h | h
    · have h5 : r = q := (Nat.prime_dvd_prime_iff_eq hr (hL q (List.mem_cons.2 (Or.inl rfl)))).1 h
      rw [h5]
      exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) r hr h)

theorem lall_spec (p a : ℕ) : ∀ (L : List ℕ), lall p a L = true →
    ∀ q ∈ L, pm a p 24 ((p - 1) / q) ≠ 1 := by
  intro L
  induction L with
  | nil =>
    intro _ q hq
    cases hq
  | cons s L ih =>
    intro h q hq
    have h' : ((!(Nat.beq (pm a p 24 ((p - 1) / s)) 1)) && lall p a L) = true := h
    obtain ⟨h1, h2⟩ := andT h'
    rcases List.mem_cons.1 hq with h6 | h6
    · rw [h6]
      exact Nat.ne_of_beq_eq_false (notT h1)
    · exact ih h2 q h6

/-- Primality from a Lucas/Pratt certificate. -/
theorem pratt (p a : ℕ) (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q) (hc : chkP p a L = true) :
    Nat.Prime p := by
  unfold chkP at hc
  obtain ⟨c1, hc⟩ := andT hc
  obtain ⟨c2, hc⟩ := andT hc
  obtain ⟨c3, hc⟩ := andT hc
  obtain ⟨c4, hc⟩ := andT hc
  have e1 : 2 ≤ p := Nat.le_of_ble_eq_true c1
  have e2 : p ≤ 16 ^ 24 := Nat.le_of_ble_eq_true c2
  have e3 : lprod L = p - 1 := Nat.eq_of_beq_eq_true c3
  have e4 : pm a p 24 (p - 1) = 1 := Nat.eq_of_beq_eq_true c4
  have e5 : p - 1 < 16 ^ 24 := by omega
  refine lucas_primality p (a : ZMod p) ((pm_eq_one_iff a p (p - 1) e1 e5).1 e4) ?_
  intro q hq hd h
  rw [← e3] at hd
  have h7 := lall_spec p a L hc q (mem_of_dvd_lprod L hL q hq hd)
  exact h7 ((pm_eq_one_iff a p ((p - 1) / q) e1
    (lt_of_le_of_lt (Nat.div_le_self _ _) e5)).2 h)

theorem nilP : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by
  intro q hq
  cases hq

theorem consP {q : ℕ} {L : List ℕ} (h : Nat.Prime q) (hL : ∀ r ∈ L, Nat.Prime r) :
    ∀ r ∈ q :: L, Nat.Prime r := by
  intro r hr
  rcases List.mem_cons.1 hr with h1 | h1
  · rw [h1]
    exact h
  · exact hL r h1

-- small primes
theorem p_2 : Nat.Prime 2 := by norm_num
theorem p_3 : Nat.Prime 3 := by norm_num
theorem p_5 : Nat.Prime 5 := by norm_num
theorem p_7 : Nat.Prime 7 := by norm_num
theorem p_11 : Nat.Prime 11 := by norm_num
theorem p_13 : Nat.Prime 13 := by norm_num
theorem p_17 : Nat.Prime 17 := by norm_num
theorem p_19 : Nat.Prime 19 := by norm_num
theorem p_23 : Nat.Prime 23 := by norm_num
theorem p_29 : Nat.Prime 29 := by norm_num
theorem p_31 : Nat.Prime 31 := by norm_num
theorem p_41 : Nat.Prime 41 := by norm_num
theorem p_43 : Nat.Prime 43 := by norm_num
theorem p_47 : Nat.Prime 47 := by norm_num
theorem p_53 : Nat.Prime 53 := by norm_num
theorem p_61 : Nat.Prime 61 := by norm_num
theorem p_67 : Nat.Prime 67 := by norm_num
theorem p_71 : Nat.Prime 71 := by norm_num
theorem p_73 : Nat.Prime 73 := by norm_num
theorem p_79 : Nat.Prime 79 := by norm_num
theorem p_89 : Nat.Prime 89 := by norm_num
theorem p_97 : Nat.Prime 97 := by norm_num
theorem p_107 : Nat.Prime 107 := by norm_num
theorem p_109 : Nat.Prime 109 := by norm_num
theorem p_127 : Nat.Prime 127 := by norm_num
theorem p_149 : Nat.Prime 149 := by norm_num
theorem p_163 : Nat.Prime 163 := by norm_num
theorem p_167 : Nat.Prime 167 := by norm_num
theorem p_173 : Nat.Prime 173 := by norm_num
theorem p_223 : Nat.Prime 223 := by norm_num
theorem p_229 : Nat.Prime 229 := by norm_num
theorem p_241 : Nat.Prime 241 := by norm_num
theorem p_271 : Nat.Prime 271 := by norm_num
theorem p_281 : Nat.Prime 281 := by norm_num
theorem p_293 : Nat.Prime 293 := by norm_num
theorem p_347 : Nat.Prime 347 := by norm_num
theorem p_349 : Nat.Prime 349 := by norm_num
theorem p_367 : Nat.Prime 367 := by norm_num
theorem p_449 : Nat.Prime 449 := by norm_num
theorem p_503 : Nat.Prime 503 := by norm_num
theorem p_521 : Nat.Prime 521 := by norm_num
theorem p_523 : Nat.Prime 523 := by norm_num
theorem p_631 : Nat.Prime 631 := by norm_num
theorem p_743 : Nat.Prime 743 := by norm_num
theorem p_773 : Nat.Prime 773 := by norm_num
theorem p_887 : Nat.Prime 887 := by norm_num
theorem p_929 : Nat.Prime 929 := by norm_num
theorem p_1009 : Nat.Prime 1009 := by norm_num
theorem p_1063 : Nat.Prime 1063 := by norm_num
theorem p_1621 : Nat.Prime 1621 := by norm_num
theorem p_1999 : Nat.Prime 1999 := by norm_num
theorem p_2003 : Nat.Prime 2003 := by norm_num
theorem p_3797 : Nat.Prime 3797 := by norm_num
theorem p_8527 : Nat.Prime 8527 := by norm_num
theorem p_8539 : Nat.Prime 8539 := by norm_num
theorem p_9511 : Nat.Prime 9511 := by norm_num
theorem p_9883 : Nat.Prime 9883 := by norm_num
theorem p_10259 : Nat.Prime 10259 := by norm_num
theorem p_13217 : Nat.Prime 13217 := by norm_num
theorem p_14033 : Nat.Prime 14033 := by norm_num
theorem p_14771 : Nat.Prime 14771 := by norm_num
theorem p_15907 : Nat.Prime 15907 := by norm_num
theorem p_15959 : Nat.Prime 15959 := by norm_num
theorem p_17077 : Nat.Prime 17077 := by norm_num
theorem p_20113 : Nat.Prime 20113 := by norm_num
theorem p_20593 : Nat.Prime 20593 := by norm_num
theorem p_21557 : Nat.Prime 21557 := by norm_num
theorem p_25237 : Nat.Prime 25237 := by norm_num
theorem p_29399 : Nat.Prime 29399 := by norm_num
theorem p_29837 : Nat.Prime 29837 := by norm_num
theorem p_30029 : Nat.Prime 30029 := by norm_num
theorem p_32141 : Nat.Prime 32141 := by norm_num
theorem p_39631 : Nat.Prime 39631 := by norm_num
theorem p_42953 : Nat.Prime 42953 := by norm_num
theorem p_45589 : Nat.Prime 45589 := by norm_num
theorem p_47951 : Nat.Prime 47951 := by norm_num
theorem p_75989 : Nat.Prime 75989 := by norm_num
theorem p_95419 : Nat.Prime 95419 := by norm_num
theorem p_116293 : Nat.Prime 116293 := by norm_num
theorem p_143573 : Nat.Prime 143573 := by norm_num
theorem p_148829 : Nat.Prime 148829 := by norm_num
theorem p_176779 : Nat.Prime 176779 := by norm_num
theorem p_256757 : Nat.Prime 256757 := by norm_num
theorem p_321367 : Nat.Prime 321367 := by norm_num
theorem p_392699 : Nat.Prime 392699 := by norm_num
theorem p_393401 : Nat.Prime 393401 := by norm_num
theorem p_429139 : Nat.Prime 429139 := by norm_num

-- certified primes
theorem p_1550027 : Nat.Prime 1550027 :=
  pratt 1550027 2 [2, 17, 45589]
    (consP p_2 (consP p_17 (consP p_45589 nilP)))
    (by decide +kernel)
theorem p_8756593 : Nat.Prime 8756593 :=
  pratt 8756593 5 [2, 2, 2, 2, 3, 13, 14033]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_13 (consP p_14033 nilP)))))))
    (by decide +kernel)
theorem p_51695107 : Nat.Prime 51695107 :=
  pratt 51695107 2 [2, 3, 1009, 8539]
    (consP p_2 (consP p_3 (consP p_1009 (consP p_8539 nilP))))
    (by decide +kernel)
theorem p_1126663 : Nat.Prime 1126663 :=
  pratt 1126663 3 [2, 3, 19, 9883]
    (consP p_2 (consP p_3 (consP p_19 (consP p_9883 nilP))))
    (by decide +kernel)
theorem p_4506653 : Nat.Prime 4506653 :=
  pratt 4506653 2 [2, 2, 1126663]
    (consP p_2 (consP p_2 (consP p_1126663 nilP)))
    (by decide +kernel)
theorem p_198292733 : Nat.Prime 198292733 :=
  pratt 198292733 2 [2, 2, 11, 4506653]
    (consP p_2 (consP p_2 (consP p_11 (consP p_4506653 nilP))))
    (by decide +kernel)
theorem p_396585467 : Nat.Prime 396585467 :=
  pratt 396585467 2 [2, 198292733]
    (consP p_2 (consP p_198292733 nilP))
    (by decide +kernel)
theorem p_5678249408119 : Nat.Prime 5678249408119 :=
  pratt 5678249408119 3 [2, 3, 3, 3, 7, 7, 47, 1063, 42953]
    (consP p_2 (consP p_3 (consP p_3 (consP p_3 (consP p_7 (consP p_7 (consP p_47 (consP p_1063 (consP p_42953 nilP)))))))))
    (by decide +kernel)
theorem p_250763701 : Nat.Prime 250763701 :=
  pratt 250763701 2 [2, 2, 3, 5, 5, 11, 75989]
    (consP p_2 (consP p_2 (consP p_3 (consP p_5 (consP p_5 (consP p_11 (consP p_75989 nilP)))))))
    (by decide +kernel)
theorem p_123935445472633 : Nat.Prime 123935445472633 :=
  pratt 123935445472633 5 [2, 2, 2, 3, 20593, 250763701]
    (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_20593 (consP p_250763701 nilP))))))
    (by decide +kernel)
theorem p_129572496676559081 : Nat.Prime 129572496676559081 :=
  pratt 129572496676559081 3 [2, 2, 2, 5, 29399, 256757, 429139]
    (consP p_2 (consP p_2 (consP p_2 (consP p_5 (consP p_29399 (consP p_256757 (consP p_429139 nilP)))))))
    (by decide +kernel)
theorem p_772067697883 : Nat.Prime 772067697883 :=
  pratt 772067697883 2 [2, 3, 13, 73, 10259, 13217]
    (consP p_2 (consP p_3 (consP p_13 (consP p_73 (consP p_10259 (consP p_13217 nilP))))))
    (by decide +kernel)
theorem p_489514082488758491 : Nat.Prime 489514082488758491 :=
  pratt 489514082488758491 2 [2, 5, 19, 47, 71, 772067697883]
    (consP p_2 (consP p_5 (consP p_19 (consP p_47 (consP p_71 (consP p_772067697883 nilP))))))
    (by decide +kernel)
theorem p_24628493 : Nat.Prime 24628493 :=
  pratt 24628493 2 [2, 2, 7, 23, 167, 229]
    (consP p_2 (consP p_2 (consP p_7 (consP p_23 (consP p_167 (consP p_229 nilP))))))
    (by decide +kernel)
theorem p_37145137 : Nat.Prime 37145137 :=
  pratt 37145137 5 [2, 2, 2, 2, 3, 7, 7, 17, 929]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_7 (consP p_7 (consP p_17 (consP p_929 nilP)))))))))
    (by decide +kernel)
theorem p_20122573109961547837 : Nat.Prime 20122573109961547837 :=
  pratt 20122573109961547837 2 [2, 2, 3, 3, 13, 47, 24628493, 37145137]
    (consP p_2 (consP p_2 (consP p_3 (consP p_3 (consP p_13 (consP p_47 (consP p_24628493 (consP p_37145137 nilP))))))))
    (by decide +kernel)
theorem p_51370310011 : Nat.Prime 51370310011 :=
  pratt 51370310011 2 [2, 3, 5, 127, 449, 30029]
    (consP p_2 (consP p_3 (consP p_5 (consP p_127 (consP p_449 (consP p_30029 nilP))))))
    (by decide +kernel)
theorem p_5137031001101 : Nat.Prime 5137031001101 :=
  pratt 5137031001101 2 [2, 2, 5, 5, 51370310011]
    (consP p_2 (consP p_2 (consP p_5 (consP p_5 (consP p_51370310011 nilP)))))
    (by decide +kernel)
theorem p_91847381399193294269 : Nat.Prime 91847381399193294269 :=
  pratt 91847381399193294269 2 [2, 2, 281, 15907, 5137031001101]
    (consP p_2 (consP p_2 (consP p_281 (consP p_15907 (consP p_5137031001101 nilP)))))
    (by decide +kernel)
theorem p_3732899 : Nat.Prime 3732899 :=
  pratt 3732899 2 [2, 13, 143573]
    (consP p_2 (consP p_13 (consP p_143573 nilP)))
    (by decide +kernel)
theorem p_11835081621521 : Nat.Prime 11835081621521 :=
  pratt 11835081621521 6 [2, 2, 2, 2, 5, 39631, 3732899]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_5 (consP p_39631 (consP p_3732899 nilP)))))))
    (by decide +kernel)
theorem p_591754081076051 : Nat.Prime 591754081076051 :=
  pratt 591754081076051 2 [2, 5, 5, 11835081621521]
    (consP p_2 (consP p_5 (consP p_5 (consP p_11835081621521 nilP))))
    (by decide +kernel)
theorem p_123034866947114600428337 : Nat.Prime 123034866947114600428337 :=
  pratt 123034866947114600428337 3 [2, 2, 2, 2, 271, 47951, 591754081076051]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_271 (consP p_47951 (consP p_591754081076051 nilP)))))))
    (by decide +kernel)
theorem p_41777711 : Nat.Prime 41777711 :=
  pratt 41777711 17 [2, 5, 13, 321367]
    (consP p_2 (consP p_5 (consP p_13 (consP p_321367 nilP))))
    (by decide +kernel)
theorem p_234433057 : Nat.Prime 234433057 :=
  pratt 234433057 14 [2, 2, 2, 2, 2, 3, 11, 13, 17077]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_11 (consP p_13 (consP p_17077 nilP)))))))))
    (by decide +kernel)
theorem p_227392247478625257737749 : Nat.Prime 227392247478625257737749 :=
  pratt 227392247478625257737749 2 [2, 2, 3, 13, 148829, 41777711, 234433057]
    (consP p_2 (consP p_2 (consP p_3 (consP p_13 (consP p_148829 (consP p_41777711 (consP p_234433057 nilP)))))))
    (by decide +kernel)
theorem p_29719253 : Nat.Prime 29719253 :=
  pratt 29719253 2 [2, 2, 503, 14771]
    (consP p_2 (consP p_2 (consP p_503 (consP p_14771 nilP))))
    (by decide +kernel)
theorem p_59438507 : Nat.Prime 59438507 :=
  pratt 59438507 2 [2, 29719253]
    (consP p_2 (consP p_29719253 nilP))
    (by decide +kernel)
theorem p_5007853 : Nat.Prime 5007853 :=
  pratt 5007853 2 [2, 2, 3, 3, 3, 89, 521]
    (consP p_2 (consP p_2 (consP p_3 (consP p_3 (consP p_3 (consP p_89 (consP p_521 nilP)))))))
    (by decide +kernel)
theorem p_14755498644617 : Nat.Prime 14755498644617 :=
  pratt 14755498644617 3 [2, 2, 2, 97, 3797, 5007853]
    (consP p_2 (consP p_2 (consP p_2 (consP p_97 (consP p_3797 (consP p_5007853 nilP))))))
    (by decide +kernel)
theorem p_5843177463268333 : Nat.Prime 5843177463268333 :=
  pratt 5843177463268333 13 [2, 2, 3, 3, 11, 14755498644617]
    (consP p_2 (consP p_2 (consP p_3 (consP p_3 (consP p_11 (consP p_14755498644617 nilP))))))
    (by decide +kernel)
theorem p_694619489105434107797663 : Nat.Prime 694619489105434107797663 :=
  pratt 694619489105434107797663 5 [2, 59438507, 5843177463268333]
    (consP p_2 (consP p_59438507 (consP p_5843177463268333 nilP)))
    (by decide +kernel)
theorem p_28600687 : Nat.Prime 28600687 :=
  pratt 28600687 6 [2, 3, 3, 79, 20113]
    (consP p_2 (consP p_3 (consP p_3 (consP p_79 (consP p_20113 nilP)))))
    (by decide +kernel)
theorem p_94365977 : Nat.Prime 94365977 :=
  pratt 94365977 3 [2, 2, 2, 367, 32141]
    (consP p_2 (consP p_2 (consP p_2 (consP p_367 (consP p_32141 nilP)))))
    (by decide +kernel)
theorem p_51981425921520592741 : Nat.Prime 51981425921520592741 :=
  pratt 51981425921520592741 2 [2, 2, 3, 3, 5, 107, 28600687, 94365977]
    (consP p_2 (consP p_2 (consP p_3 (consP p_3 (consP p_5 (consP p_107 (consP p_28600687 (consP p_94365977 nilP))))))))
    (by decide +kernel)
theorem p_938784552142661904902461 : Nat.Prime 938784552142661904902461 :=
  pratt 938784552142661904902461 10 [2, 2, 3, 5, 7, 43, 51981425921520592741]
    (consP p_2 (consP p_2 (consP p_3 (consP p_5 (consP p_7 (consP p_43 (consP p_51981425921520592741 nilP)))))))
    (by decide +kernel)
theorem p_62520281 : Nat.Prime 62520281 :=
  pratt 62520281 3 [2, 2, 2, 5, 43, 163, 223]
    (consP p_2 (consP p_2 (consP p_2 (consP p_5 (consP p_43 (consP p_163 (consP p_223 nilP)))))))
    (by decide +kernel)
theorem p_69078043 : Nat.Prime 69078043 :=
  pratt 69078043 5 [2, 3, 3, 3, 11, 116293]
    (consP p_2 (consP p_3 (consP p_3 (consP p_3 (consP p_11 (consP p_116293 nilP))))))
    (by decide +kernel)
theorem p_106794654479 : Nat.Prime 106794654479 :=
  pratt 106794654479 7 [2, 773, 69078043]
    (consP p_2 (consP p_773 (consP p_69078043 nilP)))
    (by decide +kernel)
theorem p_9740295777161839867993181 : Nat.Prime 9740295777161839867993181 :=
  pratt 9740295777161839867993181 2 [2, 2, 5, 11, 19, 349, 62520281, 106794654479]
    (consP p_2 (consP p_2 (consP p_5 (consP p_11 (consP p_19 (consP p_349 (consP p_62520281 (consP p_106794654479 nilP))))))))
    (by decide +kernel)
theorem p_26427113444021 : Nat.Prime 26427113444021 :=
  pratt 26427113444021 2 [2, 2, 5, 19, 176779, 393401]
    (consP p_2 (consP p_2 (consP p_5 (consP p_19 (consP p_176779 (consP p_393401 nilP))))))
    (by decide +kernel)
theorem p_18611209782477829565950607 : Nat.Prime 18611209782477829565950607 :=
  pratt 18611209782477829565950607 5 [2, 53, 53, 61, 241, 8527, 26427113444021]
    (consP p_2 (consP p_53 (consP p_53 (consP p_61 (consP p_241 (consP p_8527 (consP p_26427113444021 nilP)))))))
    (by decide +kernel)
theorem p_60143202734561 : Nat.Prime 60143202734561 :=
  pratt 60143202734561 3 [2, 2, 2, 2, 2, 5, 11, 173, 503, 392699]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_5 (consP p_11 (consP p_173 (consP p_503 (consP p_392699 nilP))))))))))
    (by decide +kernel)
theorem p_59639322982050847943 : Nat.Prime 59639322982050847943 :=
  pratt 59639322982050847943 5 [2, 23, 21557, 60143202734561]
    (consP p_2 (consP p_23 (consP p_21557 (consP p_60143202734561 nilP))))
    (by decide +kernel)
theorem p_29095043716793506168992551 : Nat.Prime 29095043716793506168992551 :=
  pratt 29095043716793506168992551 11 [2, 5, 5, 11, 887, 59639322982050847943]
    (consP p_2 (consP p_5 (consP p_5 (consP p_11 (consP p_887 (consP p_59639322982050847943 nilP))))))
    (by decide +kernel)
theorem p_2682103 : Nat.Prime 2682103 :=
  pratt 2682103 6 [2, 3, 47, 9511]
    (consP p_2 (consP p_3 (consP p_47 (consP p_9511 nilP))))
    (by decide +kernel)
theorem p_24417271 : Nat.Prime 24417271 :=
  pratt 24417271 31 [2, 3, 3, 5, 17, 15959]
    (consP p_2 (consP p_3 (consP p_3 (consP p_5 (consP p_17 (consP p_15959 nilP))))))
    (by decide +kernel)
theorem p_23770249189570984307 : Nat.Prime 23770249189570984307 :=
  pratt 23770249189570984307 2 [2, 347, 523, 2682103, 24417271]
    (consP p_2 (consP p_347 (consP p_523 (consP p_2682103 (consP p_24417271 nilP)))))
    (by decide +kernel)
theorem p_76597155907476781546939573 : Nat.Prime 76597155907476781546939573 :=
  pratt 76597155907476781546939573 2 [2, 2, 3, 3, 3, 29837, 23770249189570984307]
    (consP p_2 (consP p_2 (consP p_3 (consP p_3 (consP p_3 (consP p_29837 (consP p_23770249189570984307 nilP)))))))
    (by decide +kernel)
theorem p_42422935061953 : Nat.Prime 42422935061953 :=
  pratt 42422935061953 10 [2, 2, 2, 2, 2, 2, 3, 3, 31, 47, 2003, 25237]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_3 (consP p_31 (consP p_47 (consP p_2003 (consP p_25237 nilP))))))))))))
    (by decide +kernel)
theorem p_915571784507069647 : Nat.Prime 915571784507069647 :=
  pratt 915571784507069647 3 [2, 3, 3, 11, 109, 42422935061953]
    (consP p_2 (consP p_3 (consP p_3 (consP p_11 (consP p_109 (consP p_42422935061953 nilP))))))
    (by decide +kernel)
theorem p_2421458477075072448903251 : Nat.Prime 2421458477075072448903251 :=
  pratt 2421458477075072448903251 2 [2, 5, 5, 5, 71, 149, 915571784507069647]
    (consP p_2 (consP p_5 (consP p_5 (consP p_5 (consP p_71 (consP p_149 (consP p_915571784507069647 nilP)))))))
    (by decide +kernel)
theorem p_150130425578654491832001563 : Nat.Prime 150130425578654491832001563 :=
  pratt 150130425578654491832001563 2 [2, 31, 2421458477075072448903251]
    (consP p_2 (consP p_31 (consP p_2421458477075072448903251 nilP)))
    (by decide +kernel)
theorem p_1642031 : Nat.Prime 1642031 :=
  pratt 1642031 37 [2, 5, 13, 17, 743]
    (consP p_2 (consP p_5 (consP p_13 (consP p_17 (consP p_743 nilP)))))
    (by decide +kernel)
theorem p_2099219 : Nat.Prime 2099219 :=
  pratt 2099219 2 [2, 11, 95419]
    (consP p_2 (consP p_11 (consP p_95419 nilP)))
    (by decide +kernel)
theorem p_68354769079 : Nat.Prime 68354769079 :=
  pratt 68354769079 3 [2, 3, 3, 3, 3, 3, 67, 2099219]
    (consP p_2 (consP p_3 (consP p_3 (consP p_3 (consP p_3 (consP p_3 (consP p_67 (consP p_2099219 nilP))))))))
    (by decide +kernel)
theorem p_739872020511097 : Nat.Prime 739872020511097 :=
  pratt 739872020511097 5 [2, 2, 2, 3, 11, 41, 68354769079]
    (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_11 (consP p_41 (consP p_68354769079 nilP)))))))
    (by decide +kernel)
theorem p_82612709972406284024477 : Nat.Prime 82612709972406284024477 :=
  pratt 82612709972406284024477 2 [2, 2, 17, 1642031, 739872020511097]
    (consP p_2 (consP p_2 (consP p_17 (consP p_1642031 (consP p_739872020511097 nilP)))))
    (by decide +kernel)
theorem p_312771719955530191316669923 : Nat.Prime 312771719955530191316669923 :=
  pratt 312771719955530191316669923 5 [2, 3, 631, 82612709972406284024477]
    (consP p_2 (consP p_3 (consP p_631 (consP p_82612709972406284024477 nilP))))
    (by decide +kernel)

-- Part B, upper bound

theorem card_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

/-- Any run has length at most 15: among 16 consecutive integers one is 8 mod 16. -/
theorem upper {k : ℕ} (hk : k ∈ OMA.S_oeis_a325116.runLengths 24) : k ≤ 15 := by
  obtain ⟨m, _, h⟩ := hk
  by_contra hlt
  have hi : (24 - m % 16) % 16 < k := by omega
  have hc := h _ hi
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 2 * (m + (24 - m % 16) % 16) = 2 ^ 4 * (2 * t + 1) :=
    ⟨(m + (24 - m % 16) % 16) / 16, by omega⟩
  have hcop : Nat.Coprime (2 ^ 4) (2 * t + 1) := by
    apply Nat.Coprime.pow_left
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  rw [ht, Nat.Coprime.card_divisors_mul hcop, card_prime_pow Nat.prime_two] at hc
  omega

-- Part B, divisor counts of products of powers of distinct primes

theorem cop_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) (a b : ℕ) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 (Nat.ne_of_lt h))

theorem card3 {N p q r a b c n : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h1 : p < q) (h2 : q < r)
    (hN : N = p ^ a * q ^ b * r ^ c) (hn : (a + 1) * (b + 1) * (c + 1) = n) :
    N.divisors.card = n := by
  have h12 : Nat.Coprime (p ^ a) (q ^ b) := cop_pow hp hq h1 a b
  have h123 : Nat.Coprime (p ^ a * q ^ b) (r ^ c) :=
    Nat.coprime_mul_iff_left.2 ⟨cop_pow hp hr (h1.trans h2) a c, cop_pow hq hr h2 b c⟩
  rw [hN, Nat.Coprime.card_divisors_mul h123, Nat.Coprime.card_divisors_mul h12,
    card_prime_pow hp, card_prime_pow hq, card_prime_pow hr, hn]

theorem card4 {N p q r s a b c d n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h1 : p < q) (h2 : q < r) (h3 : r < s)
    (hN : N = p ^ a * q ^ b * r ^ c * s ^ d)
    (hn : (a + 1) * (b + 1) * (c + 1) * (d + 1) = n) :
    N.divisors.card = n := by
  have h1234 : Nat.Coprime (p ^ a * q ^ b * r ^ c) (s ^ d) :=
    Nat.coprime_mul_iff_left.2
      ⟨Nat.coprime_mul_iff_left.2 ⟨cop_pow hp hs ((h1.trans h2).trans h3) a d,
        cop_pow hq hs (h2.trans h3) b d⟩, cop_pow hr hs h3 c d⟩
  rw [hN, Nat.Coprime.card_divisors_mul h1234,
    card3 (N := p ^ a * q ^ b * r ^ c) hp hq hr h1 h2 rfl rfl, card_prime_pow hs, hn]

-- Part B, the explicit run

theorem c0 : (2 * (11259781918399086887400117225 + 0)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 0))
    (p := 2) (q := 3) (r := 5) (s := 150130425578654491832001563)
    (a := 1) (b := 1) (c := 2) (d := 1) (n := 24)
    (by norm_num) (by norm_num) (by norm_num) p_150130425578654491832001563
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c1 : (2 * (11259781918399086887400117225 + 1)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 1))
    (p := 2) (q := 29) (r := 396585467) (s := 489514082488758491)
    (a := 2) (b := 1) (c := 1) (d := 1) (n := 24)
    (by norm_num) (by norm_num) p_396585467 p_489514082488758491
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c2 : (2 * (11259781918399086887400117225 + 2)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 2))
    (p := 2) (q := 41) (r := 51695107) (s := 129572496676559081)
    (a := 1) (b := 2) (c := 1) (d := 1) (n := 24)
    (by norm_num) (by norm_num) p_51695107 p_129572496676559081
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c3 : (2 * (11259781918399086887400117225 + 3)).divisors.card = 24 :=
  card3 (N := 2 * (11259781918399086887400117225 + 3))
    (p := 2) (q := 3) (r := 312771719955530191316669923)
    (a := 3) (b := 2) (c := 1) (n := 24)
    (by norm_num) (by norm_num) p_312771719955530191316669923
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c4 : (2 * (11259781918399086887400117225 + 4)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 4))
    (p := 2) (q := 23) (r := 173) (s := 123034866947114600428337)
    (a := 1) (b := 2) (c := 1) (d := 1) (n := 24)
    (by norm_num) (by norm_num) (by norm_num) p_123034866947114600428337
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c5 : (2 * (11259781918399086887400117225 + 5)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 5))
    (p := 2) (q := 5) (r := 1621) (s := 694619489105434107797663)
    (a := 2) (b := 1) (c := 1) (d := 1) (n := 24)
    (by norm_num) (by norm_num) (by norm_num) p_694619489105434107797663
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c6 : (2 * (11259781918399086887400117225 + 6)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 6))
    (p := 2) (q := 3) (r := 7) (s := 76597155907476781546939573)
    (a := 1) (b := 1) (c := 2) (d := 1) (n := 24)
    (by norm_num) (by norm_num) (by norm_num) p_76597155907476781546939573
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c7 : (2 * (11259781918399086887400117225 + 7)).divisors.card = 24 :=
  card3 (N := 2 * (11259781918399086887400117225 + 7))
    (p := 2) (q := 5678249408119) (r := 123935445472633)
    (a := 5) (b := 1) (c := 1) (n := 24)
    (by norm_num) p_5678249408119 p_123935445472633
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c8 : (2 * (11259781918399086887400117225 + 8)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 8))
    (p := 2) (q := 13) (r := 293) (s := 227392247478625257737749)
    (a := 1) (b := 2) (c := 1) (d := 1) (n := 24)
    (by norm_num) (by norm_num) (by norm_num) p_227392247478625257737749
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c9 : (2 * (11259781918399086887400117225 + 9)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 9))
    (p := 2) (q := 3) (r := 1999) (s := 938784552142661904902461)
    (a := 2) (b := 1) (c := 1) (d := 1) (n := 24)
    (by norm_num) (by norm_num) (by norm_num) p_938784552142661904902461
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c10 : (2 * (11259781918399086887400117225 + 10)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 10))
    (p := 2) (q := 5) (r := 11) (s := 18611209782477829565950607)
    (a := 1) (b := 1) (c := 2) (d := 1) (n := 24)
    (by norm_num) (by norm_num) (by norm_num) p_18611209782477829565950607
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c11 : (2 * (11259781918399086887400117225 + 11)).divisors.card = 24 :=
  card3 (N := 2 * (11259781918399086887400117225 + 11))
    (p := 2) (q := 17) (r := 9740295777161839867993181)
    (a := 3) (b := 2) (c := 1) (n := 24)
    (by norm_num) (by norm_num) p_9740295777161839867993181
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c12 : (2 * (11259781918399086887400117225 + 12)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 12))
    (p := 2) (q := 3) (r := 43) (s := 29095043716793506168992551)
    (a := 1) (b := 2) (c := 1) (d := 1) (n := 24)
    (by norm_num) (by norm_num) (by norm_num) p_29095043716793506168992551
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c13 : (2 * (11259781918399086887400117225 + 13)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 13))
    (p := 2) (q := 7) (r := 8756593) (s := 91847381399193294269)
    (a := 2) (b := 1) (c := 1) (d := 1) (n := 24)
    (by norm_num) (by norm_num) p_8756593 p_91847381399193294269
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem c14 : (2 * (11259781918399086887400117225 + 14)).divisors.card = 24 :=
  card4 (N := 2 * (11259781918399086887400117225 + 14))
    (p := 2) (q := 19) (r := 1550027) (s := 20122573109961547837)
    (a := 1) (b := 2) (c := 1) (d := 1) (n := 24)
    (by norm_num) (by norm_num) p_1550027 p_20122573109961547837
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem lower : 15 ∈ OMA.S_oeis_a325116.runLengths 24 := by
  refine ⟨11259781918399086887400117225, by norm_num, ?_⟩
  intro i hi
  interval_cases i
  exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14]

end OMA.A325116

theorem OMA.solution : type_of% @OMA.S_oeis_a325116.main := by
  refine ⟨OMA.A325116.lower, ?_⟩
  intro k hk
  exact OMA.A325116.upper hk
