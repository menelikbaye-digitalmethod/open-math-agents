import OMAReductions.R_oeis_a000926_R1

open OMA.S_oeis_a000926

private def checkB (n a : Nat) : Nat → Bool
  | 0 => true
  | b + 1 =>
    let ok :=
      if Nat.blt a (b + 1) && Nat.blt (a * (b + 1)) n then
        let c := (n - a * (b + 1)) / (a + (b + 1))
        !(Nat.blt (b + 1) c && Nat.beq (a * (b + 1) + (b + 1) * c + c * a) n)
      else true
    ok && checkB n a b

private lemma checkB_spec (n a m : Nat) (h : checkB n a m = true) :
    ∀ b c : Nat, a < b → b ≤ m → b < c → n ≠ a * b + b * c + c * a := by
  induction m with
  | zero => intro b c hab hb0; omega
  | succ m ih =>
    simp only [checkB, Bool.and_eq_true] at h
    intro b c hab hbm hbc hEq
    by_cases hbm' : b = m + 1
    · subst hbm'
      have h1 := h.1
      have hlt_ab : a * (m + 1) < n := by nlinarith
      rw [if_pos ⟨Nat.blt_eq.mpr hab, Nat.blt_eq.mpr hlt_ab⟩] at h1
      have hc_eq : (n - a * (m + 1)) / (a + (m + 1)) = c := by
        have hsub : n - a * (m + 1) = (a + (m + 1)) * c := by
          have : a * (m + 1) + (m + 1) * c + c * a = a * (m + 1) + (a + (m + 1)) * c := by ring
          omega
        rw [hsub, Nat.mul_div_cancel_left c (by omega)]
      rw [hc_eq] at h1
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Nat.blt_eq, Nat.beq_eq] at h1
      rcases h1 with hnotlt | hneq
      · have : Nat.blt (m + 1) c = true := Nat.blt_eq.mpr hbc
        rw [this] at hnotlt; exact absurd hnotlt (by decide)
      · have : Nat.beq (a * (m + 1) + (m + 1) * c + c * a) n = true := Nat.beq_eq.mpr hEq.symm
        rw [this] at hneq; exact absurd hneq (by decide)
    · exact ih h.2 b c hab (by omega) hbc hEq

private def checkA (n : Nat) : Nat → Bool
  | 0 => true
  | a + 1 => checkB n (a + 1) 42 && checkA n a

private lemma checkA_spec (n m : Nat) (h : checkA n m = true) :
    ∀ a b c : Nat, 0 < a → a ≤ m → a < b → b ≤ 42 → b < c → n ≠ a * b + b * c + c * a := by
  induction m with
  | zero => intro a b c ha0 ham; omega
  | succ m ih =>
    simp only [checkA, Bool.and_eq_true] at h
    intro a b c ha0 ham hab hb42 hbc hEq
    by_cases ham' : a = m + 1
    · subst ham'
      exact checkB_spec n (m + 1) 42 h.1 b c hab hb42 hbc hEq
    · exact ih h.2 a b c ha0 (by omega) hab hb42 hbc hEq

private def knownList : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30, 33, 37, 40, 42, 45,
   48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105, 112, 120, 130, 133, 165, 168, 177, 190, 210,
   232, 240, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848]

private lemma all_ok : knownList.all (fun n => Nat.ble 1 n && Nat.ble n 1848 && checkA n 24) = true := by
  decide +kernel

private lemma mem_knownList {n : Nat} (hn : n ∈ knownIdoneal) : n ∈ knownList := by
  revert n hn
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000926_R1.H1 := by
  intro n hn
  have hmem := mem_knownList hn
  have hok := List.all_eq_true.mp all_ok n hmem
  simp only [Bool.and_eq_true] at hok
  have hn1 : 1 ≤ n := Nat.ble_eq.mp hok.1.1
  have hn1848 : n ≤ 1848 := Nat.ble_eq.mp hok.1.2
  refine ⟨hn1, ?_⟩
  rintro ⟨a, b, c, ha0, hab, hbc, hEq⟩
  have ha24 : a ≤ 24 := by nlinarith
  have hb42 : b ≤ 42 := by nlinarith
  exact checkA_spec n 24 hok.2 a b c ha0 ha24 hab hb42 hbc hEq
