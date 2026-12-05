import OMAReductions.R_oeis_a141406_R1
import Mathlib

open OMA.S_oeis_a141406 Finset

namespace OMA.A141406

def go (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc => if n % (d + 1) = 0 then go n d (acc + (d + 1)) else go n d acc

def s2 (n : ℕ) : ℕ := go n (Nat.sqrt n) 0

def mx (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (s2 (lo + n)) (mx lo n)

theorem go_eq (n fuel acc : ℕ) :
    go n fuel acc =
      acc + ∑ d ∈ (range (fuel + 1)).filter (fun d => 0 < d ∧ n % d = 0), d := by
  induction fuel generalizing acc with
  | zero => simp [go, range_one]
  | succ f ih =>
    by_cases h : n % (f + 1) = 0
    · have hmem : f + 1 ∈ (range (f + 1 + 1)).filter (fun d => 0 < d ∧ n % d = 0) := by
        simp [h]
      have hrest : (range (f + 1)).filter (fun d => 0 < d ∧ n % d = 0) =
          ((range (f + 1 + 1)).filter (fun d => 0 < d ∧ n % d = 0)).erase (f + 1) := by
        ext d
        simp only [mem_filter, mem_range, mem_erase]
        constructor
        · intro ⟨hd, hpos, hmod⟩
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
        · intro ⟨hne, hd, hpos, hmod⟩
          refine ⟨?_, ?_, ?_⟩ <;> omega
      simp only [go, h, ite_true]
      rw [ih, hrest]
      have hsum :
          ∑ d ∈ ((range (f + 1 + 1)).filter (fun d => 0 < d ∧ n % d = 0)).erase (f + 1), d + (f + 1) =
            ∑ d ∈ (range (f + 1 + 1)).filter (fun d => 0 < d ∧ n % d = 0), d :=
        Finset.sum_erase_add
          ((range (f + 1 + 1)).filter (fun d => 0 < d ∧ n % d = 0))
          (fun d => d) hmem
      omega
    · have hrest : (range (f + 1)).filter (fun d => 0 < d ∧ n % d = 0) =
          (range (f + 1 + 1)).filter (fun d => 0 < d ∧ n % d = 0) := by
        ext d
        simp only [mem_filter, mem_range]
        constructor
        · intro ⟨hd, hpos, hmod⟩
          refine ⟨?_, ?_, ?_⟩ <;> omega
        · intro ⟨hd, hpos, hmod⟩
          have hne : d ≠ f + 1 := by
            rintro rfl
            exact h hmod
          refine ⟨?_, ?_, ?_⟩ <;> omega
      simp only [go, h, ite_false]
      rw [ih, hrest]

theorem s2_eq (n : ℕ) (hn : 0 < n) : s2 n = S2 n := by
  have hfin :
      (range (Nat.sqrt n + 1)).filter (fun d => 0 < d ∧ n % d = 0) =
        (Nat.divisors n).filter (fun d => d * d ≤ n) := by
    ext d
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    constructor
    · intro ⟨hlt, hpos, hmod⟩
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hle : d ≤ Nat.sqrt n := Nat.lt_succ_iff.mp hlt
      exact ⟨⟨hdvd, hn.ne'⟩, (Nat.le_sqrt).mp hle⟩
    · intro ⟨⟨hdvd, _⟩, hsq⟩
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hle : d ≤ Nat.sqrt n := (Nat.le_sqrt).mpr hsq
      exact ⟨Nat.lt_succ_of_le hle, hpos, Nat.mod_eq_zero_of_dvd hdvd⟩
  unfold s2 S2
  rw [go_eq, zero_add, hfin]

theorem mx_spec (lo len : ℕ) : ∀ m, lo ≤ m → m < lo + len → s2 m ≤ mx lo len := by
  induction len with
  | zero => intro m _ hlt; omega
  | succ n ih =>
    intro m hm hlt
    rw [mx.eq_2]
    by_cases hlast : m = lo + n
    · rw [hlast]
      exact le_max_left _ _
    · exact le_trans (ih m hm (by omega)) (le_max_right _ _)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 4000 in
theorem s2_2520 : s2 2520 = 435 := by
  decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 4000 in
theorem s2_3600 : s2 3600 = 487 := by
  decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 4000 in
theorem chunk_vals :
    mx 1 200 = 52 ∧
    mx 201 200 = 93 ∧
    mx 401 200 = 110 ∧
    mx 601 200 = 153 ∧
    mx 801 200 = 180 ∧
    mx 1001 200 = 194 ∧
    mx 1201 200 = 240 ∧
    mx 1401 200 = 251 ∧
    mx 1601 200 = 301 ∧
    mx 1801 200 = 281 ∧
    mx 2001 200 = 331 ∧
    mx 2201 200 = 301 ∧
    mx 2401 200 = 435 ∧
    mx 2601 200 = 354 ∧
    mx 2801 200 = 384 ∧
    mx 3001 200 = 380 ∧
    mx 3201 200 = 479 ∧
    mx 3401 199 = 340 := by
  decide +kernel

theorem s2_le (m : ℕ) (hm : 0 < m) (hlt : m < 3600) : s2 m ≤ 479 := by
  rcases chunk_vals with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩
  by_cases h0 : m < 201
  · have hmlo : 1 ≤ m := by omega
    have hltm : m < 1 + 200 := by omega
    have hs := mx_spec 1 200 m hmlo hltm
    rw [c0] at hs
    omega
  ·
    by_cases h1 : m < 401
    · have hmlo : 201 ≤ m := by omega
      have hltm : m < 201 + 200 := by omega
      have hs := mx_spec 201 200 m hmlo hltm
      rw [c1] at hs
      omega
    ·
      by_cases h2 : m < 601
      · have hmlo : 401 ≤ m := by omega
        have hltm : m < 401 + 200 := by omega
        have hs := mx_spec 401 200 m hmlo hltm
        rw [c2] at hs
        omega
      ·
        by_cases h3 : m < 801
        · have hmlo : 601 ≤ m := by omega
          have hltm : m < 601 + 200 := by omega
          have hs := mx_spec 601 200 m hmlo hltm
          rw [c3] at hs
          omega
        ·
          by_cases h4 : m < 1001
          · have hmlo : 801 ≤ m := by omega
            have hltm : m < 801 + 200 := by omega
            have hs := mx_spec 801 200 m hmlo hltm
            rw [c4] at hs
            omega
          ·
            by_cases h5 : m < 1201
            · have hmlo : 1001 ≤ m := by omega
              have hltm : m < 1001 + 200 := by omega
              have hs := mx_spec 1001 200 m hmlo hltm
              rw [c5] at hs
              omega
            ·
              by_cases h6 : m < 1401
              · have hmlo : 1201 ≤ m := by omega
                have hltm : m < 1201 + 200 := by omega
                have hs := mx_spec 1201 200 m hmlo hltm
                rw [c6] at hs
                omega
              ·
                by_cases h7 : m < 1601
                · have hmlo : 1401 ≤ m := by omega
                  have hltm : m < 1401 + 200 := by omega
                  have hs := mx_spec 1401 200 m hmlo hltm
                  rw [c7] at hs
                  omega
                ·
                  by_cases h8 : m < 1801
                  · have hmlo : 1601 ≤ m := by omega
                    have hltm : m < 1601 + 200 := by omega
                    have hs := mx_spec 1601 200 m hmlo hltm
                    rw [c8] at hs
                    omega
                  ·
                    by_cases h9 : m < 2001
                    · have hmlo : 1801 ≤ m := by omega
                      have hltm : m < 1801 + 200 := by omega
                      have hs := mx_spec 1801 200 m hmlo hltm
                      rw [c9] at hs
                      omega
                    ·
                      by_cases h10 : m < 2201
                      · have hmlo : 2001 ≤ m := by omega
                        have hltm : m < 2001 + 200 := by omega
                        have hs := mx_spec 2001 200 m hmlo hltm
                        rw [c10] at hs
                        omega
                      ·
                        by_cases h11 : m < 2401
                        · have hmlo : 2201 ≤ m := by omega
                          have hltm : m < 2201 + 200 := by omega
                          have hs := mx_spec 2201 200 m hmlo hltm
                          rw [c11] at hs
                          omega
                        ·
                          by_cases h12 : m < 2601
                          · have hmlo : 2401 ≤ m := by omega
                            have hltm : m < 2401 + 200 := by omega
                            have hs := mx_spec 2401 200 m hmlo hltm
                            rw [c12] at hs
                            omega
                          ·
                            by_cases h13 : m < 2801
                            · have hmlo : 2601 ≤ m := by omega
                              have hltm : m < 2601 + 200 := by omega
                              have hs := mx_spec 2601 200 m hmlo hltm
                              rw [c13] at hs
                              omega
                            ·
                              by_cases h14 : m < 3001
                              · have hmlo : 2801 ≤ m := by omega
                                have hltm : m < 2801 + 200 := by omega
                                have hs := mx_spec 2801 200 m hmlo hltm
                                rw [c14] at hs
                                omega
                              ·
                                by_cases h15 : m < 3201
                                · have hmlo : 3001 ≤ m := by omega
                                  have hltm : m < 3001 + 200 := by omega
                                  have hs := mx_spec 3001 200 m hmlo hltm
                                  rw [c15] at hs
                                  omega
                                ·
                                  by_cases h16 : m < 3401
                                  · have hmlo : 3201 ≤ m := by omega
                                    have hltm : m < 3201 + 200 := by omega
                                    have hs := mx_spec 3201 200 m hmlo hltm
                                    rw [c16] at hs
                                    omega
                                  ·
                                    by_cases h17 : m < 3600
                                    · have hmlo : 3401 ≤ m := by omega
                                      have hltm : m < 3401 + 199 := by omega
                                      have hs := mx_spec 3401 199 m hmlo hltm
                                      rw [c17] at hs
                                      omega
                                    ·
                                      omega
end OMA.A141406

open Finset OMA.S_oeis_a141406 OMA.A141406

theorem OMA.solution : OMA.R_oeis_a141406_R1.H1 := by
  unfold OMA.R_oeis_a141406_R1.H1
  change 1 ≤ 3600 ∧ Xor (P 3600) (Q 3600)
  refine ⟨by omega, ?_⟩
  unfold Xor
  refine Or.inr ⟨?_, ?_⟩
  · intro m hm1 hmn
    have hs : S2 m ≤ 479 := by
      rw [← s2_eq m hm1]
      exact s2_le m hm1 hmn
    have hbig : S2 3600 = 487 := by
      rw [← s2_eq 3600 (by omega)]
      exact s2_3600
    omega
  · intro hP
    have hlt := hP 2520 (by omega) (by omega)
    have h2520 : S1 2520 = S2 2520 := by
      unfold S1 S2
      apply congrArg (fun s => ∑ d ∈ s, d)
      ext d
      simp only [mem_filter]
      constructor
      · intro ⟨hd, hlt'⟩
        exact ⟨hd, le_of_lt hlt'⟩
      · intro ⟨hd, hle⟩
        refine ⟨hd, ?_⟩
        by_contra hge
        have heq : d * d = 2520 := by omega
        by_cases hd50 : d ≤ 50
        · have hmul : d * d ≤ 50 * 50 := Nat.mul_le_mul hd50 hd50
          have : (50 : ℕ) * 50 = 2500 := by norm_num
          omega
        · have hd51 : 51 ≤ d := by omega
          have hmul : 51 * 51 ≤ d * d := Nat.mul_le_mul hd51 hd51
          have : (51 : ℕ) * 51 = 2601 := by norm_num
          omega
    have hsmall : S2 2520 = 435 := by
      rw [← s2_eq 2520 (by omega)]
      exact s2_2520
    have h60 : (60 : ℕ) * 60 = 3600 := by norm_num
    have h3600 : S1 3600 + 60 = S2 3600 := by
      unfold S1 S2
      have hmem : 60 ∈ (Nat.divisors 3600).filter (fun d => d * d ≤ 3600) := by
        simp [Nat.mem_divisors, h60]
      have hrest :
          (Nat.divisors 3600).filter (fun d => d * d < 3600) =
            ((Nat.divisors 3600).filter (fun d => d * d ≤ 3600)).erase 60 := by
        ext d
        simp only [mem_filter, mem_erase, Nat.mem_divisors]
        constructor
        · intro ⟨⟨hdvd, hn⟩, hlt'⟩
          have hne : d ≠ 60 := by
            intro hd
            rw [hd, h60] at hlt'
            omega
          exact ⟨hne, ⟨hdvd, hn⟩, le_of_lt hlt'⟩
        · intro ⟨hne, ⟨hdvd, hn⟩, hle⟩
          refine ⟨⟨hdvd, hn⟩, ?_⟩
          by_contra hge
          have heq : d * d = 3600 := by omega
          have hd : d = 60 := by
            have hdroot : d = Nat.sqrt (d * d) := (Nat.sqrt_eq d).symm
            rw [heq] at hdroot
            have hroot : Nat.sqrt 3600 = 60 := by
              rw [← h60]
              exact Nat.sqrt_eq 60
            rw [hroot] at hdroot
            exact hdroot
          exact hne hd
      rw [hrest]
      exact Finset.sum_erase_add
        ((Nat.divisors 3600).filter (fun d => d * d ≤ 3600))
        (fun d => d) hmem
    have hbig : S2 3600 = 487 := by
      rw [← s2_eq 3600 (by omega)]
      exact s2_3600
    omega
