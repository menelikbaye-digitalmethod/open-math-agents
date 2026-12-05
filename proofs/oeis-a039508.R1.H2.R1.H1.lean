import OMAReductions.R_oeis_a039508_R1_H2_R1
import Mathlib

/-! Stopping-time certificates for the `3x + 5` map on the classes `x = 2^j q + r`. -/

private lemma T_ev {A B : ℕ} (hA : A % 2 = 0) (hB : B % 2 = 0) (q : ℕ) :
    OMA.S_oeis_a039508.T (A * q + B) = A / 2 * q + B / 2 := by
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hA
  obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hB
  subst ha
  subst hb
  unfold OMA.S_oeis_a039508.T
  have hm : ((2*a)*q + 2*b) % 2 = 0 := by
    rw [show (2*a)*q + 2*b = 2*(a*q+b) by ring]
    exact Nat.mul_mod_right 2 (a*q+b)
  rw [if_pos hm]
  have h1 : (2*a)/2 = a := by omega
  have h2 : (2*b)/2 = b := by omega
  rw [h1, h2, show (2*a)*q + 2*b = 2*(a*q+b) by ring]
  exact Nat.mul_div_right (a*q+b) (m := 2) (by norm_num)

private lemma T_od {A B : ℕ} (hA : A % 2 = 0) (hB : B % 2 = 1) (q : ℕ) :
    OMA.S_oeis_a039508.T (A * q + B) = (3 * A) * q + (3 * B + 5) := by
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hA
  obtain ⟨c, hc⟩ : ∃ c, B = 2*c + 1 := ⟨B/2, by omega⟩
  subst ha
  subst hc
  unfold OMA.S_oeis_a039508.T
  have hm : ((2*a)*q + (2*c+1)) % 2 = 1 := by
    rw [show (2*a)*q + (2*c+1) = 2*(a*q+c)+1 by ring, Nat.add_mod, Nat.mul_mod_right]
  rw [if_neg (by rw [hm]; decide)]
  ring

lemma OMA.A039508.c12_43 (x : ℕ) (h : x % 4096 = 43) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 43 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 43) = 2187 * q + 26 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_91 (x : ℕ) (h : x % 4096 = 91) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 91 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 91) = 2187 * q + 52 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_299 (x : ℕ) (h : x % 4096 = 299) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 299 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 299) = 2187 * q + 163 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_323 (x : ℕ) (h : x % 4096 = 323) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 323 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 323) = 2187 * q + 176 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_579 (x : ℕ) (h : x % 4096 = 579) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 579 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 579) = 2187 * q + 313 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_647 (x : ℕ) (h : x % 4096 = 647) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 647 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 647) = 2187 * q + 349 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_667 (x : ℕ) (h : x % 4096 = 667) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 667 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 667) = 2187 * q + 359 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_743 (x : ℕ) (h : x % 4096 = 743) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 743 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 743) = 2187 * q + 401 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_923 (x : ℕ) (h : x % 4096 = 923) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 923 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 923) = 2187 * q + 496 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_999 (x : ℕ) (h : x % 4096 = 999) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 999 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 999) = 2187 * q + 538 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_1083 (x : ℕ) (h : x % 4096 = 1083) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1083 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 1083) = 2187 * q + 581 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_1155 (x : ℕ) (h : x % 4096 = 1155) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1155 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 1155) = 2187 * q + 620 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_1339 (x : ℕ) (h : x % 4096 = 1339) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1339 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 1339) = 2187 * q + 718 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_1411 (x : ℕ) (h : x % 4096 = 1411) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1411 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 1411) = 2187 * q + 757 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_1915 (x : ℕ) (h : x % 4096 = 1915) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1915 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 1915) = 2187 * q + 1025 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_1963 (x : ℕ) (h : x % 4096 = 1963) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1963 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 1963) = 2187 * q + 1051 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_1991 (x : ℕ) (h : x % 4096 = 1991) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1991 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 1991) = 2187 * q + 1067 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_2059 (x : ℕ) (h : x % 4096 = 2059) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 2059 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 2059) = 2187 * q + 1103 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_2247 (x : ℕ) (h : x % 4096 = 2247) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 2247 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 2247) = 2187 * q + 1204 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_2315 (x : ℕ) (h : x % 4096 = 2315) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 2315 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 2315) = 2187 * q + 1240 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_2587 (x : ℕ) (h : x % 4096 = 2587) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 2587 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 2587) = 2187 * q + 1384 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_2823 (x : ℕ) (h : x % 4096 = 2823) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 2823 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 2823) = 2187 * q + 1511 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_3003 (x : ℕ) (h : x % 4096 = 3003) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3003 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 3003) = 2187 * q + 1606 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_3075 (x : ℕ) (h : x % 4096 = 3075) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3075 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 3075) = 2187 * q + 1645 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_3079 (x : ℕ) (h : x % 4096 = 3079) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3079 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 3079) = 2187 * q + 1648 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_3171 (x : ℕ) (h : x % 4096 = 3171) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3171 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 3171) = 2187 * q + 1697 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_3307 (x : ℕ) (h : x % 4096 = 3307) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3307 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 3307) = 2187 * q + 1769 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_3427 (x : ℕ) (h : x % 4096 = 3427) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3427 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 3427) = 2187 * q + 1834 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_3563 (x : ℕ) (h : x % 4096 = 3563) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3563 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 3563) = 2187 * q + 1906 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

lemma OMA.A039508.c12_3931 (x : ℕ) (h : x % 4096 = 3931) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)  := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3931 := ⟨x / 4096, by omega⟩
  rw [hq]
  have key : OMA.S_oeis_a039508.T^[19] (4096 * q + 3931) = 2187 * q + 2102 := by
    simp [Function.iterate_succ_apply', T_ev, T_od]
  exact ⟨19, Or.inl (by rw [key]; omega)⟩

theorem OMA.solution : OMA.R_oeis_a039508_R1_H2_R1.H1 := by
  intro x _ _ hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.A039508.c12_43 x h
  · exact OMA.A039508.c12_91 x h
  · exact OMA.A039508.c12_299 x h
  · exact OMA.A039508.c12_323 x h
  · exact OMA.A039508.c12_579 x h
  · exact OMA.A039508.c12_647 x h
  · exact OMA.A039508.c12_667 x h
  · exact OMA.A039508.c12_743 x h
  · exact OMA.A039508.c12_923 x h
  · exact OMA.A039508.c12_999 x h
  · exact OMA.A039508.c12_1083 x h
  · exact OMA.A039508.c12_1155 x h
  · exact OMA.A039508.c12_1339 x h
  · exact OMA.A039508.c12_1411 x h
  · exact OMA.A039508.c12_1915 x h
  · exact OMA.A039508.c12_1963 x h
  · exact OMA.A039508.c12_1991 x h
  · exact OMA.A039508.c12_2059 x h
  · exact OMA.A039508.c12_2247 x h
  · exact OMA.A039508.c12_2315 x h
  · exact OMA.A039508.c12_2587 x h
  · exact OMA.A039508.c12_2823 x h
  · exact OMA.A039508.c12_3003 x h
  · exact OMA.A039508.c12_3075 x h
  · exact OMA.A039508.c12_3079 x h
  · exact OMA.A039508.c12_3171 x h
  · exact OMA.A039508.c12_3307 x h
  · exact OMA.A039508.c12_3427 x h
  · exact OMA.A039508.c12_3563 x h
  · exact OMA.A039508.c12_3931 x h
