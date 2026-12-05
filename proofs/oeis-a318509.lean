import OMAStatements.S_oeis_a318509
import Mathlib

open OMA.S_oeis_a318509

theorem s_even (k : ℕ) (hk : 1 ≤ k) : stern (2 * k) = stern k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) = j * 2 + 2 by ring, stern, if_pos (by omega)]
  congr 1
  omega

theorem s_odd (k : ℕ) (hk : 1 ≤ k) : stern (2 * k + 1) = stern k + stern (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, stern, if_neg (by omega)]
  congr 2 <;> omega

theorem stern_par (n : ℕ) : (stern n % 2 = 0 ↔ n % 3 = 0) ∧ (1 ≤ n → 0 < stern n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [stern]
    · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · have h1 := ih k (by omega)
        rw [s_even k (by omega)]
        refine ⟨?_, fun _ => h1.2 (by omega)⟩
        rw [h1.1]
        omega
      · have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        rw [s_odd k (by omega)]
        have p1 := h1.2 (by omega)
        have p2 := h2.2 (by omega)
        refine ⟨?_, fun _ => by omega⟩
        have a1 := h1.1
        have a2 := h2.1
        have b1 : stern k % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have b2 : stern (k + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        generalize stern k = x at *
        generalize stern (k + 1) = y at *
        have c1 : ¬ x % 2 = 0 ∨ k % 3 = 0 := by tauto
        have c2 : x % 2 = 0 ∨ ¬ k % 3 = 0 := by tauto
        have c3 : ¬ y % 2 = 0 ∨ (k + 1) % 3 = 0 := by tauto
        have c4 : y % 2 = 0 ∨ ¬ (k + 1) % 3 = 0 := by tauto
        have hk3 : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have e1 : (2 * k + 1) % 3 = (2 * (k % 3) + 1) % 3 := by omega
        have e2 : (k + 1) % 3 = (k % 3 + 1) % 3 := by omega
        rw [e1]
        rw [e2] at c3 c4
        clear a1 a2 h1 h2 e1 e2 ih
        generalize k % 3 = r at *
        rw [Nat.add_mod]
        interval_cases r <;>
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> rw [hx, hy] <;>
          constructor <;> intro h <;> omega

theorem stern_three : stern 3 = 2 := by
  rw [stern]; simp [stern]

theorem v2_list (L : List ℕ) (hL : ∀ p ∈ L, p.Prime) :
    padicValNat 2 (L.map stern).prod = L.count 3 ∧ 0 < (L.map stern).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := hL p (by simp)
    obtain ⟨ih1, ih2⟩ := ih (fun q hq => hL q (by simp [hq]))
    have hsp : 0 < stern p := (stern_par p).2 hp.one_lt.le
    simp only [List.map_cons, List.prod_cons]
    refine ⟨?_, Nat.mul_pos hsp ih2⟩
    rw [padicValNat.mul hsp.ne' ih2.ne', ih1, List.count_cons]
    by_cases h3 : p = 3
    · subst h3
      rw [stern_three]
      simp
      ring
    · have hnd : ¬ 3 ∣ p := by
        intro hd
        exact h3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd).symm
      have hodd := (stern_par p).1
      have : p % 3 ≠ 0 := by omega
      have : padicValNat 2 (stern p) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      rw [this]
      simp [h3]

theorem OMA.solution : type_of% @OMA.S_oeis_a318509.main := by
  intro n hn
  unfold a
  rw [(v2_list n.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)).1,
    Nat.primeFactorsList_count_eq, Nat.factorization_def n Nat.prime_three]
