import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1
import Mathlib

namespace E677R2H2R1H2R1H2
open Finset

lemma L_dvd_prod (n k : ℕ) : (Ioc n (n+k)).lcm id ∣ ∏ x ∈ Ioc n (n+k), x :=
  Finset.lcm_dvd (fun x hx => Finset.dvd_prod_of_mem _ hx)

lemma prod_pos' (n k : ℕ) : 0 < ∏ x ∈ Ioc n (n+k), x :=
  Finset.prod_pos (fun x hx => by simp only [mem_Ioc] at hx; omega)

lemma upper (n k : ℕ) : (Ioc n (n+k)).lcm id ≤ (n+k)^k := by
  calc (Ioc n (n+k)).lcm id ≤ ∏ x ∈ Ioc n (n+k), x := Nat.le_of_dvd (prod_pos' n k) (L_dvd_prod n k)
    _ ≤ (n+k)^(Ioc n (n+k)).card :=
        Finset.prod_le_pow_card _ _ _ (fun x hx => by simp only [mem_Ioc] at hx; omega)
    _ = (n+k)^k := by simp

lemma gcd_lcm_dvd (a : ℕ) (S : Finset ℕ) : Nat.gcd a (S.lcm id) ∣ ∏ x ∈ S, Nat.gcd a x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.lcm_insert, Finset.prod_insert hx]
    have h1 : Nat.gcd a (GCDMonoid.lcm (id x) (S.lcm id)) ∣ Nat.gcd a (x * S.lcm id) :=
      Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.lcm_dvd_mul x (S.lcm id))
    have h2 : Nat.gcd a (x * S.lcm id) ∣ Nat.gcd a x * Nat.gcd a (S.lcm id) :=
      gcd_mul_dvd_mul_gcd a x (S.lcm id)
    exact h1.trans (h2.trans (Nat.mul_dvd_mul_left _ ih))

lemma lower (m : ℕ) : ∀ k, ∏ x ∈ Ioc m (m+k), x ≤ (Ioc m (m+k)).lcm id * k^(k*k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hins : Ioc m (m+(k+1)) = insert (m+k+1) (Ioc m (m+k)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot : m+k+1 ∉ Ioc m (m+k) := by simp only [mem_Ioc]; omega
    rw [hins, Finset.prod_insert hnot, Finset.lcm_insert]
    set a := m+k+1
    set L := (Ioc m (m+k)).lcm id
    set P := ∏ x ∈ Ioc m (m+k), x
    have hg : Nat.gcd a L ≤ k^k := by
      have hpos : 0 < ∏ x ∈ Ioc m (m+k), Nat.gcd a x :=
        Finset.prod_pos (fun x hx => Nat.gcd_pos_of_pos_left _ (by omega))
      calc Nat.gcd a L ≤ ∏ x ∈ Ioc m (m+k), Nat.gcd a x := Nat.le_of_dvd hpos (gcd_lcm_dvd a _)
        _ ≤ k^(Ioc m (m+k)).card := by
          apply Finset.prod_le_pow_card
          intro x hx
          simp only [mem_Ioc] at hx
          have hd : Nat.gcd a x ∣ a - x := Nat.dvd_sub (Nat.gcd_dvd_left a x) (Nat.gcd_dvd_right a x)
          have := Nat.le_of_dvd (by omega) hd
          omega
        _ = k^k := by simp
    have hgl : Nat.gcd a L * GCDMonoid.lcm (id a) L = a * L := Nat.gcd_mul_lcm a L
    have hk : k^k * k^(k*k) ≤ (k+1)^((k+1)*(k+1)) := by
      rw [← pow_add]
      calc k^(k + k*k) ≤ (k+1)^(k+k*k) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (k+1)^((k+1)*(k+1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    calc a * P ≤ a * (L * k^(k*k)) := Nat.mul_le_mul_left _ ih
      _ = (Nat.gcd a L * GCDMonoid.lcm (id a) L) * k^(k*k) := by rw [hgl]; ring
      _ ≤ (k^k * GCDMonoid.lcm (id a) L) * k^(k*k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg)
      _ = GCDMonoid.lcm (id a) L * (k^k * k^(k*k)) := by ring
      _ ≤ GCDMonoid.lcm (id a) L * (k+1)^((k+1)*(k+1)) := Nat.mul_le_mul_left _ hk

end E677R2H2R1H2R1H2

open E677R2H2R1H2R1H2 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.H2 := by
  intro m n k hk hm heq
  have h1 : (m+1)^k ≤ ∏ x ∈ Finset.Ioc m (m+k), x := by
    calc (m+1)^k = (m+1)^(Finset.Ioc m (m+k)).card := by simp
      _ ≤ _ := Finset.pow_card_le_prod _ _ _ (fun x hx => by simp only [Finset.mem_Ioc] at hx; omega)
  have h2 := lower m k
  have h3 : Finset.lcmInterval m k = (Finset.Ioc m (m+k)).lcm id := rfl
  have h4 : Finset.lcmInterval n k = (Finset.Ioc n (n+k)).lcm id := rfl
  rw [h3, h4] at heq
  rw [heq] at h2
  have h5 := upper n k
  set C := k^(k*k)
  have hC : 1 ≤ C := Nat.one_le_pow _ _ (by omega)
  -- (m+1)^k ≤ (n+k)^k * C
  have h6 : (m+1)^k ≤ (n+k)^k * C :=
    h1.trans (h2.trans (Nat.mul_le_mul_right _ h5))
  -- but m+1 > C * (n+k) ≥ ..., so (m+1)^k > C^k (n+k)^k ≥ C (n+k)^k
  have h7 : (C * (n+k))^k < (m+1)^k := Nat.pow_lt_pow_left (by omega) (by omega)
  have h8 : C * (n+k)^k ≤ (C * (n+k))^k := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by
      calc C = C^1 := (pow_one C).symm
        _ ≤ C^k := Nat.pow_le_pow_right hC hk)
  rw [mul_comm] at h8
  omega
