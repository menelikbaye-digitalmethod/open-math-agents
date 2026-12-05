import OMAStatements.S_oeis_a066888
import Mathlib

/-!
# A066888: the conjecture holds up to `n = 2000`

`H1` and `H2` split the remaining tail `2000 < n` by parity. The range `1 ≤ n ≤ 2000`
is proved outright below: for each `n` the prime `pw n = T n + 1 + off n` lies in
`(T n, T (n+1)]`, where `off` reads the offset table `C` (30 offsets per block), and
primality is certified by trial division against every integer `2 ≤ d < 1420` (`pr`,
sound below `1420 ^ 2` because a composite number has a least prime factor `q` with
`q * q ≤ n`).
-/

namespace OMA.R_oeis_a066888_R2

open OMA.S_oeis_a066888

/-- Trial division against every integer below `1420`, sound below `1420 ^ 2`. -/
private def pr (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 1420 ^ 2) &&
    (List.range 1418).all (fun i => decide (n < (i + 2) * (i + 2)) || decide (n % (i + 2) ≠ 0))

private theorem pr_sound {n : ℕ} (h : pr n = true) : Nat.Prime n := by
  unfold pr at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h2, hb⟩, hall⟩ := h
  have h2' : 2 ≤ n := of_decide_eq_true h2
  have hb' : n < 1420 ^ 2 := of_decide_eq_true hb
  by_contra hnp
  have hn0 : 0 < n := by omega
  have hqprime : Nat.Prime (Nat.minFac n) := Nat.minFac_prime (by omega)
  have hqdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hq2 : 2 ≤ Nat.minFac n := hqprime.two_le
  have hqsq : Nat.minFac n * Nat.minFac n ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self hn0 hnp
  have hq1420 : Nat.minFac n < 1420 := by
    rw [← Nat.mul_self_lt_mul_self_iff]
    calc Nat.minFac n * Nat.minFac n ≤ n := hqsq
      _ < 1420 * 1420 := by simpa [pow_two] using hb'
  have hi : Nat.minFac n - 2 ∈ List.range 1418 := by rw [List.mem_range]; omega
  have hall' := List.all_eq_true.mp hall (Nat.minFac n - 2) hi
  rw [Bool.or_eq_true] at hall'
  rcases hall' with hlt | hmod
  · have h1 : n < (Nat.minFac n - 2 + 2) * (Nat.minFac n - 2 + 2) := of_decide_eq_true hlt
    have he : Nat.minFac n - 2 + 2 = Nat.minFac n := by omega
    rw [he] at h1
    omega
  · have h1 : n % (Nat.minFac n - 2 + 2) ≠ 0 := of_decide_eq_true hmod
    have he : Nat.minFac n - 2 + 2 = Nat.minFac n := by omega
    rw [he] at h1
    exact h1 (Nat.dvd_iff_mod_eq_zero.mp hqdvd)

/-- `C i` lists the offsets of `n = 30 * i + 1, …, 30 * i + 30`. -/
private def C : ℕ → List ℕ
  | 0 => [0, 1, 0, 0, 1, 1, 0, 0, 1, 3, 0, 0, 5, 1, 6, 0, 3, 1, 0, 0, 1, 3, 0, 6, 5, 1, 0, 2, 3, 1]
  | 1 => [2, 12, 1, 3, 0, 6, 5, 1, 6, 0, 1, 3, 0, 0, 3, 5, 0, 4, 3, 1, 0, 2, 1, 1, 2, 0, 3, 9, 6, 0]
  | 2 => [9, 19, 0, 0, 7, 1, 2, 0, 1, 17, 0, 4, 5, 1, 0, 0, 7, 1, 2, 10, 1, 3, 4, 0, 3, 19, 4, 0, 1, 3]
  | 3 => [14, 4, 1, 15, 0, 0, 5, 9, 0, 0, 1, 7, 24, 10, 3, 11, 0, 10, 11, 7, 0, 0, 7, 7, 2, 4, 3, 5, 10, 22]
  | 4 => [11, 3, 12, 2, 1, 7, 18, 6, 1, 5, 0, 0, 11, 3, 0, 2, 7, 9, 2, 0, 25, 5, 4, 12, 3, 1, 4, 0, 1, 3]
  | 5 => [6, 4, 1, 3, 6, 4, 5, 7, 0, 8, 1, 13, 0, 6, 1, 11, 0, 0, 3, 1, 6, 0, 1, 1, 0, 4, 7, 5, 0, 10]
  | 6 => [5, 3, 6, 0, 1, 1, 0, 16, 1, 3, 4, 10, 9, 1, 10, 2, 3, 7, 12, 0, 21, 3, 0, 10, 5, 1, 0, 0, 15, 1]
  | 7 => [0, 34, 15, 5, 6, 10, 9, 1, 0, 6, 1, 9, 0, 18, 13, 5, 10, 0, 3, 7, 4, 2, 9, 13, 2, 0, 7, 5, 6, 0]
  | 8 => [5, 7, 16, 26, 1, 7, 2, 4, 13, 3, 0, 4, 9, 15, 6, 12, 7, 1, 8, 0, 19, 3, 4, 0, 5, 9, 18, 14, 3, 1]
  | 9 => [0, 10, 7, 15, 0, 4, 39, 1, 18, 0, 1, 25, 2, 0, 3, 5, 4, 0, 5, 1, 0, 8, 21, 25, 0, 4, 3, 11, 0, 10]
  | 10 => [29, 3, 4, 20, 13, 21, 0, 4, 7, 15, 6, 18, 15, 3, 12, 0, 7, 1, 2, 0, 1, 5, 34, 16, 5, 7, 0, 2, 1, 1]
  | 11 => [2, 12, 7, 3, 18, 12, 3, 9, 6, 2, 1, 3, 0, 0, 7, 5, 4, 0, 15, 15, 4, 0, 1, 15, 6, 12, 3, 9, 0, 16]
  | 12 => [11, 3, 0, 0, 1, 7, 2, 4, 13, 3, 4, 0, 9, 13, 0, 0, 3, 1, 8, 30, 25, 27, 10, 18, 5, 7, 0, 12, 13, 3]
  | 13 => [12, 0, 9, 23, 18, 0, 27, 9, 0, 6, 1, 9, 2, 6, 1, 11, 18, 0, 11, 7, 6, 2, 21, 3, 2, 6, 25, 11, 0, 0]
  | 14 => [11, 7, 4, 6, 1, 19, 2, 0, 1, 3, 0, 0, 5, 1, 6, 0, 3, 7, 0, 0, 1, 15, 0, 10, 5, 7, 0, 14, 1, 1]
  | 15 => [2, 18, 9, 3, 28, 10, 5, 25, 30, 0, 9, 3, 24, 0, 1, 9, 0, 4, 5, 25, 30, 8, 1, 1, 0, 10, 9, 5, 6, 18]
  | 16 => [9, 7, 16, 0, 21, 1, 2, 4, 3, 3, 24, 4, 15, 1, 0, 2, 3, 25, 2, 10, 1, 3, 0, 0, 15, 1, 34, 0, 7, 1]
  | 17 => [0, 28, 7, 5, 16, 0, 15, 15, 6, 0, 31, 7, 2, 16, 1, 15, 4, 4, 5, 1, 10, 14, 7, 21, 6, 30, 7, 15, 0, 6]
  | 18 => [5, 9, 6, 2, 7, 1, 14, 0, 3, 5, 0, 0, 9, 3, 0, 2, 9, 45, 0, 0, 7, 5, 4, 6, 3, 19, 4, 2, 43, 3]
  | 19 => [0, 4, 19, 11, 0, 6, 27, 7, 0, 0, 7, 3, 2, 6, 21, 9, 4, 10, 17, 1, 6, 14, 1, 25, 8, 0, 9, 5, 16, 6]
  | 20 => [5, 9, 0, 0, 1, 21, 24, 0, 1, 21, 36, 18, 5, 21, 0, 14, 3, 9, 8, 18, 1, 3, 0, 22, 33, 19, 0, 0, 3, 3]
  | 21 => [2, 0, 9, 11, 6, 0, 3, 1, 0, 8, 1, 3, 14, 18, 1, 9, 10, 0, 3, 7, 0, 2, 1, 3, 8, 0, 3, 17, 18, 0]
  | 22 => [5, 9, 6, 2, 1, 1, 0, 16, 13, 11, 0, 0, 11, 13, 30, 2, 3, 7, 0, 6, 37, 3, 4, 0, 3, 19, 0, 2, 1, 1]
  | 23 => [0, 0, 1, 3, 0, 34, 5, 1, 16, 32, 21, 15, 6, 0, 1, 11, 0, 6, 5, 3, 16, 24, 15, 3, 0, 0, 3, 5, 6, 16]
  | 24 => [35, 7, 12, 8, 7, 7, 2, 24, 3, 5, 4, 4, 11, 3, 12, 0, 13, 1, 2, 0, 19, 3, 4, 16, 3, 7, 18, 2, 3, 1]
  | 25 => [0, 4, 27, 15, 30, 16, 23, 7, 6, 0, 9, 3, 14, 0, 25, 5, 0, 16, 5, 7, 0, 20, 19, 7, 18, 10, 7, 17, 6, 6]
  | 26 => [5, 3, 4, 12, 1, 1, 2, 0, 3, 5, 4, 30, 5, 1, 12, 2, 3, 7, 0, 0, 1, 5, 0, 12, 3, 7, 28, 26, 1, 25]
  | 27 => [0, 18, 7, 5, 40, 0, 3, 1, 16, 2, 21, 9, 14, 6, 31, 5, 0, 12, 3, 7, 4, 0, 39, 13, 8, 4, 7, 9, 0, 16]
  | 28 => [11, 7, 6, 0, 1, 7, 0, 4, 1, 3, 34, 0, 9, 3, 0, 14, 9, 1, 36, 10, 7, 3, 0, 12, 11, 1, 4, 0, 3, 7]
  | 29 => [20, 0, 7, 15, 10, 6, 9, 15, 16, 0, 7, 33, 2, 6, 3, 15, 18, 0, 5, 13, 40, 8, 1, 1, 2, 4, 3, 9, 6, 22]
  | 30 => [9, 3, 12, 2, 1, 27, 0, 30, 1, 15, 10, 4, 9, 1, 16, 12, 15, 9, 8, 6, 15, 15, 0, 0, 21, 9, 10, 6, 7, 7]
  | 31 => [0, 4, 19, 3, 6, 0, 5, 1, 18, 0, 9, 13, 0, 0, 15, 11, 0, 6, 11, 21, 10, 2, 21, 1, 8, 12, 3, 11, 16, 16]
  | 32 => [21, 3, 4, 2, 25, 1, 0, 12, 3, 5, 0, 4, 5, 13, 6, 6, 13, 7, 38, 16, 1, 5, 6, 0, 3, 9, 10, 0, 1, 3]
  | 33 => [0, 22, 1, 3, 0, 4, 3, 19, 6, 0, 1, 3, 36, 10, 7, 9, 28, 12, 3, 13, 6, 0, 1, 15, 0, 6, 57, 17, 0, 6]
  | 34 => [11, 3, 0, 0, 13, 1, 2, 4, 3, 3, 0, 4, 11, 3, 10, 2, 43, 19, 2, 18, 9, 3, 4, 6, 11, 1, 0, 6, 7, 25]
  | 35 => [6, 18, 19, 21, 0, 12, 3, 1, 6, 2, 9, 3, 0, 36, 3, 11, 18, 4, 17, 7, 4, 0, 1, 3, 2, 0, 9, 15, 16, 12]
  | 36 => [27, 7, 30, 2, 3, 1, 12, 12, 1, 21, 0, 0, 17, 1, 10, 30, 3, 37, 26, 0, 1, 15, 0, 18, 3, 1, 0, 0, 1, 33]
  | 37 => [0, 4, 25, 3, 6, 4, 15, 7, 22, 12, 27, 13, 6, 0, 1, 9, 10, 4, 23, 27, 4, 0, 7, 1, 6, 16, 3, 5, 30, 16]
  | 38 => [5, 3, 0, 2, 27, 1, 0, 4, 7, 23, 22, 4, 11, 1, 40, 0, 9, 1, 2, 0, 9, 9, 16, 6, 11, 15, 10, 0, 7, 3]
  | 39 => [2, 4, 9, 35, 18, 12, 3, 25, 10, 2, 1, 3, 2, 6, 1, 5, 0, 0, 3, 1, 6, 12, 15, 1, 8, 4, 7, 39, 12, 6]
  | 40 => [41, 25, 4, 12, 3, 1, 8, 0, 1, 17, 0, 4, 65, 1, 0, 6, 9, 9, 0, 0, 1, 5, 4, 0, 3, 25, 4, 20, 25, 1]
  | 41 => [2, 18, 7, 5, 6, 4, 3, 1, 10, 0, 1, 13, 0, 36, 3, 5, 24, 0, 5, 7, 4, 0, 9, 1, 12, 10, 39, 15, 10, 18]
  | 42 => [11, 13, 4, 0, 13, 7, 8, 6, 27, 3, 4, 0, 5, 3, 42, 14, 15, 9, 0, 12, 9, 3, 16, 6, 15, 7, 0, 0, 1, 7]
  | 43 => [12, 34, 1, 21, 0, 0, 39, 15, 0, 2, 1, 15, 14, 18, 1, 5, 22, 12, 11, 1, 12, 18, 7, 3, 30, 36, 9, 11, 6, 6]
  | 44 => [27, 33, 10, 18, 13, 15, 12, 4, 21, 11, 6, 40, 11, 13, 16, 0, 49, 7, 2, 6, 19, 15, 4, 0, 3, 7, 12, 12, 1, 21]
  | 45 => [2, 0, 9, 17, 42, 6, 3, 19, 18, 6, 1, 19, 6, 0, 7, 9, 30, 4, 11, 21, 16, 0, 21, 25, 2, 0, 13, 17, 42, 30]
  | 46 => [5, 3, 0, 2, 3, 9, 8, 6, 1, 5, 0, 4, 5, 3, 16, 26, 9, 21, 12, 10, 1, 9, 4, 22, 23, 1, 0, 6, 21, 13]
  | 47 => [0, 4, 15, 3, 0, 4, 3, 15, 6, 0, 21, 9, 20, 16, 1, 21, 0, 22, 11, 1, 12, 0, 9, 7, 18, 42, 19, 9, 12, 16]
  | 48 => [39, 3, 6, 0, 1, 1, 18, 0, 37, 3, 22, 24, 15, 21, 10, 24, 15, 1, 2, 0, 7, 5, 4, 0, 11, 25, 34, 0, 1, 33]
  | 49 => [2, 4, 9, 15, 18, 0, 5, 7, 0, 6, 1, 49, 0, 0, 15, 11, 34, 6, 3, 7, 4, 2, 1, 43, 0, 22, 3, 5, 0, 12]
  | 50 => [11, 7, 0, 2, 21, 9, 8, 16, 13, 41, 4, 0, 17, 1, 6, 0, 9, 15, 8, 0, 7, 3, 16, 10, 5, 1, 10, 12, 1, 15]
  | 51 => [2, 22, 1, 41, 6, 6, 9, 39, 40, 2, 37, 19, 2, 12, 7, 5, 10, 0, 15, 1, 4, 30, 1, 1, 18, 34, 3, 9, 0, 36]
  | 52 => [5, 7, 0, 26, 1, 15, 8, 10, 3, 5, 6, 4, 9, 3, 58, 62, 7, 1, 6, 0, 21, 5, 0, 0, 5, 19, 34, 30, 3, 7]
  | 53 => [14, 10, 19, 11, 0, 4, 3, 19, 10, 2, 15, 3, 0, 6, 1, 5, 0, 10, 17, 21, 0, 18, 1, 1, 2, 4, 3, 21, 12, 30]
  | 54 => [27, 3, 4, 8, 13, 15, 2, 30, 37, 3, 12, 18, 71, 1, 0, 2, 3, 1, 2, 0, 1, 9, 4, 0, 3, 1, 0, 2, 13, 13]
  | 55 => [0, 4, 25, 41, 18, 30, 23, 1, 0, 8, 15, 13, 36, 6, 1, 11, 4, 22, 3, 7, 6, 30, 1, 1, 0, 6, 7, 15, 0, 0]
  | 56 => [27, 7, 6, 0, 27, 21, 14, 4, 15, 3, 0, 18, 17, 3, 18, 14, 9, 1, 30, 12, 7, 17, 6, 48, 5, 15, 4, 30, 13, 21]
  | 57 => [24, 0, 37, 5, 16, 0, 57, 19, 12, 6, 1, 3, 0, 0, 25, 27, 4, 10, 11, 1, 6, 2, 39, 1, 2, 12, 3, 9, 12, 0]
  | 58 => [9, 37, 4, 2, 7, 1, 30, 0, 33, 5, 0, 0, 9, 13, 10, 14, 3, 27, 0, 18, 7, 45, 10, 16, 15, 1, 22, 14, 3, 3]
  | 59 => [14, 0, 25, 5, 28, 10, 15, 1, 0, 2, 9, 7, 0, 22, 21, 9, 18, 6, 5, 3, 0, 0, 1, 7, 6, 0, 7, 9, 12, 16]
  | 60 => [5, 3, 4, 6, 3, 1, 2, 4, 1, 21, 6, 0, 21, 3, 0, 24, 13, 1, 18, 10, 9, 29, 4, 6, 11, 1, 0, 0, 7, 3]
  | 61 => [0, 4, 9, 5, 0, 0, 9, 1, 16, 8, 19, 3, 2, 10, 13, 11, 0, 16, 11, 1, 22, 8, 7, 21, 0, 6, 19, 9, 0, 10]
  | 62 => [5, 9, 30, 2, 1, 1, 14, 0, 3, 3, 16, 10, 21, 1, 10, 14, 7, 9, 18, 0, 7, 33, 4, 0, 53, 1, 12, 2, 3, 1]
  | 63 => [14, 4, 1, 21, 16, 10, 3, 37, 12, 12, 1, 3, 0, 0, 1, 11, 4, 4, 3, 33, 0, 0, 7, 1, 26, 24, 3, 5, 10, 18]
  | 64 => [11, 9, 6, 0, 3, 21, 42, 6, 7, 35, 24, 24, 9, 1, 12, 20, 45, 19, 0, 10, 1, 3, 0, 0, 3, 7, 28, 26, 15, 13]
  | 65 => [2, 4, 1, 11, 0, 10, 5, 9, 18, 0, 7, 7, 2, 6, 27, 9, 4, 16, 15, 25, 4, 2, 7, 1, 2, 0, 25, 11, 16, 22]
  | 66 => [15, 13, 0, 26, 1, 21, 12, 0, 1, 35, 16, 12, 9, 3, 16, 24, 7, 1, 6, 36]
  | _ => []

private def off (n : ℕ) : ℕ := (C ((n - 1) / 30)).getD ((n - 1) % 30) 0

private def pw (n : ℕ) : ℕ := T n + 1 + off n

private def ok (n : ℕ) : Bool :=
  decide (T n < pw n) && decide (pw n ≤ T (n + 1)) && pr (pw n)

set_option maxHeartbeats 4000000 in
private theorem chk0 : (List.range 400).all (fun i => ok (1 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chk1 : (List.range 400).all (fun i => ok (401 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chk2 : (List.range 400).all (fun i => ok (801 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chk3 : (List.range 400).all (fun i => ok (1201 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chk4 : (List.range 400).all (fun i => ok (1601 + i)) = true := by
  decide +kernel


private theorem ok_of_chk {lo len : ℕ}
    (hc : (List.range len).all (fun i => ok (lo + i)) = true)
    {n : ℕ} (h1 : lo ≤ n) (h2 : n < lo + len) : ok n = true := by
  have hmem : n - lo ∈ List.range len := by rw [List.mem_range]; omega
  have h := List.all_eq_true.mp hc (n - lo) hmem
  have hn : lo + (n - lo) = n := by omega
  simpa [hn] using h

private theorem pos_of_witness {n p : ℕ} (hp : p.Prime) (h1 : T n < p) (h2 : p ≤ T (n + 1)) :
    0 < a n := by
  unfold a
  rw [Finset.card_pos]
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hp⟩⟩

private theorem ok_sound {n : ℕ} (h : ok n = true) : 0 < a n := by
  unfold ok at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hlt, hle⟩, hpr⟩ := h
  exact pos_of_witness (pr_sound hpr) (of_decide_eq_true hlt) (of_decide_eq_true hle)


private theorem finite {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2000) : 0 < a n := by

  rcases Nat.lt_or_ge n 401 with h | h
  · exact ok_sound (ok_of_chk chk0 (by omega) (by omega))
  rcases Nat.lt_or_ge n 801 with h | h
  · exact ok_sound (ok_of_chk chk1 (by omega) (by omega))
  rcases Nat.lt_or_ge n 1201 with h | h
  · exact ok_sound (ok_of_chk chk2 (by omega) (by omega))
  rcases Nat.lt_or_ge n 1601 with h | h
  · exact ok_sound (ok_of_chk chk3 (by omega) (by omega))
  · exact ok_sound (ok_of_chk chk4 (by omega) (by omega))


/-- The open tail `2000 < n` for even `n`. -/
def H1 : Prop := ∀ n : ℕ, 2000 < n → Even n → 0 < a n

/-- The open tail `2000 < n` for odd `n`. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066888.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 2000 n with hN | hN
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n hN he
    · exact h2 n hN ho
  · exact finite (by omega) hN

end OMA.R_oeis_a066888_R2
