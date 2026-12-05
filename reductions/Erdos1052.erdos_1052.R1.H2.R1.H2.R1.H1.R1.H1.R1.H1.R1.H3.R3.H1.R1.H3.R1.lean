import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Elimination of Fermat strata F_15..F_19 and pinning of F_21 in the deep dyadic two-prime kernel

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1.R1.H3`.
Credit: @Carson1903

Unconditionally in `main`, we eliminate five Fermat strata using Lucas-verified Fermat prime factors:
- `F_15` (`a % 65536 = 32768`): `1214251009` (`1 mod 3`, `> 40421`, so simple) forces `17 ∣ n`.
- `F_16` (`a % 131072 = 65536`): `825753601` (`1 mod 3`, `> 40421`, so simple) forces `113 ∣ n`.
- `F_17` (`a % 262144 = 131072`): `31065037602817` (`1 mod 3`, `> 40421`, so simple) forces `67 ∣ n`.
- `F_18` (`a % 524288 = 262144`): dual `2 mod 3` factors `13631489` and `81274690703860512587777`
  both must lie in `S = {z, w}` (otherwise colliding with `5` at prime `3`), contradicting `w ≤ 40421`.
- `F_19` (`a % 1048576 = 524288`): simple chain `646730219521 -> 323365109761 -> 161682554881`
  forces forbidden prime `149 ∣ n`.

The surviving cases split into four disjoint strata:
- `H1`: `F_14` (`a % 32768 = 16384`),
- `H2`: `F_20` (`a % 2097152 = 1048576`),
- `H3`: `F_21` (`a % 4194304 = 2097152`), pinning `z = 4485296422913`, `4485296422913 ^ 64 ∣ n`,
  and `2626 ≤ w ≤ 25000`,
- `H4`: deep dyadic stratum `4194304 ∣ a` (`2 ^ 22 ∣ a`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1_H3_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1
  (odd_multiple_factor component_divisor lift_power_of_two power_divides)

private lemma foldl_sq_mod (p : ℕ) (m : ℕ) (a : ℕ) :
    (List.replicate m ()).foldl (fun x _ => (x * x) % p) (a % p) = a ^ (2 ^ m) % p := by
  induction m generalizing a with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    have hstep : (a % p * (a % p)) % p = (a * a) % p := by
      rw [← Nat.mul_mod]
    rw [hstep, ih (a * a), ← sq, ← pow_mul, ← pow_succ']

private lemma dvd_pow_two_pow_add_one {p a m : ℕ} (hp : 1 < p)
    (hsq : (List.replicate m ()).foldl (fun x _ => (x * x) % p) (a % p) = p - 1) :
    p ∣ a ^ (2 ^ m) + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← foldl_sq_mod p m a, hsq,
    Nat.mod_eq_of_lt hp, show p - 1 + 1 = p by omega, Nat.mod_self]

private lemma foldl_pow_mod (p b : ℕ) (digs : List ℕ) (acc e : ℕ)
    (hacc : acc = b ^ e % p) :
    digs.foldl (fun x v => (x ^ 16 * b ^ v) % p) acc =
      b ^ (digs.foldl (fun n v => 16 * n + v) e) % p := by
  induction digs generalizing acc e with
  | nil => exact hacc
  | cons v vs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [hacc]
    calc ((b ^ e % p) ^ 16 * b ^ v) % p
        = (((b ^ e % p) ^ 16) % p * (b ^ v % p)) % p := Nat.mul_mod _ _ _
      _ = ((b ^ e) ^ 16 % p * (b ^ v % p)) % p := by rw [← Nat.pow_mod]
      _ = ((b ^ e) ^ 16 * b ^ v) % p := (Nat.mul_mod _ _ _).symm
      _ = b ^ (16 * e + v) % p := by rw [← pow_mul, mul_comm e 16, ← pow_add]

private lemma pow_mod_of_digs {p b e r : ℕ} (digs : List ℕ)
    (he : digs.foldl (fun n v => 16 * n + v) 0 = e)
    (hr : digs.foldl (fun x v => (x ^ 16 * b ^ v) % p) (1 % p) = r) :
    b ^ e % p = r := by
  have h := foldl_pow_mod p b digs (1 % p) 0 (by simp)
  rw [he, hr] at h
  exact h.symm

private lemma zmod_pow_eq_of_digs {p a e r : ℕ} (digs : List ℕ)
    (he : digs.foldl (fun n v => 16 * n + v) 0 = e)
    (hr : digs.foldl (fun x v => (x ^ 16 * a ^ v) % p) (1 % p) = r) :
    ((a : ZMod p) ^ e) = (r : ZMod p) := by
  have h := pow_mod_of_digs (p := p) (b := a) (e := e) digs he hr
  have h1 : ((a ^ e % p : ℕ) : ZMod p) = (r : ZMod p) := congrArg (Nat.cast : ℕ → ZMod p) h
  rw [ZMod.natCast_mod] at h1
  simpa using h1

private lemma dvd_mem_of_list_prod_pow {hs : List (ℕ × ℕ)} (hpr : ∀ x ∈ hs, x.1.Prime)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ (hs.map (fun x => x.1 ^ x.2)).prod) :
    ∃ x ∈ hs, q = x.1 := by
  induction hs with
  | nil =>
    simp at hd
    exact absurd hd hq.ne_one
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqx | hqxs
    · have hqd : q ∣ x.1 := hq.dvd_of_dvd_pow hqx
      have hx : x.1.Prime := hpr x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqd⟩
    · obtain ⟨y, hy, rfl⟩ := ih (fun r hr => hpr r (List.mem_cons_of_mem x hr)) hqxs
      exact ⟨y, List.mem_cons_of_mem x hy, rfl⟩

private lemma prime_of_lucas {p g : ℕ} (hp2 : 2 ≤ p) (hs : List (ℕ × ℕ))
    (hprod : p - 1 = (hs.map (fun x => x.1 ^ x.2)).prod)
    (hpr : ∀ x ∈ hs, x.1.Prime)
    (b1 : List ℕ)
    (hb1e : b1.foldl (fun n v => 16 * n + v) 0 = p - 1)
    (hb1r : b1.foldl (fun x v => (x ^ 16 * g ^ v) % p) (1 % p) = 1)
    (hsub : ∀ x ∈ hs, ∃ bs : List ℕ,
      bs.foldl (fun n v => 16 * n + v) 0 = (p - 1) / x.1 ∧
      bs.foldl (fun x v => (x ^ 16 * g ^ v) % p) (1 % p) ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · simpa using zmod_pow_eq_of_digs b1 hb1e hb1r
  · intro q hq hqd
    rw [hprod] at hqd
    obtain ⟨x, hxmem, rfl⟩ := dvd_mem_of_list_prod_pow hpr hq hqd
    obtain ⟨bs, hbse, hbsr⟩ := hsub x hxmem
    intro heq
    apply hbsr
    have hpow := zmod_pow_eq_of_digs (p := p) (a := g) (e := (p - 1) / x.1) bs hbse rfl
    rw [heq] at hpow
    have hcast : ((bs.foldl (fun x v => (x ^ 16 * g ^ v) % p) (1 % p) : ℕ) : ZMod p) =
        ((1 : ℕ) : ZMod p) := by simpa using hpow.symm
    have hlt : bs.foldl (fun x v => (x ^ 16 * g ^ v) % p) (1 % p) < p := by
      rw [← pow_mod_of_digs bs hbse rfl]
      exact Nat.mod_lt _ (by omega)
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rw [Nat.mod_eq_of_lt hlt] at hmod
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod ⊢
    exact hmod

private lemma prime_2821517 : Nat.Prime 2821517 := by
  refine prime_of_lucas (g := 2) (by decide) [(2, 2), (449, 1), (1571, 1)] (by decide) ?_ [2, 11, 0, 13, 8, 12] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨[1, 5, 8, 6, 12, 6], by decide, by decide⟩
    · exact ⟨[1, 8, 8, 12], by decide, by decide⟩
    · exact ⟨[7, 0, 4], by decide, by decide⟩

private lemma prime_13631489 : Nat.Prime 13631489 := by
  refine prime_of_lucas (g := 15) (by decide) [(2, 20), (13, 1)] (by decide) ?_ [13, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨[6, 8, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_150946423 : Nat.Prime 150946423 := by
  refine prime_of_lucas (g := 6) (by decide) [(2, 1), (3, 1), (11, 1), (47, 1), (48661, 1)] (by decide) ?_ [8, 15, 15, 4, 2, 7, 6] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[4, 7, 15, 10, 1, 3, 11], by decide, by decide⟩
    · exact ⟨[2, 15, 15, 12, 0, 13, 2], by decide, by decide⟩
    · exact ⟨[13, 1, 6, 3, 2, 2], by decide, by decide⟩
    · exact ⟨[3, 1, 0, 1, 6, 10], by decide, by decide⟩
    · exact ⟨[12, 1, 14], by decide, by decide⟩

private lemma prime_825753601 : Nat.Prime 825753601 := by
  refine prime_of_lucas (g := 23) (by decide) [(2, 19), (3, 2), (5, 2), (7, 1)] (by decide) ?_ [3, 1, 3, 8, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨[1, 8, 9, 12, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 0, 6, 8, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[9, 13, 8, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[7, 0, 8, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_905678539 : Nat.Prime 905678539 := by
  refine prime_of_lucas (g := 2) (by decide) [(2, 1), (3, 1), (150946423, 1)] (by decide) ?_ [3, 5, 15, 11, 8, 14, 12, 10] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_150946423
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨[1, 10, 15, 13, 12, 7, 6, 5], by decide, by decide⟩
    · exact ⟨[1, 1, 15, 14, 8, 4, 14, 14], by decide, by decide⟩
    · exact ⟨[6], by decide, by decide⟩

private lemma prime_1214251009 : Nat.Prime 1214251009 := by
  refine prime_of_lucas (g := 7) (by decide) [(2, 21), (3, 1), (193, 1)] (by decide) ?_ [4, 8, 6, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨[2, 4, 3, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 8, 2, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[6, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_161682554881 : Nat.Prime 161682554881 := by
  refine prime_of_lucas (g := 31) (by decide) [(2, 19), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1)] (by decide) ?_ [2, 5, 10, 5, 0, 8, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[1, 2, 13, 2, 8, 4, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[12, 8, 12, 5, 8, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[7, 8, 7, 6, 8, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[5, 6, 0, 11, 8, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[3, 6, 12, 1, 8, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[6, 12, 4, 8, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_323365109761 : Nat.Prime 323365109761 := by
  refine prime_of_lucas (g := 23) (by decide) [(2, 20), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1)] (by decide) ?_ [4, 11, 4, 10, 1, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[2, 5, 10, 5, 0, 8, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 9, 1, 8, 11, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[15, 0, 14, 13, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[10, 12, 1, 7, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[6, 13, 8, 3, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[13, 8, 9, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_646730219521 : Nat.Prime 646730219521 := by
  refine prime_of_lucas (g := 93) (by decide) [(2, 21), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1)] (by decide) ?_ [9, 6, 9, 4, 2, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[4, 11, 4, 10, 1, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[3, 2, 3, 1, 6, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 14, 1, 13, 10, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 5, 8, 2, 14, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[13, 11, 0, 6, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[1, 11, 1, 2, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_4485296422913 : Nat.Prime 4485296422913 := by
  refine prime_of_lucas (g := 3) (by decide) [(2, 23), (503, 1), (1063, 1)] (by decide) ?_ [4, 1, 4, 5, 0, 8, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨[2, 0, 10, 2, 8, 4, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[2, 1, 3, 8, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[15, 11, 8, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_31065037602817 : Nat.Prime 31065037602817 := by
  refine prime_of_lucas (g := 5) (by decide) [(2, 19), (3, 1), (7, 1), (2821517, 1)] (by decide) ?_ [1, 12, 4, 0, 14, 4, 8, 8, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2821517
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨[14, 2, 0, 7, 2, 4, 4, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[9, 6, 10, 15, 6, 13, 8, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[4, 0, 9, 4, 5, 3, 8, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[10, 8, 0, 0, 0, 0], by decide, by decide⟩

private lemma prime_81274690703860512587777 : Nat.Prime 81274690703860512587777 := by
  refine prime_of_lucas (g := 3) (by decide) [(2, 23), (29, 1), (293, 1), (1259, 1), (905678539, 1)] (by decide) ?_ [1, 1, 3, 5, 14, 8, 14, 9, 6, 7, 6, 5, 0, 4, 8, 0, 0, 0, 0, 0] (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_905678539
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[8, 9, 10, 15, 4, 7, 4, 11, 3, 11, 2, 8, 2, 4, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[9, 7, 14, 13, 8, 12, 7, 6, 5, 2, 14, 14, 8, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[15, 0, 9, 8, 8, 3, 9, 2, 5, 0, 10, 8, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[3, 7, 15, 14, 1, 4, 7, 3, 15, 14, 13, 8, 0, 0, 0, 0, 0], by decide, by decide⟩
    · exact ⟨[5, 1, 9, 13, 15, 13, 8, 0, 0, 0, 0, 0], by decide, by decide⟩

private lemma simple_of_not_mem_S {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hpnotS : p ∉ S) :
    n.factorization p = 1 := by
  have hpos := (sum_udiv_of_isUnitaryPerfect hn).1
  have h1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hpos.ne' hpn
  have hlt2 : n.factorization p < 2 := by
    by_contra hge2
    have hsq : p ^ 2 ∣ n := (Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd n p)
    exact hpnotS ((hS p).mpr ⟨hp, hp2, hsq⟩)
  omega

private lemma mem_S_of_mod3_eq_two {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hp3 : p % 3 = 2) (hp5 : p ≠ 5) :
    p ∈ S := by
  by_contra hpnotS
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have hpfac := simple_of_not_mem_S hn hS hp hp2 hpn hpnotS
  have h5prime : Nat.Prime 5 := by decide
  have h5notS : 5 ∉ S := fun h5S => by have := (hmin 5 h5S).1; omega
  have h5fac := simple_of_not_mem_S hn hS h5prime (by decide) h5 h5notS
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨h5prime, h5, hpos.ne'⟩
  have hprod_dvd : (1 + p ^ n.factorization p) * (1 + 5 ^ n.factorization 5) ∣ 2 * n := by
    have h1 := Finset.prod_dvd_prod_of_subset ({p, 5} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hp5, hs] at h1
    exact h1
  have h3p : 3 ∣ 1 + p ^ n.factorization p := by
    rw [hpfac, pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h35 : 3 ∣ 1 + 5 ^ n.factorization 5 := by
    rw [h5fac, pow_one]
    decide
  have h9_2n : 3 ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul h3p h35).trans hprod_dvd
  have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h9_2n
  have h3S : 3 ∈ S := (hS 3).mpr ⟨by decide, by decide, h9n⟩
  have := (hmin 3 h3S).1
  omega

private lemma not_mem_S_of_mod3_eq_one {z w p : ℕ} {S : Finset ℕ}
    (hSw : S = {z, w}) (hzmod : z % 98304 = 65537) (hwhi : w ≤ 40421)
    (hp1 : p % 3 = 1) (hpbig : 40421 < p) : p ∉ S := by
  intro hpS
  rw [hSw] at hpS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
  rcases hpS with rfl | rfl <;> omega

private lemma fermat_prime_dvd_n {n p m : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h48 : 48 ≤ padicValNat 2 n)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hsq : (List.replicate m ()).foldl (fun x _ => (x * x) % p) (2 % p) = p - 1)
    (ha : padicValNat 2 n % (2 * 2 ^ m) = 2 ^ m) : p ∣ n := by
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos
    (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 48) (h2fac ▸ h48)))
  have hp1 : 1 < p := hp.one_lt
  have hpf : p ∣ 2 ^ (2 ^ m) + 1 := dvd_pow_two_pow_add_one hp1 hsq
  have hpa : p ∣ 2 ^ padicValNat 2 n + 1 :=
    hpf.trans (odd_multiple_factor (b := 2) (d := 2 ^ m) (m := padicValNat 2 n) ha)
  have hpcop : p.Coprime 2 :=
    hp.coprime_iff_not_dvd.mpr fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  exact component_divisor hn Nat.prime_two h2n hpcop (by rwa [h2fac])

private lemma simple_step_dvd {n p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hpnotS : p ∉ S)
    (hqcop : q.Coprime 2) (hqd : q ∣ p + 1) : q ∣ n := by
  have hpfac := simple_of_not_mem_S hn hS hp hp2 hpn hpnotS
  exact component_divisor hn hp hpn hqcop (by rwa [hpfac, pow_one])

private lemma kill_f15 {n z w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h48 : 48 ≤ padicValNat 2 n)
    (hSw : S = {z, w}) (hzmod : z % 98304 = 65537) (hwhi : w ≤ 40421)
    (ha : padicValNat 2 n % 65536 = 32768) : False := by
  have hpn : 1214251009 ∣ n :=
    fermat_prime_dvd_n (m := 15) hn h48 prime_1214251009 (by decide) (by decide) ha
  have hnotS := not_mem_S_of_mod3_eq_one hSw hzmod hwhi (by decide : 1214251009 % 3 = 1) (by decide)
  have h17 : 17 ∣ n := simple_step_dvd hn hS prime_1214251009 (by decide) hpn hnotS (by decide) (by decide)
  exact (by decide : ¬ (17 = 2 ∨ 17 = 3 ∨ 17 = 5 ∨ 17 = 7 ∨ 17 = 19 ∨ 17 = 31 ∨ 17 = 223 ∨ 17 = 607)) (hsmall 17 (by norm_num) h17 (by decide))

private lemma kill_f16 {n z w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h48 : 48 ≤ padicValNat 2 n)
    (hSw : S = {z, w}) (hzmod : z % 98304 = 65537) (hwhi : w ≤ 40421)
    (ha : padicValNat 2 n % 131072 = 65536) : False := by
  have hpn : 825753601 ∣ n :=
    fermat_prime_dvd_n (m := 16) hn h48 prime_825753601 (by decide) (by decide) ha
  have hnotS := not_mem_S_of_mod3_eq_one hSw hzmod hwhi (by decide : 825753601 % 3 = 1) (by decide)
  have h113 : 113 ∣ n := simple_step_dvd hn hS prime_825753601 (by decide) hpn hnotS (by decide) (by decide)
  exact (by decide : ¬ (113 = 2 ∨ 113 = 3 ∨ 113 = 5 ∨ 113 = 7 ∨ 113 = 19 ∨ 113 = 31 ∨ 113 = 223 ∨ 113 = 607)) (hsmall 113 (by norm_num) h113 (by decide))

private lemma kill_f17 {n z w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h48 : 48 ≤ padicValNat 2 n)
    (hSw : S = {z, w}) (hzmod : z % 98304 = 65537) (hwhi : w ≤ 40421)
    (ha : padicValNat 2 n % 262144 = 131072) : False := by
  have hpn : 31065037602817 ∣ n :=
    fermat_prime_dvd_n (m := 17) hn h48 prime_31065037602817 (by decide) (by decide) ha
  have hnotS := not_mem_S_of_mod3_eq_one hSw hzmod hwhi (by decide : 31065037602817 % 3 = 1) (by decide)
  have h67 : 67 ∣ n := simple_step_dvd hn hS prime_31065037602817 (by decide) hpn hnotS (by decide) (by decide)
  exact (by decide : ¬ (67 = 2 ∨ 67 = 3 ∨ 67 = 5 ∨ 67 = 7 ∨ 67 = 19 ∨ 67 = 31 ∨ 67 = 223 ∨ 67 = 607)) (hsmall 67 (by norm_num) h67 (by decide))

private lemma kill_f18 {n z w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hSw : S = {z, w}) (hwhi : w ≤ 40421)
    (ha : padicValNat 2 n % 524288 = 262144) : False := by
  have hp1 : 13631489 ∣ n :=
    fermat_prime_dvd_n (m := 18) hn h48 prime_13631489 (by decide) (by decide) ha
  have hp2 : 81274690703860512587777 ∣ n :=
    fermat_prime_dvd_n (m := 18) hn h48 prime_81274690703860512587777 (by decide) (by decide) ha
  have hm1 : 13631489 ∈ S :=
    mem_S_of_mod3_eq_two hn hS hmin h5 prime_13631489 (by decide) hp1 (by decide) (by decide)
  have hm2 : 81274690703860512587777 ∈ S :=
    mem_S_of_mod3_eq_two hn hS hmin h5 prime_81274690703860512587777 (by decide) hp2 (by decide) (by decide)
  rw [hSw] at hm1 hm2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h1a | h1b
  · rcases hm2 with h2a | h2b
    · exact (by decide : (13631489 : ℕ) ≠ 81274690703860512587777) (h1a.trans h2a.symm)
    · exact absurd (h2b ▸ hwhi) (by decide)
  · exact absurd (h1b ▸ hwhi) (by decide)

private lemma kill_f19 {n z w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h48 : 48 ≤ padicValNat 2 n)
    (hSw : S = {z, w}) (hzmod : z % 98304 = 65537) (hwhi : w ≤ 40421)
    (ha : padicValNat 2 n % 1048576 = 524288) : False := by
  have hp1 : 646730219521 ∣ n :=
    fermat_prime_dvd_n (m := 19) hn h48 prime_646730219521 (by decide) (by decide) ha
  have hn1 := not_mem_S_of_mod3_eq_one hSw hzmod hwhi (by decide : 646730219521 % 3 = 1) (by decide)
  have hp2 : 323365109761 ∣ n :=
    simple_step_dvd hn hS prime_646730219521 (by decide) hp1 hn1 (by decide) (by decide)
  have hn2 := not_mem_S_of_mod3_eq_one hSw hzmod hwhi (by decide : 323365109761 % 3 = 1) (by decide)
  have hp3 : 161682554881 ∣ n :=
    simple_step_dvd hn hS prime_323365109761 (by decide) hp2 hn2 (by decide) (by decide)
  have hn3 := not_mem_S_of_mod3_eq_one hSw hzmod hwhi (by decide : 161682554881 % 3 = 1) (by decide)
  have h149 : 149 ∣ n :=
    simple_step_dvd hn hS prime_161682554881 (by decide) hp3 hn3 (by decide) (by decide)
  exact (by decide : ¬ (149 = 2 ∨ 149 = 3 ∨ 149 = 5 ∨ 149 = 7 ∨ 149 = 19 ∨ 149 = 31 ∨ 149 = 223 ∨ 149 = 607)) (hsmall 149 (by norm_num) h149 (by decide))

private lemma z21_pow_excl {n r k : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hz : 4485296422913 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrlt : r < 2100)
    (hrforb : ¬ (r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607))
    (hsq : (List.replicate k ()).foldl (fun x _ => (x * x) % r) (4485296422913 % r) = r - 1) :
    n.factorization 4485296422913 % (2 * 2 ^ k) ≠ 2 ^ k := by
  intro he
  have hrdvd : r ∣ 4485296422913 ^ (2 ^ k) + 1 := dvd_pow_two_pow_add_one hr.one_lt hsq
  have hrcop : r.Coprime 2 :=
    hr.coprime_iff_not_dvd.mpr fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  have hrn : r ∣ n :=
    component_divisor hn prime_4485296422913 hz hrcop (hrdvd.trans (odd_multiple_factor he))
  exact hrforb (hsmall r hr hrn hrlt)

private lemma pin_f21 {n z w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h48 : 48 ≤ padicValNat 2 n)
    (hthick : 5001 / 5000 < ∏ x ∈ S, (1 + 5 / (x : ℚ)))
    (hSw : S = {z, w}) (hne : z ≠ w) (heven : Even (n.factorization z))
    (hwlo : 2626 ≤ w) (hwhi : w ≤ 40421)
    (ha : padicValNat 2 n % 4194304 = 2097152) :
    z = 4485296422913 ∧ w ≤ 25000 ∧ 4485296422913 ^ 64 ∣ n := by
  have hzn : 4485296422913 ∣ n :=
    fermat_prime_dvd_n (m := 21) hn h48 prime_4485296422913 (by decide) (by decide) ha
  have hzS : 4485296422913 ∈ S :=
    mem_S_of_mod3_eq_two hn hS hmin h5 prime_4485296422913 (by decide) hzn (by decide) (by decide)
  have hz_eq : z = 4485296422913 := by
    rw [hSw] at hzS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with h1 | h2
    · exact h1.symm
    · exact absurd (h2 ▸ hwhi) (by decide)
  subst hz_eq
  have hw25 : w ≤ 25000 := by
    rw [hSw, Finset.prod_pair hne] at hthick
    by_contra hgt
    have hw_ge : (25001 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (Nat.lt_of_not_ge hgt : 25000 < w)
    have hdiv : (5 : ℚ) / (w : ℚ) ≤ 5 / 25001 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hmul : (1 + (5 : ℚ) / (4485296422913 : ℚ)) * (1 + (5 : ℚ) / (w : ℚ)) ≤ 5001 / 5000 := by
      have h1 : (1 + (5 : ℚ) / (w : ℚ)) ≤ 1 + 5 / 25001 := by linarith
      have hpos1 : (0 : ℚ) ≤ 1 + 5 / (4485296422913 : ℚ) := by positivity
      calc (1 + (5 : ℚ) / (4485296422913 : ℚ)) * (1 + (5 : ℚ) / (w : ℚ))
          ≤ (1 + (5 : ℚ) / (4485296422913 : ℚ)) * (1 + 5 / 25001) :=
            mul_le_mul_of_nonneg_left h1 hpos1
        _ ≤ 5001 / 5000 := by norm_num
    linarith
  have hd2 : 2 ∣ n.factorization 4485296422913 := even_iff_two_dvd.mp heven
  have hd4 : 4 ∣ n.factorization 4485296422913 :=
    lift_power_of_two (by decide) hd2
      (z21_pow_excl (k := 1) (r := 137) hn hsmall hzn (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have hd8 : 8 ∣ n.factorization 4485296422913 :=
    lift_power_of_two (by decide) hd4
      (z21_pow_excl (k := 2) (r := 977) hn hsmall hzn (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have hd16 : 16 ∣ n.factorization 4485296422913 :=
    lift_power_of_two (by decide) hd8
      (z21_pow_excl (k := 3) (r := 17) hn hsmall hzn (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have hd32 : 32 ∣ n.factorization 4485296422913 :=
    lift_power_of_two (by decide) hd16
      (z21_pow_excl (k := 4) (r := 193) hn hsmall hzn (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have hd64 : 64 ∣ n.factorization 4485296422913 :=
    lift_power_of_two (by decide) hd32
      (z21_pow_excl (k := 5) (r := 769) hn hsmall hzn (by norm_num) (by decide) (by decide) (by decide) (by decide))
  exact ⟨rfl, hw25, power_divides hn prime_4485296422913 hzn hd64⟩

private lemma dvd_step {a d : ℕ} (hd : 0 < d) (h : d ∣ a) :
    a % (2 * d) = d ∨ (2 * d) ∣ a := by
  obtain ⟨u, rfl⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · right
    exact ⟨v, by rw [hv]; ring⟩
  · left
    have h1 : d * u = d + 2 * d * v := by rw [hv]; ring
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma dyadic_split_14_to_22 {a : ℕ} (h14 : 16384 ∣ a) :
    a % 32768 = 16384 ∨ a % 65536 = 32768 ∨ a % 131072 = 65536 ∨
    a % 262144 = 131072 ∨ a % 524288 = 262144 ∨ a % 1048576 = 524288 ∨
    a % 2097152 = 1048576 ∨ a % 4194304 = 2097152 ∨ 4194304 ∣ a := by
  rcases dvd_step (by decide : 0 < 16384) h14 with h | h
  · exact Or.inl h
  rcases dvd_step (by decide : 0 < 32768) h with h | h
  · exact Or.inr (Or.inl h)
  rcases dvd_step (by decide : 0 < 65536) h with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  rcases dvd_step (by decide : 0 < 131072) h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  rcases dvd_step (by decide : 0 < 262144) h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  rcases dvd_step (by decide : 0 < 524288) h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  rcases dvd_step (by decide : 0 < 1048576) h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  rcases dvd_step (by decide : 0 < 2097152) h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- Pinned `F_14` stratum (`padicValNat 2 n % 32768 = 16384`). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 32768 = 16384 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∀ z w : ℕ, S = {z, w} → z ≠ w →
    z ∣ 2 ^ padicValNat 2 n + 1 → z % 98304 = 65537 → Even (n.factorization z) →
    65537 ≤ z → 2626 ≤ w → w ≤ 40421 →
    padicValNat 2 n ≤ A

/-- Pinned `F_20` stratum (`padicValNat 2 n % 2097152 = 1048576`). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 2097152 = 1048576 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∀ z w : ℕ, S = {z, w} → z ≠ w →
    z ∣ 2 ^ padicValNat 2 n + 1 → z % 98304 = 65537 → Even (n.factorization z) →
    65537 ≤ z → 2626 ≤ w → w ≤ 40421 →
    padicValNat 2 n ≤ A

/-- Pinned `F_21` stratum (`padicValNat 2 n % 4194304 = 2097152`): pins `z = 4485296422913`,
`4485296422913 ^ 64 ∣ n`, and `2626 ≤ w ≤ 25000`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 4194304 = 2097152 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∀ w : ℕ, S = {4485296422913, w} → 2626 ≤ w → w ≤ 25000 →
    4485296422913 ^ 64 ∣ n →
    padicValNat 2 n ≤ A

/-- Deep dyadic stratum (`4194304 ∣ padicValNat 2 n`, i.e. `2 ^ 22 ∣ padicValNat 2 n`). -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 4194304 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∀ z w : ℕ, S = {z, w} → z ≠ w →
    z ∣ 2 ^ padicValNat 2 n + 1 → z % 98304 = 65537 → Even (n.factorization z) →
    65537 ≤ z → 2626 ≤ w → w ≤ 40421 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h14 hthick
    z w hSw hne hzdvd hzmod heven hzlo hwlo hwhi
  rcases dyadic_split_14_to_22 h14 with h14' | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22
  · exact (h1 n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h14' hthick
      z w hSw hne hzdvd hzmod heven hzlo hwlo hwhi).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact False.elim (kill_f15 hn hS hsmall h48 hSw hzmod hwhi h15)
  · exact False.elim (kill_f16 hn hS hsmall h48 hSw hzmod hwhi h16)
  · exact False.elim (kill_f17 hn hS hsmall h48 hSw hzmod hwhi h17)
  · exact False.elim (kill_f18 hn hS hmin h5 h48 hSw hwhi h18)
  · exact False.elim (kill_f19 hn hS hsmall h48 hSw hzmod hwhi h19)
  · exact (h2 n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h20 hthick
      z w hSw hne hzdvd hzmod heven hzlo hwlo hwhi).trans ((le_max_right _ _).trans (le_max_left _ _))
  · obtain ⟨rfl, hw25, h64⟩ := pin_f21 hn hS hmin h5 hsmall h48 hthick hSw hne heven hwlo hwhi h21
    exact (h3 n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h21 hthick
      w hSw hwlo hw25 h64).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h4 n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h22 hthick
      z w hSw hne hzdvd hzmod heven hzlo hwlo hwhi).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1_H3_R1
