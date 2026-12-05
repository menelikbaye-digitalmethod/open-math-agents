import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H3.R2.H1`:
For a unitary perfect number `n` with repeated odd prime set `{5, r}` (`r ≠ 5`), `n.factorization 3 = 1`,
`padicValNat 2 n % 6 = 5`, and all simple odd primes `≢ 2 (mod 3)`:
1. Using `primitiveWitness` and `five_not_seed`, `padicValNat 2 n = p * u` with a unique prime `p ≡ 2 (mod 3)`,
   `r ≡ 2 (mod 3)`, `orderOf (-2 : ZMod r) = p`, all prime factors of `u` congruent to `1 (mod 3)`,
   and for every `d ∣ padicValNat 2 n` with `7 ≤ d`, `d % 6 = 1`, `2^d + 1 = 3 * q` (`q` prime),
   `q + 1 = 4 * ((2^(d - 2) + 1) / 3)` forces `r ∣ 2^(d - 2) + 1` and hence `p ∣ d - 2`.
2. Assuming all prime factors of `a = padicValNat 2 n` are `< 101`, prime chasing with Pratt-certified
   factors eliminates every `p ∈ {29, 41, 47, 53, 59, 71, 83, 89}` and every `d ∈ {7, 13, 19, 31, 37,
   43, 61, 67, 73, 79, 97}`, reducing to `(a, r) ∈ {(5, 11), (11, 683), (17, 43691), (23, 2796203)}`.
3. A finite 2-adic budget and 4-family abundancy bound (splitting `e_5 ≥ 4` and `e_5 = 2`, where only
   `{7, 13, 19, 37, 73, 31, 61, 79, 157}` survives at `a = 23` and leaves an empty integer band
   between `9950` and `9951`) rules out all four pairs, proving `∃ q, q.Prime ∧ q ∣ a ∧ 101 ≤ q`.
-/

namespace ProofR1H2R3H3R2H1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux fuel b (e / 2) m
      let s := h * h % m
      if e % 2 = 0 then s else s * b % m

private def powMod (b e m : ℕ) : ℕ := powModAux 84 b e m

private lemma powModAux_lt (fuel b e m : ℕ) (hm : 0 < m) : powModAux fuel b e m < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ f => dsimp [powModAux]; split_ifs <;> exact Nat.mod_lt _ hm

private lemma powMod_lt (b e m : ℕ) (hm : 0 < m) : powMod b e m < m :=
  powModAux_lt 84 b e m hm

private lemma powModAux_eq_zmod (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    ((powModAux fuel b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by simp at he; omega
    subst h0; simp [powModAux]
  | succ f ih =>
    dsimp [powModAux]
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      have hrec := ih (e / 2) hlt
      rw [ZMod.natCast_mod, Nat.cast_mul, hrec, ← pow_add]; congr 1; omega
    · have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      have hrec := ih (e / 2) hlt
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hrec, ← pow_add, ← pow_succ]
      congr 1; omega

private lemma powMod_eq_zmod (b e m : ℕ) (he : e < 2 ^ 84) :
    ((powMod b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e :=
  powModAux_eq_zmod 84 b e m he

private lemma dvd_two_pow_add_one_of_powMod {m e : ℕ} (hm : 0 < m) (he : e < 2 ^ 84)
    (h : powMod 2 e m = m - 1) : m ∣ 2 ^ e + 1 := by
  apply (ZMod.natCast_eq_zero_iff (2 ^ e + 1) m).mp
  push_cast
  have hcast : ((2 : ℕ) : ZMod m) ^ e = (2 : ZMod m) ^ e := by norm_cast
  rw [← hcast, ← powMod_eq_zmod 2 e m he, h]
  have h1 : ((m - 1 : ℕ) : ZMod m) + (1 : ZMod m) = (m : ZMod m) := by
    have hadd : (((m - 1 + 1 : ℕ) : ZMod m)) = ((m - 1 : ℕ) : ZMod m) + (1 : ZMod m) := by
      push_cast; rfl
    rw [← hadd, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [h1, ZMod.natCast_self]

private lemma dvd_list_prod_mem {q : ℕ} (hq : q.Prime) :
    ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, x.1.Prime) →
      q ∣ (L.map fun x => x.1 ^ x.2).prod → q ∈ L.map Prod.fst
  | [], _, hd => absurd hd hq.not_dvd_one
  | (p, k) :: xs, hpr, hd => by
    simp only [List.map_cons, List.prod_cons, List.mem_cons] at hd ⊢
    rcases hq.dvd_mul.mp hd with h1 | h2
    · left
      exact (Nat.prime_dvd_prime_iff_eq hq (hpr (p, k) (by simp))).mp (hq.dvd_of_dvd_pow h1)
    · right
      exact dvd_list_prod_mem hq xs (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) h2

private lemma prime_by_lucas (p g : ℕ) (L : List (ℕ × ℕ)) (h1 : 1 < p) (hbound : p < 2 ^ 84)
    (hLpr : ∀ x ∈ L, x.1.Prime)
    (hprod_eq : p - 1 = (L.map fun x => x.1 ^ x.2).prod)
    (hp1 : powMod g (p - 1) p = 1)
    (hcheck : (L.map Prod.fst).all (fun q => powMod g ((p - 1) / q) p != 1) = true) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · rw [← powMod_eq_zmod g (p - 1) p (by omega), hp1]; simp
  · intro q hq hqd hpow
    have hqmem : q ∈ L.map Prod.fst := dvd_list_prod_mem hq L hLpr (hprod_eq ▸ hqd)
    have hne := (List.all_eq_true.mp hcheck) q hqmem
    rw [bne_iff_ne] at hne
    have hdiv_lt : (p - 1) / q < 2 ^ 84 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [← powMod_eq_zmod g ((p - 1) / q) p hdiv_lt] at hpow
    have hlt : powMod g ((p - 1) / q) p < p := powMod_lt _ _ _ (by omega)
    have heq : ((powMod g ((p - 1) / q) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hpow
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp heq
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h1] at hmod
    exact hne hmod

-- Small primes (instant norm_num)
private lemma p_5 : Nat.Prime 5 := by norm_num
private lemma p_7 : Nat.Prime 7 := by norm_num
private lemma p_11 : Nat.Prime 11 := by norm_num
private lemma p_13 : Nat.Prime 13 := by norm_num
private lemma p_43 : Nat.Prime 43 := by norm_num
private lemma p_59 : Nat.Prime 59 := by norm_num
private lemma p_71 : Nat.Prime 71 := by norm_num
private lemma p_83 : Nat.Prime 83 := by norm_num
private lemma p_107 : Nat.Prime 107 := by norm_num
private lemma p_179 : Nat.Prime 179 := by norm_num
private lemma p_281 : Nat.Prime 281 := by norm_num
private lemma p_283 : Nat.Prime 283 := by norm_num
private lemma p_683 : Nat.Prime 683 := by norm_num
private lemma p_971 : Nat.Prime 971 := by norm_num
private lemma p_1163 : Nat.Prime 1163 := by norm_num
private lemma p_1553 : Nat.Prime 1553 := by norm_num
private lemma p_2003 : Nat.Prime 2003 := by norm_num
private lemma p_2657 : Nat.Prime 2657 := by norm_num
private lemma p_2731 : Nat.Prime 2731 := by norm_num
private lemma p_9293 : Nat.Prime 9293 := by norm_num
private lemma p_37171 : Nat.Prime 37171 := by norm_num

-- Lucas-certified primes
private lemma p_43691 : Nat.Prime 43691 := by norm_num
private lemma p_116131 : Nat.Prime 116131 := by norm_num
private lemma p_121369 : Nat.Prime 121369 := by norm_num
private lemma p_174763 : Nat.Prime 174763 := by norm_num
private lemma p_1058389 : Nat.Prime 1058389 := by norm_num
private lemma p_2796203 : Nat.Prime 2796203 := by norm_num
private lemma p_2991673 : Nat.Prime 2991673 := by norm_num
private lemma p_3033169 : Nat.Prime 3033169 := by norm_num
private lemma p_22366891 : Nat.Prime 22366891 := by norm_num
private lemma p_25781083 : Nat.Prime 25781083 := by norm_num
private lemma p_56409643 : Nat.Prime 56409643 := by norm_num
private lemma p_62020897 : Nat.Prime 62020897 := by norm_num
private lemma p_67254877 : Nat.Prime 67254877 := by norm_num
set_option maxRecDepth 100000 in
private lemma p_408485041 : Nat.Prime 408485041 := by norm_num
set_option maxRecDepth 100000 in
private lemma p_715827883 : Nat.Prime 715827883 := by norm_num
set_option maxRecDepth 100000 in
private lemma p_2385608807 : Nat.Prime 2385608807 := by norm_num
set_option maxRecDepth 100000 in
private lemma p_8831418697 : Nat.Prime 8831418697 := by norm_num
set_option maxRecDepth 100000 in
private lemma p_2932031007403 : Nat.Prime 2932031007403 := by norm_num
private lemma p_6713103182899 : Nat.Prime 6713103182899 :=
  prime_by_lucas 6713103182899 19 [(2, 1), (3, 1), (7, 1), (67, 1), (2385608807, 1)] (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact p_2385608807)
    (by decide) (by decide +kernel) (by decide +kernel)

private lemma p_28059810762433 : Nat.Prime 28059810762433 :=
  prime_by_lucas 28059810762433 5 [(2, 6), (3, 1), (41, 1), (53, 1), (67254877, 1)] (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact p_67254877)
    (by decide) (by decide +kernel) (by decide +kernel)

private lemma p_768614336404564651 : Nat.Prime 768614336404564651 :=
  prime_by_lucas 768614336404564651 3
    [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]
    (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma p_1795918038741070627 : Nat.Prime 1795918038741070627 :=
  prime_by_lucas 1795918038741070627 3
    [(2, 1), (3, 1), (73, 1), (811, 1), (12377, 1), (408485041, 1)] (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact p_408485041)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma p_201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  prime_by_lucas 201487636602438195784363 3
    [(2, 1), (3, 1), (7, 1), (79, 1), (2731, 1), (8191, 1), (121369, 1), (22366891, 1)]
    (by decide) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact p_121369
        · exact p_22366891)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma dvd_two_pow_of_odd_dvd {d a : ℕ} (ha : Odd a) (hd : d ∣ a) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ := hd
  rw [hk] at ha ⊢
  have hkodd : Odd k := (Nat.odd_mul.mp ha).2
  have h := hkodd.nat_add_dvd_pow_add_pow (2 ^ d) 1
  rwa [one_pow, ← pow_mul] at h

-- Decidable check for the 540 four-family combinations when e_5 = 2, r ≥ 683, a ∈ {11, 17, 23}:
-- Every tuple with w ≤ 20 EXCEPT (i1=2, i2=3, i3=2, i4=2) either overshoots 2 (52*N ≥ 75*D)
-- or undershoots 4096/2049!
private def G1L : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 1), (3, 8, 7), (4, 16, 13), (7, 128, 103), (5, 160, 139),
   (6, 320, 277), (4, 208, 181), (8, 256, 223), (4, 400, 349)]
private def G2L : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 1), (2, 20, 19), (3, 40, 37), (4, 80, 73), (5, 160, 151)]
private def G3L : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 1), (5, 32, 31), (6, 64, 61)]
private def G4L : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 1), (4, 80, 79), (5, 160, 157), (6, 320, 313)]

private def checkCombo (g1 g2 g3 g4 : ℕ × ℕ × ℕ) : Bool :=
  let w := g1.1 + g2.1 + g3.1 + g4.1
  if decide (20 < w) then true
  else if g1 == (4, 16, 13) && g2 == (4, 80, 73) && g3 == (6, 64, 61) && g4 == (5, 160, 157) then true
  else
    let N := g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1
    let D := g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2
    decide (75 * D ≤ 52 * N) ||
      decide (4 * 26 * 466490 * N * 380 ^ (20 - w) * 2049 < 4096 * 3 * 25 * 466489 * D * 379 ^ (20 - w))

private lemma ok_540 :
    (G1L.all fun g1 => G2L.all fun g2 => G3L.all fun g3 => G4L.all fun g4 =>
      checkCombo g1 g2 g3 g4) = true := by
  decide +kernel

private lemma ok_ban_lt379 :
    ((List.range 379).all fun p =>
      if decide (Nat.Prime p) && (p % 3 == 1) &&
         !(p ∈ ([7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 139, 151, 157, 181, 199, 223, 277, 313, 349] : List ℕ))
      then
        ((p + 1) % 49 == 0) || ((p + 1) % 169 == 0) || ((p + 1) % 97 == 0) ||
        ([11, 17, 23, 41, 53, 71, 83] : List ℕ).any (fun q => (p + 1) % q == 0)
      else true) = true := by
  decide +kernel

private lemma one_le_prod_rat {s : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have h2 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

-- Rule out the four exact pairs (a, r) ∈ {(5, 11), (11, 683), (17, 43691), (23, 2796203)}!
set_option maxHeartbeats 1200000 in
private lemma no_small_four {n r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ ({5, r} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsimple : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (h3 : n.factorization 3 = 1)
    (hfour : (padicValNat 2 n = 5 ∧ r = 11) ∨ (padicValNat 2 n = 11 ∧ r = 683) ∨
      (padicValNat 2 n = 17 ∧ r = 43691) ∨ (padicValNat 2 n = 23 ∧ r = 2796203)) :
    False := by
  classical
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = a := fact2_eq n
  have h5_info := (hS 5).mp (by simp)
  have hr_info := (hS r).mp (by simp)
  have hr_ne5 : r ≠ 5 := by rcases hfour with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hr_ge11 : 11 ≤ r := by rcases hfour with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have h3mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have h5mem : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨p_5, (dvd_pow_self 5 (by decide)).trans h5_info.2.2, hn0⟩
  have hrmem : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_info.1, (dvd_pow_self r (by decide)).trans hr_info.2.2, hn0⟩
  have he5_ge2 : 2 ≤ n.factorization 5 := (p_5.pow_dvd_iff_le_factorization hn0).mp h5_info.2.2
  have her_ge2 : 2 ≤ n.factorization r := (hr_info.1.pow_dvd_iff_le_factorization hn0).mp hr_info.2.2
  -- Define P' := n.primeFactors \ {2, 3, 5, r} (all simple primes ≡ 1 mod 3!)
  let F4 : Finset ℕ := {2, 3, 5, r}
  have hF4_sub : F4 ⊆ n.primeFactors := by
    intro x hx; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  let P' := n.primeFactors \ F4
  have hP'_disj : Disjoint F4 P' := Finset.disjoint_sdiff
  have hpf_eq : n.primeFactors = F4 ∪ P' := (Finset.union_sdiff_of_subset hF4_sub).symm
  have hP'_prop : ∀ p ∈ P', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ r ∧
      n.factorization p = 1 ∧ p % 3 = 1 ∧ 7 ≤ p := by
    intro p hp
    obtain ⟨hpf, hpF⟩ := Finset.mem_sdiff.mp hp
    simp only [F4, Finset.mem_insert, Finset.mem_singleton, not_or] at hpF
    obtain ⟨hp2, hp3, hp5, hpr⟩ := hpF
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hpos := fact_pos hpf
    have hfac1 : n.factorization p = 1 := by
      by_contra hne1
      have hmemS : p ∈ ({5, r} : Finset ℕ) :=
        (hS p).mpr ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmemS
      rcases hmemS with rfl | rfl <;> contradiction
    have hmod_ne2 : p % 3 ≠ 2 := hsimple p hpf hp2 hfac1
    have hmod_ne0 : p % 3 ≠ 0 := fun h0 =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hmod1 : p % 3 = 1 := by omega
    have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hprime (by decide)
    have hge7 : 7 ≤ p := by have := hprime.two_le; omega
    exact ⟨hprime, hp2, hp3, hp5, hpr, hfac1, hmod1, hge7⟩
  -- 2-adic valuation sum on P': ∑_{p ∈ P'} (p+1).factorization 2 ≤ a - 3!
  have hv2_P'_sum : ∑ p ∈ P', (p + 1).factorization 2 ≤ a - 3 := by
    have hfac_2n : (2 * n).factorization 2 = a + 1 := by
      rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, hfac2, add_comm]
    have hfac_prod : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)).factorization 2 =
        ∑ x ∈ n.primeFactors, (1 + x ^ n.factorization x).factorization 2 := by
      rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    rw [hprod, hfac_2n, hpf_eq, Finset.sum_union hP'_disj] at hfac_prod
    have hF4_v2 : 4 ≤ ∑ x ∈ F4, (1 + x ^ n.factorization x).factorization 2 := by
      have h2n : (2 : ℕ) ∉ ({3, 5, r} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
      have h3n : (3 : ℕ) ∉ ({5, r} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
      have h5n : (5 : ℕ) ∉ ({r} : Finset ℕ) := by simp [hr_ne5.symm]
      dsimp only [F4]
      rw [Finset.sum_insert h2n, Finset.sum_insert h3n, Finset.sum_insert h5n, Finset.sum_singleton]
      have hv3 : 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2 := by
        rw [h3]; exact (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 2 ^ 2 ∣ 1 + 3 ^ 1)
      have hv5 : 1 ≤ (1 + 5 ^ n.factorization 5).factorization 2 := by
        have hodd : Odd (5 ^ n.factorization 5) := (by decide : Odd 5).pow
        obtain ⟨k, hk⟩ := hodd
        exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨k + 1, by omega⟩
      have hvr : 1 ≤ (1 + r ^ n.factorization r).factorization 2 := by
        have hodd : Odd (r ^ n.factorization r) := (hr_info.1.odd_of_ne_two hr_info.2.1).pow
        obtain ⟨k, hk⟩ := hodd
        exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨k + 1, by omega⟩
      omega
    have hP'_congr : ∑ p ∈ P', (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ P', (p + 1).factorization 2 :=
      Finset.sum_congr rfl fun p hp => by rw [(hP'_prop p hp).2.2.2.2.2.1, pow_one, add_comm]
    rw [hP'_congr] at hfac_prod
    omega
  have hv2_ge1 : ∀ p ∈ P', 1 ≤ (p + 1).factorization 2 := fun p hp => by
    have hodd := (hP'_prop p hp).1.odd_of_ne_two (hP'_prop p hp).2.1
    obtain ⟨k, hk⟩ := hodd
    exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨k + 1, by omega⟩
  -- Rational product identity:
  -- (4/3) * (1 + 1/5^e5) * (1 + 1/r^er) * ∏_{p ∈ P'} (1 + 1/p) = 2 * 2^a / (2^a + 1)!
  have hrat : (4 / 3 : ℚ) * (1 + 1 / ((5 : ℚ) ^ n.factorization 5)) *
      (1 + 1 / ((r : ℚ) ^ n.factorization r)) * (∏ p ∈ P', ((p : ℚ) + 1) / p) =
      2 * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) := by
    have hn_fac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn0
    have hq_eq : (∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p)) =
        2 * ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      have hnat : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
          2 * ∏ p ∈ n.primeFactors, p ^ n.factorization p := by rw [hprod, ← hn_fac]
      have h1 : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) =
          ((2 * ∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) := congrArg Nat.cast hnat
      push_cast at h1; exact h1
    have hdiv_prod : ∏ p ∈ n.primeFactors, ((1 : ℚ) + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
      have hden_pos : (0 : ℚ) < ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
      rw [← mul_left_inj' hden_pos.ne', ← Finset.prod_mul_distrib]
      have hcongr : ∏ p ∈ n.primeFactors, (((1 : ℚ) + 1 / ((p : ℚ) ^ n.factorization p)) *
          (p : ℚ) ^ n.factorization p) =
          ∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hne : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
          pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
        rw [add_mul, one_mul, one_div_mul_cancel hne, add_comm]
      rw [hcongr, hq_eq]
    have h2n : (2 : ℕ) ∉ ({3, 5, r} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
    have h3n : (3 : ℕ) ∉ ({5, r} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
    have h5n : (5 : ℕ) ∉ ({r} : Finset ℕ) := by simp [hr_ne5.symm]
    rw [hpf_eq, Finset.prod_union hP'_disj] at hdiv_prod
    dsimp only [F4] at hdiv_prod
    rw [Finset.prod_insert h2n, Finset.prod_insert h3n, Finset.prod_insert h5n, Finset.prod_singleton] at hdiv_prod
    have hP'_congr : ∏ p ∈ P', ((1 : ℚ) + 1 / ((p : ℚ) ^ n.factorization p)) =
        ∏ p ∈ P', ((p : ℚ) + 1) / p :=
      Finset.prod_congr rfl fun p hp => by
        rw [(hP'_prop p hp).2.2.2.2.2.1, pow_one]
        have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast (hP'_prop p hp).1.ne_zero
        symm; rw [add_div, div_self hpne]
    rw [hP'_congr, hfac2, h3] at hdiv_prod
    have h3q : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) ^ 1 = 4 / 3 := by norm_num
    have h2q : (1 : ℚ) + 1 / ((2 : ℕ) : ℚ) ^ a = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a := by
      have h2p : (2 : ℚ) ^ a ≠ 0 := by positivity
      push_cast; symm; rw [add_div, div_self h2p]
    rw [h3q, h2q] at hdiv_prod
    have hden_ne : ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a ≠ 0 := by positivity
    rw [← mul_right_inj' hden_ne]
    calc (((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a) *
          ((4 / 3 : ℚ) * (1 + 1 / ((5 : ℚ) ^ n.factorization 5)) *
            (1 + 1 / ((r : ℚ) ^ n.factorization r)) * ∏ p ∈ P', ((p : ℚ) + 1) / p)
        = (((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a) *
          ((4 / 3 : ℚ) * ((1 + 1 / ((5 : ℕ) : ℚ) ^ n.factorization 5) *
            (1 + 1 / ((r : ℕ) : ℚ) ^ n.factorization r))) * ∏ p ∈ P', ((p : ℚ) + 1) / p := by
            push_cast; ring
      _ = 2 := hdiv_prod
      _ = (((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a) * (2 * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) := by
          have h2a : (2 : ℚ) ^ a ≠ 0 := by positivity
          have h2a1 : (2 : ℚ) ^ a + 1 ≠ 0 := by positivity
          field_simp [h2a, h2a1]
  -- Case A: (a = 5, r = 11) — immediate!
  rcases hfour with ⟨ha5, rfl⟩ | hthree
  · rw [ha5] at hv2_P'_sum hrat
    have hcard2 : P'.card ≤ 2 := by
      calc P'.card = ∑ _p ∈ P', 1 := by simp
        _ ≤ ∑ p ∈ P', (p + 1).factorization 2 := Finset.sum_le_sum hv2_ge1
        _ ≤ 2 := hv2_P'_sum
    have h7not : 7 ∉ P' := fun h7 => by
      have h7v : 3 ≤ (7 + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 2 ^ 3 ∣ 7 + 1)
      have := Finset.single_le_sum (f := fun p => (p + 1).factorization 2) (fun _ _ => Nat.zero_le _) h7
      omega
    have hP'_ge13 : ∀ p ∈ P', 13 ≤ p := fun p hp => by
      obtain ⟨hpr, _, _, _, _, _, hmod1, hge7⟩ := hP'_prop p hp
      have hne7 : p ≠ 7 := fun h => h7not (h ▸ hp)
      have hne10 : p ≠ 10 := by rintro rfl; exact absurd hpr (by decide)
      omega
    have hP'_le : ∏ p ∈ P', ((p : ℚ) + 1) / p ≤ (14 / 13 : ℚ) ^ 2 := by
      calc ∏ p ∈ P', ((p : ℚ) + 1) / p
          ≤ ∏ _p ∈ P', (14 / 13 : ℚ) := Finset.prod_le_prod
              (fun p hp => by
                have : (7 : ℚ) ≤ p := by exact_mod_cast (hP'_prop p hp).2.2.2.2.2.2.2
                positivity)
              (fun p hp => by
                have h13 : (13 : ℚ) ≤ p := by exact_mod_cast hP'_ge13 p hp
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith)
        _ = (14 / 13 : ℚ) ^ P'.card := Finset.prod_const _
        _ ≤ (14 / 13 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard2
    have h5le : (1 : ℚ) + 1 / ((5 : ℚ) ^ n.factorization 5) ≤ 26 / 25 := by
      have h25 : (25 : ℚ) ≤ (5 : ℚ) ^ n.factorization 5 := by
        exact_mod_cast le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) he5_ge2)
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 25) h25]
    have h11le : (1 : ℚ) + 1 / ((11 : ℚ) ^ n.factorization 11) ≤ 122 / 121 := by
      have h121 : (121 : ℚ) ≤ (11 : ℚ) ^ n.factorization 11 := by
        exact_mod_cast le_trans (by decide : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by decide) her_ge2)
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 121) h121]
    have hnn1 : (0 : ℚ) ≤ 1 + 1 / ((5 : ℚ) ^ n.factorization 5) := by positivity
    have hnn2 : (0 : ℚ) ≤ 1 + 1 / ((11 : ℚ) ^ n.factorization 11) := by positivity
    have hnn3 : (0 : ℚ) ≤ ∏ p ∈ P', ((p : ℚ) + 1) / p := Finset.prod_nonneg fun p hp => by
      have : (7 : ℚ) ≤ p := by exact_mod_cast (hP'_prop p hp).2.2.2.2.2.2.2
      positivity
    have hm1 := mul_le_mul h5le h11le hnn2 (by norm_num)
    have hm2 := mul_le_mul hm1 hP'_le hnn3 (by norm_num)
    norm_num at hm2 hrat; nlinarith
  -- Case B: (a, r) ∈ {(11, 683), (17, 43691), (23, 2796203)}!
  have ha_ge11 : 11 ≤ a := by rcases hthree with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have ha_le23 : a ≤ 23 := by rcases hthree with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hr_ge683 : 683 ≤ r := by rcases hthree with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hv2_le20 : ∑ p ∈ P', (p + 1).factorization 2 ≤ 20 := by omega
  have htarget_ge : (4096 / 2049 : ℚ) ≤ 2 * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) := by
    have hpow : (2 : ℚ) ^ 11 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha_ge11
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    norm_num at hpow ⊢; linarith
  have htarget_lt2 : 2 * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) < 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [show (0 : ℚ) < (2 : ℚ) ^ a by positivity]
  have hr_ub : (1 : ℚ) + 1 / ((r : ℚ) ^ n.factorization r) ≤ 466490 / 466489 := by
    have hsq : (466489 : ℚ) ≤ (r : ℚ) ^ n.factorization r := by
      have h1 : 466489 ≤ r ^ 2 := by nlinarith
      exact_mod_cast le_trans h1 (Nat.pow_le_pow_right (by omega) her_ge2)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 466489) hsq]
  -- Prove n.factorization 5 is EVEN (since 3 ∣ 2^a + 1 and n.factorization 3 = 1)!
  have he5_even : Even (n.factorization 5) := by
    by_contra hodd
    have hodd' : Odd (n.factorization 5) := Nat.not_even_iff_odd.mp hodd
    have h3_5 : 3 ∣ 1 + 5 ^ n.factorization 5 := by
      have h := hodd'.nat_add_dvd_pow_add_pow 5 1
      rw [one_pow, add_comm (5 ^ n.factorization 5) 1] at h
      exact (by decide : 3 ∣ 5 + 1).trans h
    have h3_2 : 3 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [hfac2]
      have ha_odd : Odd a := by rcases hthree with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)
      have h := ha_odd.nat_add_dvd_pow_add_pow 2 1
      rw [one_pow, add_comm (2 ^ a) 1] at h
      exact h
    have hsub25 : ({2, 5} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hdvd : (1 + 2 ^ n.factorization 2) * (1 + 5 ^ n.factorization 5) ∣ 2 * n := by
      have h := Finset.prod_dvd_prod_of_subset ({2, 5} : Finset ℕ) n.primeFactors
        (fun x => 1 + x ^ n.factorization x) hsub25
      rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 5), hprod] at h
      exact h
    have h3sq : 3 ^ 2 ∣ 2 * n := by
      rw [sq]; exact (mul_dvd_mul h3_2 h3_5).trans hdvd
    have h3sq_n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h3sq
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h3sq_n
    omega
  -- Divisibility helpers on P':
  -- (1) Any odd prime q dividing p + 1 for p ∈ P' with q % 3 = 2 satisfies q ∈ {5, r}!
  have hP'_dvd_2n : ∀ p ∈ P', p + 1 ∣ 2 * n := fun p hp =>
    dvd_two_mul_of_src hn (Finset.mem_sdiff.mp hp).1
      (by rw [(hP'_prop p hp).2.2.2.2.2.1, pow_one, add_comm])
  have hP'_no_bad_2mod3 : ∀ p ∈ P', ∀ q : ℕ, q.Prime → q ≠ 2 → q % 3 = 2 → q ≠ 5 → q ≠ r → ¬ q ∣ p + 1 := by
    intro p hp q hqp hq2 hq3 hq5 hqr hqd
    have hqn : q ∣ n := dvd_of_dvd_two_mul (cop2 hqp hq2) (hqd.trans (hP'_dvd_2n p hp))
    have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩
    have hqpos := fact_pos hqmem
    have hqne1 : n.factorization q ≠ 1 := fun h1 => hsimple q hqmem hq2 h1 hq3
    have hqS : q ∈ ({5, r} : Finset ℕ) :=
      (hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
    rcases hqS with rfl | rfl <;> contradiction
  -- (2) Any prime q ∈ P' (or q ≡ 1 mod 3) divides p + 1 for AT MOST ONE p ∈ P', and q^2 ∤ p + 1!
  have hP'_simple_parent : ∀ p ∈ P', ∀ q : ℕ, q.Prime → q % 3 = 1 → q ∣ p + 1 → q ∈ P' := by
    intro p hp q hqp hq1 hqd
    have hq2 : q ≠ 2 := by omega
    have hqn : q ∣ n := dvd_of_dvd_two_mul (cop2 hqp hq2) (hqd.trans (hP'_dvd_2n p hp))
    have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩
    refine Finset.mem_sdiff.mpr ⟨hqmem, ?_⟩
    simp only [F4, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hr3 : r % 3 = 2 := by rcases hthree with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    exact ⟨hq2, by omega, by omega, by omega⟩
  have hP'_no_sq : ∀ p ∈ P', ∀ q : ℕ, q.Prime → q % 3 = 1 → ¬ q ^ 2 ∣ p + 1 := by
    intro p hp q hqp hq1 hqsq
    have hqP' := hP'_simple_parent p hp q hqp hq1 ((dvd_pow_self q (by decide)).trans hqsq)
    have hq2 : q ≠ 2 := by omega
    have hqsq_n : q ^ 2 ∣ n := ((cop2 hqp hq2).pow_left 2).dvd_of_dvd_mul_left (hqsq.trans (hP'_dvd_2n p hp))
    have hge2 := (hqp.pow_dvd_iff_le_factorization hn0).mp hqsq_n
    have h1 := (hP'_prop q hqP').2.2.2.2.2.1
    omega
  have hP'_unique_child : ∀ q : ℕ, q.Prime → q % 3 = 1 →
      ∀ p1 ∈ P', ∀ p2 ∈ P', q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2 := by
    intro q hqp hq1 p1 hp1 p2 hp2 hd1 hd2
    by_contra hne
    have hqP' := hP'_simple_parent p1 hp1 q hqp hq1 hd1
    have hsub : ({p1, p2} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Finset.mem_sdiff.mp hp1).1
      · exact (Finset.mem_sdiff.mp hp2).1
    have hprod2 : (p1 + 1) * (p2 + 1) ∣ 2 * n := by
      have h := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
      rw [Finset.prod_pair hne, (hP'_prop p1 hp1).2.2.2.2.2.1, (hP'_prop p2 hp2).2.2.2.2.2.1,
        pow_one, pow_one, add_comm 1 p1, add_comm 1 p2, hprod] at h
      exact h
    have hqsq : q ^ 2 ∣ 2 * n := by rw [sq]; exact (mul_dvd_mul hd1 hd2).trans hprod2
    have hqsq_n : q ^ 2 ∣ n := ((cop2 hqp (by omega)).pow_left 2).dvd_of_dvd_mul_left hqsq
    have hge2 := (hqp.pow_dvd_iff_le_factorization hn0).mp hqsq_n
    have h1 := (hP'_prop q hqP').2.2.2.2.2.1
    omega
  -- 97 ∉ P' (since 7^2 ∣ 98)!
  have h97not : 97 ∉ P' := fun h97 => hP'_no_sq 97 h97 7 p_7 (by decide) (by decide)
  -- Every p ∈ P' with p < 379 belongs to S19!
  have hP'_lt379 : ∀ p ∈ P', p < 379 →
      p ∈ ([7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 139, 151, 157, 181, 199, 223, 277, 313, 349] : List ℕ) := by
    intro p hp hlt
    by_contra hnot
    have hok := ok_ban_lt379
    simp only [List.all_eq_true, List.mem_range] at hok
    have hb := hok p hlt
    have hcond : (decide (Nat.Prime p) && (p % 3 == 1) &&
        !(p ∈ ([7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 139, 151, 157, 181, 199, 223, 277, 313, 349] : List ℕ))) = true := by
      simp [(hP'_prop p hp).1, (hP'_prop p hp).2.2.2.2.2.2.1, hnot]
    rw [if_pos hcond] at hb
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ((h49 | h169) | h97) | ⟨q, hqm, hqd⟩
    · exact hP'_no_sq p hp 7 p_7 (by decide) (Nat.dvd_of_mod_eq_zero h49)
    · exact hP'_no_sq p hp 13 p_13 (by decide) (Nat.dvd_of_mod_eq_zero h169)
    · exact h97not (hP'_simple_parent p hp 97 (by norm_num) (by decide) (Nat.dvd_of_mod_eq_zero h97))
    · rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        exact hP'_no_bad_2mod3 p hp _ (by norm_num) (by decide) (by decide) (by decide) (by omega)
          (Nat.dvd_of_mod_eq_zero hqd)
  -- Partition P' into 4 disjoint families G1..G4 + tail T!
  let F1 : Finset ℕ := {7, 13, 103, 139, 181, 223, 277, 349}
  let F2 : Finset ℕ := {19, 37, 73, 151}
  let F3 : Finset ℕ := {31, 61}
  let F4f : Finset ℕ := {79, 157, 313}
  let G1 := P' ∩ F1
  let G2 := P' ∩ F2
  let G3 := P' ∩ F3
  let G4 := P' ∩ F4f
  let Tall := F1 ∪ F2 ∪ F3 ∪ F4f
  let T := P' \ Tall
  have hP'_part : P' = G1 ∪ G2 ∪ G3 ∪ G4 ∪ T := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, G1, G2, G3, G4, Tall, T]
    constructor
    · intro hx
      by_cases h1 : x ∈ F1
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx, h1⟩)))
      · by_cases h2 : x ∈ F2
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, h2⟩)))
        · by_cases h3 : x ∈ F3
          · exact Or.inl (Or.inl (Or.inr ⟨hx, h3⟩))
          · by_cases h4 : x ∈ F4f
            · exact Or.inl (Or.inr ⟨hx, h4⟩)
            · exact Or.inr ⟨hx, by simp [h1, h2, h3, h4]⟩
    · rintro ((((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hdj12 : Disjoint G1 G2 := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
  have hdj12_3 : Disjoint (G1 ∪ G2) G3 := Disjoint.mono
    (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
      (Finset.inter_subset_right.trans Finset.subset_union_right)) Finset.inter_subset_right (by decide)
  have hdj123_4 : Disjoint (G1 ∪ G2 ∪ G3) G4 := Disjoint.mono
    (Finset.union_subset
      (Finset.union_subset (Finset.inter_subset_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (Finset.inter_subset_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
      (Finset.inter_subset_right.trans Finset.subset_union_right)) Finset.inter_subset_right (by decide)
  have hdj_T : Disjoint (G1 ∪ G2 ∪ G3 ∪ G4) T := Finset.disjoint_left.mpr fun x h1 h2 => by
    have hnot : x ∉ Tall := (Finset.mem_sdiff.mp h2).2
    simp only [Finset.mem_union, Finset.mem_inter, G1, G2, G3, G4, Tall] at h1 hnot
    rcases h1 with (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> simp [h] at hnot
  -- Tail bound: every p ∈ T has ((p : ℚ) + 1) / p ≤ (380 / 379) ^ (p + 1).factorization 2!
  have hT_item : ∀ p ∈ T, ((p : ℚ) + 1) / p ≤ (380 / 379 : ℚ) ^ (p + 1).factorization 2 := by
    intro p hp
    obtain ⟨hpP', hpnot⟩ := Finset.mem_sdiff.mp hp
    by_cases hlt : p < 379
    · have h19 := hP'_lt379 p hpP' hlt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h19
      simp only [Tall, F1, F2, F3, F4f, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
      rcases h19 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hpnot.1.1.1.1 rfl).elim
      · exact (hpnot.1.1.1.2.1 rfl).elim
      · exact (hpnot.1.1.2.1 rfl).elim
      · exact (hpnot.1.2.1 rfl).elim
      · exact (hpnot.1.1.2.2.1 rfl).elim
      · exact (hpnot.1.2.2 rfl).elim
      · exact (hpnot.1.1.2.2.2.1 rfl).elim
      · exact (hpnot.2.1 rfl).elim
      · exact (hpnot.1.1.1.2.2.1 rfl).elim
      · -- p = 127: v2(128) = 7, 128/127 ≤ (380/379)^7!
        have hv7 : (127 + 1).factorization 2 = 7 := by
          rw [show (127 + 1 : ℕ) = 2 ^ 7 by decide, Nat.prime_two.factorization_pow]; simp
        rw [hv7]; norm_num
      · exact (hpnot.1.1.1.2.2.2.1 rfl).elim
      · exact (hpnot.1.1.2.2.2.2 rfl).elim
      · exact (hpnot.2.2.1 rfl).elim
      · exact (hpnot.1.1.1.2.2.2.2.1 rfl).elim
      · -- p = 199: v2(200) = 3, 200/199 ≤ (380/379)^3!
        have hv3 : (199 + 1).factorization 2 = 3 := by
          rw [show (199 + 1 : ℕ) = 2 ^ 3 * 5 ^ 2 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.prime_two.factorization_pow, p_5.factorization_pow]; simp
        rw [hv3]; norm_num
      · exact (hpnot.1.1.1.2.2.2.2.2.1 rfl).elim
      · exact (hpnot.1.1.1.2.2.2.2.2.2.1 rfl).elim
      · exact (hpnot.2.2.2 rfl).elim
      · exact (hpnot.1.1.1.2.2.2.2.2.2.2 rfl).elim
    · have h379 : (379 : ℚ) ≤ p := by exact_mod_cast (by omega : 379 ≤ p)
      have h1 : ((p : ℚ) + 1) / p ≤ 380 / 379 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      have h2 : (380 / 379 : ℚ) ^ 1 ≤ (380 / 379 : ℚ) ^ (p + 1).factorization 2 :=
        pow_le_pow_right₀ (by norm_num) (hv2_ge1 p hpP')
      linarith [pow_one (380 / 379 : ℚ)]
  have hT_prod : ∏ p ∈ T, ((p : ℚ) + 1) / p ≤ (380 / 379 : ℚ) ^ (∑ p ∈ T, (p + 1).factorization 2) := by
    calc ∏ p ∈ T, ((p : ℚ) + 1) / p
        ≤ ∏ p ∈ T, (380 / 379 : ℚ) ^ (p + 1).factorization 2 :=
          Finset.prod_le_prod (fun p hp => by
            have : (7 : ℚ) ≤ p := by exact_mod_cast (hP'_prop p (Finset.mem_sdiff.mp hp).1).2.2.2.2.2.2.2
            positivity) hT_item
      _ = (380 / 379 : ℚ) ^ (∑ p ∈ T, (p + 1).factorization 2) :=
          Finset.prod_pow_eq_pow_sum T (fun p => (p + 1).factorization 2) (380 / 379 : ℚ)
  -- Classify each of G1, G2, G3, G4 into (w, num, den) ∈ G_kL!
  have hv2_lit : (7 + 1).factorization 2 = 3 ∧ (13 + 1).factorization 2 = 1 ∧
      (19 + 1).factorization 2 = 2 ∧ (31 + 1).factorization 2 = 5 ∧
      (37 + 1).factorization 2 = 1 ∧ (61 + 1).factorization 2 = 1 ∧
      (73 + 1).factorization 2 = 1 ∧ (79 + 1).factorization 2 = 4 ∧
      (103 + 1).factorization 2 = 3 ∧ (139 + 1).factorization 2 = 2 ∧
      (151 + 1).factorization 2 = 3 ∧ (157 + 1).factorization 2 = 1 ∧
      (181 + 1).factorization 2 = 1 ∧ (223 + 1).factorization 2 = 5 ∧
      (277 + 1).factorization 2 = 1 ∧ (313 + 1).factorization 2 = 1 ∧
      (349 + 1).factorization 2 = 1 := by
    have hfac : ∀ m k u : ℕ, m = 2 ^ k * u → Odd u → m.factorization 2 = k := fun m k u heq ho => by
      have hu0 : u ≠ 0 := by rintro rfl; exact absurd ho (by decide)
      rw [heq, Nat.factorization_mul (by positivity) hu0, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (Nat.odd_iff.mp ho |> fun h h2 => by omega), add_zero]
    refine ⟨hfac 8 3 1 rfl (by decide), hfac 14 1 7 rfl (by decide), hfac 20 2 5 rfl (by decide),
      hfac 32 5 1 rfl (by decide), hfac 38 1 19 rfl (by decide), hfac 62 1 31 rfl (by decide),
      hfac 74 1 37 rfl (by decide), hfac 80 4 5 rfl (by decide), hfac 104 3 13 rfl (by decide),
      hfac 140 2 35 rfl (by decide), hfac 152 3 19 rfl (by decide), hfac 158 1 79 rfl (by decide),
      hfac 182 1 91 rfl (by decide), hfac 224 5 7 rfl (by decide), hfac 278 1 139 rfl (by decide),
      hfac 314 1 157 rfl (by decide), hfac 350 1 175 rfl (by decide)⟩
  -- G1 classification!
  have hG1_cls : ∃ g1 ∈ G1L, ∑ p ∈ G1, (p + 1).factorization 2 = g1.1 ∧
      ∏ p ∈ G1, ((p : ℚ) + 1) / p = (g1.2.1 : ℚ) / (g1.2.2 : ℚ) ∧
      (g1 = (4, 16, 13) → G1 = {7, 13}) := by
    have h13_7 : 13 ∈ G1 → 7 ∈ G1 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 13 (Finset.mem_inter.mp h).1 7 p_7 (by decide) (by decide), by simp [F1]⟩
    have h139_7 : 139 ∈ G1 → 7 ∈ G1 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 139 (Finset.mem_inter.mp h).1 7 p_7 (by decide) (by decide), by simp [F1]⟩
    have h181_7 : 181 ∈ G1 → 7 ∈ G1 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 181 (Finset.mem_inter.mp h).1 7 p_7 (by decide) (by decide), by simp [F1]⟩
    have h223_7 : 223 ∈ G1 → 7 ∈ G1 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 223 (Finset.mem_inter.mp h).1 7 p_7 (by decide) (by decide), by simp [F1]⟩
    have h349_7 : 349 ∈ G1 → 7 ∈ G1 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 349 (Finset.mem_inter.mp h).1 7 p_7 (by decide) (by decide), by simp [F1]⟩
    have h103_13 : 103 ∈ G1 → 13 ∈ G1 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 103 (Finset.mem_inter.mp h).1 13 p_13 (by decide) (by decide), by simp [F1]⟩
    have h277_139 : 277 ∈ G1 → 139 ∈ G1 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 277 (Finset.mem_inter.mp h).1 139 (by norm_num) (by decide) (by decide), by simp [F1]⟩
    have h7u : ∀ x ∈ G1, ∀ y ∈ G1, 7 ∣ x + 1 → 7 ∣ y + 1 → x = y := fun x hx y hy hdx hdy =>
      hP'_unique_child 7 p_7 (by decide) x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hdx hdy
    -- Also 181 ∈ G1 => 13 ∈ G1 (since 13 ∣ 182), contradicting h7u 13 181!
    have h181_not : 181 ∉ G1 := fun h181 => by
      have h13 : 13 ∈ G1 := Finset.mem_inter.mpr
        ⟨hP'_simple_parent 181 (Finset.mem_inter.mp h181).1 13 p_13 (by decide) (by decide), by simp [F1]⟩
      have := h7u 13 h13 181 h181 (by decide) (by decide); omega
    have hG1_cases : G1 = ∅ ∨ G1 = {7} ∨ G1 = {7, 13} ∨ G1 = {7, 13, 103} ∨
        G1 = {7, 139} ∨ G1 = {7, 139, 277} ∨ G1 = {7, 223} ∨ G1 = {7, 349} := by
      by_cases h7 : 7 ∈ G1
      · by_cases h13 : 13 ∈ G1
        · have h139 : 139 ∉ G1 := fun h => by have := h7u 13 h13 139 h (by decide) (by decide); omega
          have h223 : 223 ∉ G1 := fun h => by have := h7u 13 h13 223 h (by decide) (by decide); omega
          have h349 : 349 ∉ G1 := fun h => by have := h7u 13 h13 349 h (by decide) (by decide); omega
          have h277 : 277 ∉ G1 := fun h => h139 (h277_139 h)
          by_cases h103 : 103 ∈ G1
          · right; right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
            · rintro (rfl | rfl | rfl) <;> assumption
          · right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
            · rintro (rfl | rfl) <;> assumption
        · have h103 : 103 ∉ G1 := fun h => h13 (h103_13 h)
          by_cases h139 : 139 ∈ G1
          · have h223 : 223 ∉ G1 := fun h => by have := h7u 139 h139 223 h (by decide) (by decide); omega
            have h349 : 349 ∉ G1 := fun h => by have := h7u 139 h139 349 h (by decide) (by decide); omega
            by_cases h277 : 277 ∈ G1
            · right; right; right; right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
              · rintro (rfl | rfl | rfl) <;> assumption
            · right; right; right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
              · rintro (rfl | rfl) <;> assumption
          · have h277 : 277 ∉ G1 := fun h => h139 (h277_139 h)
            by_cases h223 : 223 ∈ G1
            · have h349 : 349 ∉ G1 := fun h => by have := h7u 223 h223 349 h (by decide) (by decide); omega
              right; right; right; right; right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
              · rintro (rfl | rfl) <;> assumption
            · by_cases h349 : 349 ∈ G1
              · right; right; right; right; right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
                · rintro (rfl | rfl) <;> assumption
              · right; left; ext x; simp only [Finset.mem_singleton]
                constructor
                · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
                · rintro rfl; exact h7
      · left; ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have := (Finset.mem_inter.mp hx).2; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h7 hx
        · exact h7 (h13_7 hx)
        · exact h7 (h13_7 (h103_13 hx))
        · exact h7 (h139_7 hx)
        · exact h181_not hx
        · exact h7 (h223_7 hx)
        · exact h7 (h139_7 (h277_139 hx))
        · exact h7 (h349_7 hx)
    rcases hG1_cases with h | h | h | h | h | h | h | h
    · exact ⟨(0, 1, 1), by simp [G1L], by simp [h], by simp [h], fun hc => by cases hc⟩
    · exact ⟨(3, 8, 7), by simp [G1L], by simp [h, hv2_lit], by rw [h]; norm_num, fun hc => by cases hc⟩
    · exact ⟨(4, 16, 13), by simp [G1L], by rw [h, Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_pair (by decide)]; norm_num, fun _ => h⟩
    · exact ⟨(7, 128, 103), by simp [G1L],
        by rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; norm_num, fun hc => by cases hc⟩
    · exact ⟨(5, 160, 139), by simp [G1L], by rw [h, Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_pair (by decide)]; norm_num, fun hc => by cases hc⟩
    · exact ⟨(6, 320, 277), by simp [G1L],
        by rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; norm_num, fun hc => by cases hc⟩
    · exact ⟨(8, 256, 223), by simp [G1L], by rw [h, Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_pair (by decide)]; norm_num, fun hc => by cases hc⟩
    · exact ⟨(4, 400, 349), by simp [G1L], by rw [h, Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_pair (by decide)]; norm_num, fun hc => by cases hc⟩
  -- G2 classification!
  have hG2_cls : ∃ g2 ∈ G2L, ∑ p ∈ G2, (p + 1).factorization 2 = g2.1 ∧
      ∏ p ∈ G2, ((p : ℚ) + 1) / p = (g2.2.1 : ℚ) / (g2.2.2 : ℚ) ∧
      (g2 = (4, 80, 73) → G2 = {19, 37, 73}) := by
    have h37_19 : 37 ∈ G2 → 19 ∈ G2 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 37 (Finset.mem_inter.mp h).1 19 (by norm_num) (by decide) (by decide), by simp [F2]⟩
    have h151_19 : 151 ∈ G2 → 19 ∈ G2 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 151 (Finset.mem_inter.mp h).1 19 (by norm_num) (by decide) (by decide), by simp [F2]⟩
    have h73_37 : 73 ∈ G2 → 37 ∈ G2 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 73 (Finset.mem_inter.mp h).1 37 (by norm_num) (by decide) (by decide), by simp [F2]⟩
    have h19u : ∀ x ∈ G2, ∀ y ∈ G2, 19 ∣ x + 1 → 19 ∣ y + 1 → x = y := fun x hx y hy hdx hdy =>
      hP'_unique_child 19 (by norm_num) (by decide) x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hdx hdy
    have hG2_cases : G2 = ∅ ∨ G2 = {19} ∨ G2 = {19, 37} ∨ G2 = {19, 37, 73} ∨ G2 = {19, 151} := by
      by_cases h19 : 19 ∈ G2
      · by_cases h37 : 37 ∈ G2
        · have h151 : 151 ∉ G2 := fun h => by have := h19u 37 h37 151 h (by decide) (by decide); omega
          by_cases h73 : 73 ∈ G2
          · right; right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx h151
            · rintro (rfl | rfl | rfl) <;> assumption
          · right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
            · rintro (rfl | rfl) <;> assumption
        · have h73 : 73 ∉ G2 := fun h => h37 (h73_37 h)
          by_cases h151 : 151 ∈ G2
          · right; right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
            · rintro (rfl | rfl) <;> assumption
          · right; left; ext x; simp only [Finset.mem_singleton]
            constructor
            · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
            · rintro rfl; exact h19
      · left; ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have := (Finset.mem_inter.mp hx).2; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl
        · exact h19 hx
        · exact h19 (h37_19 hx)
        · exact h19 (h37_19 (h73_37 hx))
        · exact h19 (h151_19 hx)
    rcases hG2_cases with h | h | h | h | h
    · exact ⟨(0, 1, 1), by simp [G2L], by simp [h], by simp [h], fun hc => by cases hc⟩
    · exact ⟨(2, 20, 19), by simp [G2L], by simp [h, hv2_lit], by rw [h]; norm_num, fun hc => by cases hc⟩
    · exact ⟨(3, 40, 37), by simp [G2L], by rw [h, Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_pair (by decide)]; norm_num, fun hc => by cases hc⟩
    · exact ⟨(4, 80, 73), by simp [G2L],
        by rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; norm_num, fun _ => h⟩
    · exact ⟨(5, 160, 151), by simp [G2L], by rw [h, Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_pair (by decide)]; norm_num, fun hc => by cases hc⟩
  -- G3 classification!
  have hG3_cls : ∃ g3 ∈ G3L, ∑ p ∈ G3, (p + 1).factorization 2 = g3.1 ∧
      ∏ p ∈ G3, ((p : ℚ) + 1) / p = (g3.2.1 : ℚ) / (g3.2.2 : ℚ) ∧
      (g3 = (6, 64, 61) → G3 = {31, 61}) := by
    have h61_31 : 61 ∈ G3 → 31 ∈ G3 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 61 (Finset.mem_inter.mp h).1 31 (by norm_num) (by decide) (by decide), by simp [F3]⟩
    have hG3_cases : G3 = ∅ ∨ G3 = {31} ∨ G3 = {31, 61} := by
      by_cases h31 : 31 ∈ G3
      · by_cases h61 : 61 ∈ G3
        · right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F3, Finset.mem_insert, Finset.mem_singleton] at this; exact this
          · rintro (rfl | rfl) <;> assumption
        · right; left; ext x; simp only [Finset.mem_singleton]
          constructor
          · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F3, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · rfl
            · exact absurd hx h61
          · rintro rfl; exact h31
      · left; ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have := (Finset.mem_inter.mp hx).2; simp only [F3, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact h31 hx
        · exact h31 (h61_31 hx)
    rcases hG3_cases with h | h | h
    · exact ⟨(0, 1, 1), by simp [G3L], by simp [h], by simp [h], fun hc => by cases hc⟩
    · exact ⟨(5, 32, 31), by simp [G3L], by simp [h, hv2_lit], by rw [h]; norm_num, fun hc => by cases hc⟩
    · exact ⟨(6, 64, 61), by simp [G3L], by rw [h, Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_pair (by decide)]; norm_num, fun _ => h⟩
  -- G4 classification!
  have hG4_cls : ∃ g4 ∈ G4L, ∑ p ∈ G4, (p + 1).factorization 2 = g4.1 ∧
      ∏ p ∈ G4, ((p : ℚ) + 1) / p = (g4.2.1 : ℚ) / (g4.2.2 : ℚ) ∧
      (g4 = (5, 160, 157) → G4 = {79, 157}) := by
    have h157_79 : 157 ∈ G4 → 79 ∈ G4 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 157 (Finset.mem_inter.mp h).1 79 (by norm_num) (by decide) (by decide), by simp [F4f]⟩
    have h313_157 : 313 ∈ G4 → 157 ∈ G4 := fun h => Finset.mem_inter.mpr
      ⟨hP'_simple_parent 313 (Finset.mem_inter.mp h).1 157 (by norm_num) (by decide) (by decide), by simp [F4f]⟩
    have hG4_cases : G4 = ∅ ∨ G4 = {79} ∨ G4 = {79, 157} ∨ G4 = {79, 157, 313} := by
      by_cases h79 : 79 ∈ G4
      · by_cases h157 : 157 ∈ G4
        · by_cases h313 : 313 ∈ G4
          · right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F4f, Finset.mem_insert, Finset.mem_singleton] at this; exact this
            · rintro (rfl | rfl | rfl) <;> assumption
          · right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F4f, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx h313
            · rintro (rfl | rfl) <;> assumption
        · have h313 : 313 ∉ G4 := fun h => h157 (h313_157 h)
          right; left; ext x; simp only [Finset.mem_singleton]
          constructor
          · intro hx; have := (Finset.mem_inter.mp hx).2; simp only [F4f, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl <;> first | (simp; done) | exact absurd hx (by assumption)
          · rintro rfl; exact h79
      · left; ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have := (Finset.mem_inter.mp hx).2; simp only [F4f, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact h79 hx
        · exact h79 (h157_79 hx)
        · exact h79 (h157_79 (h313_157 hx))
    rcases hG4_cases with h | h | h | h
    · exact ⟨(0, 1, 1), by simp [G4L], by simp [h], by simp [h], fun hc => by cases hc⟩
    · exact ⟨(4, 80, 79), by simp [G4L], by simp [h, hv2_lit], by rw [h]; norm_num, fun hc => by cases hc⟩
    · exact ⟨(5, 160, 157), by simp [G4L], by rw [h, Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_pair (by decide)]; norm_num, fun _ => h⟩
    · exact ⟨(6, 320, 313), by simp [G4L],
        by rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; omega,
        by rw [h, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; norm_num, fun hc => by cases hc⟩
  obtain ⟨g1, hg1m, hg1w, hg1p, hg1eq⟩ := hG1_cls
  obtain ⟨g2, hg2m, hg2w, hg2p, hg2eq⟩ := hG2_cls
  obtain ⟨g3, hg3m, hg3w, hg3p, hg3eq⟩ := hG3_cls
  obtain ⟨g4, hg4m, hg4w, hg4p, hg4eq⟩ := hG4_cls
  have hP'_sum_eq : ∑ p ∈ P', (p + 1).factorization 2 =
      g1.1 + g2.1 + g3.1 + g4.1 + ∑ p ∈ T, (p + 1).factorization 2 := by
    rw [hP'_part, Finset.sum_union hdj_T, Finset.sum_union hdj123_4, Finset.sum_union hdj12_3,
      Finset.sum_union hdj12, hg1w, hg2w, hg3w, hg4w]
  have hP'_prod_eq : ∏ p ∈ P', ((p : ℚ) + 1) / p =
      ((g1.2.1 : ℚ) / g1.2.2) * ((g2.2.1 : ℚ) / g2.2.2) * ((g3.2.1 : ℚ) / g3.2.2) *
      ((g4.2.1 : ℚ) / g4.2.2) * (∏ p ∈ T, ((p : ℚ) + 1) / p) := by
    rw [hP'_part, Finset.prod_union hdj_T, Finset.prod_union hdj123_4, Finset.prod_union hdj12_3,
      Finset.prod_union hdj12, hg1p, hg2p, hg3p, hg4p]
  have hw_le20 : g1.1 + g2.1 + g3.1 + g4.1 ≤ 20 := by omega
  have hT_v2_le : ∑ p ∈ T, (p + 1).factorization 2 ≤ 20 - (g1.1 + g2.1 + g3.1 + g4.1) := by omega
  -- Split on e_5 = 2 vs 4 ≤ e_5!
  by_cases he5_2 : n.factorization 5 = 2
  · -- e_5 = 2: invoke ok_540!
    have hok := ok_540
    simp only [List.all_eq_true] at hok
    have hchk := hok g1 hg1m g2 hg2m g3 hg3m g4 hg4m
    dsimp only [checkCombo] at hchk
    rw [if_neg (by simp; omega)] at hchk
    have hg1p1 : (0 : ℚ) < g1.2.1 := by
      simp only [G1L, List.mem_cons, List.not_mem_nil, or_false] at hg1m
      rcases hg1m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hg2p1 : (0 : ℚ) < g2.2.1 := by
      simp only [G2L, List.mem_cons, List.not_mem_nil, or_false] at hg2m
      rcases hg2m with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hg3p1 : (0 : ℚ) < g3.2.1 := by
      simp only [G3L, List.mem_cons, List.not_mem_nil, or_false] at hg3m
      rcases hg3m with rfl | rfl | rfl <;> norm_num
    have hg4p1 : (0 : ℚ) < g4.2.1 := by
      simp only [G4L, List.mem_cons, List.not_mem_nil, or_false] at hg4m
      rcases hg4m with rfl | rfl | rfl | rfl <;> norm_num
    have hg1p2 : (0 : ℚ) < g1.2.2 := by
      simp only [G1L, List.mem_cons, List.not_mem_nil, or_false] at hg1m
      rcases hg1m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hg2p2 : (0 : ℚ) < g2.2.2 := by
      simp only [G2L, List.mem_cons, List.not_mem_nil, or_false] at hg2m
      rcases hg2m with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hg3p2 : (0 : ℚ) < g3.2.2 := by
      simp only [G3L, List.mem_cons, List.not_mem_nil, or_false] at hg3m
      rcases hg3m with rfl | rfl | rfl <;> norm_num
    have hg4p2 : (0 : ℚ) < g4.2.2 := by
      simp only [G4L, List.mem_cons, List.not_mem_nil, or_false] at hg4m
      rcases hg4m with rfl | rfl | rfl | rfl <;> norm_num
    have hN_pos : (0 : ℚ) < (g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) := by
      push_cast; exact mul_pos (mul_pos (mul_pos hg1p1 hg2p1) hg3p1) hg4p1
    have hD_pos : (0 : ℚ) < (g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) := by
      push_cast; exact mul_pos (mul_pos (mul_pos hg1p2 hg2p2) hg3p2) hg4p2
    have hfrac_eq : ((g1.2.1 : ℚ) / g1.2.2) * ((g2.2.1 : ℚ) / g2.2.2) * ((g3.2.1 : ℚ) / g3.2.2) *
        ((g4.2.1 : ℚ) / g4.2.2) = ((g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) : ℚ) /
        ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ) := by push_cast; ring
    have h5v : (1 : ℚ) + 1 / ((5 : ℚ) ^ n.factorization 5) = 26 / 25 := by rw [he5_2]; norm_num
    rw [h5v, hP'_prod_eq, hfrac_eq] at hrat
    by_cases hsurv : g1 = (4, 16, 13) ∧ g2 = (4, 80, 73) ∧ g3 = (6, 64, 61) ∧ g4 = (5, 160, 157)
    · -- Unique survivor! w = 19 => a = 23, r = 2796203, T.card ≤ 1, empty band [9950, 9951]!
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hsurv
      have ha23 : a = 23 := by
        rcases hthree with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · omega
        · omega
        · exact h
      have hr279 : r = 2796203 := by
        rcases hthree with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · omega
        · omega
        · exact h
      subst hr279
      have hT_v2_le1 : ∑ p ∈ T, (p + 1).factorization 2 ≤ 1 := by omega
      have hT_card1 : T.card ≤ 1 := by
        calc T.card = ∑ _p ∈ T, 1 := by simp
          _ ≤ ∑ p ∈ T, (p + 1).factorization 2 := Finset.sum_le_sum fun p hp => hv2_ge1 p (Finset.mem_sdiff.mp hp).1
          _ ≤ 1 := hT_v2_le1
      have hr_lo : (1 : ℚ) < 1 + 1 / ((2796203 : ℚ) ^ n.factorization 2796203) := by
        have : (0 : ℚ) < 1 / ((2796203 : ℚ) ^ n.factorization 2796203) :=
          div_pos zero_lt_one (pow_pos (by norm_num) _)
        linarith
      have hr_hi : (1 : ℚ) + 1 / ((2796203 : ℚ) ^ n.factorization 2796203) ≤
          (2796203 ^ 2 + 1 : ℚ) / (2796203 ^ 2 : ℚ) := by
        have hsq : (2796203 ^ 2 : ℚ) ≤ (2796203 : ℚ) ^ n.factorization 2796203 := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) her_ge2
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2796203 ^ 2) hsq
        norm_num at this ⊢; linarith
      rw [ha23] at hrat
      by_cases hTne : T.Nonempty
      · obtain ⟨q, hqT⟩ := hTne
        have hTeq : T = {q} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hqT, fun x hx => Finset.card_le_one.mp hT_card1 x hx q hqT⟩
        rw [hTeq, Finset.prod_singleton] at hrat
        have hqpos : (0 : ℚ) < q := by exact_mod_cast (hP'_prop q (Finset.mem_sdiff.mp hqT).1).1.pos
        by_cases hle : q ≤ 9950
        · have hqle : ((9951 : ℚ) / 9950) ≤ ((q : ℚ) + 1) / q := by
            have hqq : (q : ℚ) ≤ 9950 := by exact_mod_cast hle
            rw [div_le_div_iff₀ (by norm_num) hqpos]; linarith
          have h1 : (4 / 3 : ℚ) * (26 / 25) * 1 *
              (((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ) * (9951 / 9950)) <
              (4 / 3 : ℚ) * (26 / 25) * (1 + 1 / ((2796203 : ℚ) ^ n.factorization 2796203)) *
              (((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ) * (((q : ℚ) + 1) / q)) := by
            have hq_pos : (0 : ℚ) < ((q : ℚ) + 1) / q := div_pos (by linarith) hqpos
            have hC_pos : (0 : ℚ) < ((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ) := by norm_num
            have hstep1 : (4 / 3 : ℚ) * (26 / 25) * 1 *
                  (((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ) * (9951 / 9950)) ≤
                (4 / 3 : ℚ) * (26 / 25) * 1 *
                  (((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ) * (((q : ℚ) + 1) / q)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqle hC_pos.le) (by norm_num)
            have hstep2 : (4 / 3 : ℚ) * (26 / 25) * 1 <
                (4 / 3 : ℚ) * (26 / 25) * (1 + 1 / ((2796203 : ℚ) ^ n.factorization 2796203)) :=
              mul_lt_mul_of_pos_left hr_lo (by norm_num)
            have hstep3 := mul_lt_mul_of_pos_right hstep2 (mul_pos hC_pos hq_pos)
            exact lt_of_le_of_lt hstep1 hstep3
          norm_num at h1 hrat; linarith
        · have hge : 9951 ≤ q := by omega
          have hqge : ((q : ℚ) + 1) / q ≤ 9952 / 9951 := by
            have hqq : (9951 : ℚ) ≤ q := by exact_mod_cast hge
            rw [div_le_div_iff₀ hqpos (by norm_num)]; linarith
          have h1 : (4 / 3 : ℚ) * (26 / 25) * (1 + 1 / ((2796203 : ℚ) ^ n.factorization 2796203)) *
              (((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ) * (((q : ℚ) + 1) / q)) ≤
              (4 / 3 : ℚ) * (26 / 25) * ((2796203 ^ 2 + 1 : ℚ) / (2796203 ^ 2 : ℚ)) *
              (((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ) * (9952 / 9951)) := by
            have hnnq : (0 : ℚ) ≤ ((q : ℚ) + 1) / q := div_nonneg (by linarith) hqpos.le
            have hC_nn : (0 : ℚ) ≤ ((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ) := by norm_num
            have hL : (4 / 3 : ℚ) * (26 / 25) * (1 + 1 / ((2796203 : ℚ) ^ n.factorization 2796203)) ≤
                (4 / 3 : ℚ) * (26 / 25) * ((2796203 ^ 2 + 1 : ℚ) / (2796203 ^ 2 : ℚ)) :=
              mul_le_mul_of_nonneg_left hr_hi (by norm_num)
            have hR : ((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ) * (((q : ℚ) + 1) / q) ≤
                ((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ) * (9952 / 9951) :=
              mul_le_mul_of_nonneg_left hqge hC_nn
            exact mul_le_mul hL hR (mul_nonneg hC_nn hnnq) (by norm_num)
          norm_num at h1 hrat; linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, Finset.prod_empty, mul_one] at hrat
        have h1 : (4 / 3 : ℚ) * (26 / 25) * (1 + 1 / ((2796203 : ℚ) ^ n.factorization 2796203)) *
            (((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ)) ≤
            (4 / 3 : ℚ) * (26 / 25) * ((2796203 ^ 2 + 1 : ℚ) / (2796203 ^ 2 : ℚ)) *
            (((16 * 80 * 64 * 160 : ℕ) : ℚ) / ((13 * 73 * 61 * 157 : ℕ) : ℚ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_hi (by norm_num)) (by norm_num)
        norm_num at h1 hrat; linarith
    · -- Non-survivor: either overshoot 2 or undershoot 4096/2049!
      have hcond_f : (g1 == (4, 16, 13) && g2 == (4, 80, 73) && g3 == (6, 64, 61) && g4 == (5, 160, 157)) = false := by
        by_contra ht
        simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at ht
        exact hsurv ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
      rw [hcond_f] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with hover | hunder
      · -- Overshoot: 52*N ≥ 75*D => (4/3)*(26/25)*(N/D) ≥ 2!
        have hr_ge1 : (1 : ℚ) ≤ 1 + 1 / ((r : ℚ) ^ n.factorization r) := by
          have : (0 : ℚ) ≤ 1 / ((r : ℚ) ^ n.factorization r) :=
            div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
          linarith
        have hT_ge1 : (1 : ℚ) ≤ ∏ p ∈ T, ((p : ℚ) + 1) / p :=
          one_le_prod_rat fun p hp => by
            have : (0 : ℚ) < p := by exact_mod_cast (hP'_prop p (Finset.mem_sdiff.mp hp).1).1.pos
            exact (one_le_div this).mpr (by linarith)
        have hq_ov : (2 : ℚ) ≤ (4 / 3 : ℚ) * (26 / 25) *
            (((g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) : ℚ) / ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ)) := by
          have h1 : (75 * (g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ) ≤
              52 * (g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) := by exact_mod_cast hover
          rw [← mul_div_assoc, le_div_iff₀ hD_pos]; linarith
        have hge2 : (2 : ℚ) ≤ 2 * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) := by
          rw [← hrat]
          have hmul1 : (1 : ℚ) ≤ (1 + 1 / ((r : ℚ) ^ n.factorization r)) * (∏ p ∈ T, ((p : ℚ) + 1) / p) :=
            one_le_mul_of_one_le_of_one_le hr_ge1 hT_ge1
          have hposF : (0 : ℚ) ≤ (4 / 3 : ℚ) * (26 / 25) *
              (((g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) : ℚ) / ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ)) :=
            mul_nonneg (by norm_num) (div_nonneg hN_pos.le hD_pos.le)
          calc (2 : ℚ) ≤ (4 / 3 : ℚ) * (26 / 25) *
                (((g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) : ℚ) / ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ)) * 1 := by linarith
            _ ≤ (4 / 3 : ℚ) * (26 / 25) *
                (((g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) : ℚ) / ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ)) *
                ((1 + 1 / ((r : ℚ) ^ n.factorization r)) * (∏ p ∈ T, ((p : ℚ) + 1) / p)) :=
              mul_le_mul_of_nonneg_left hmul1 hposF
            _ = _ := by ring
        linarith
      · -- Undershoot: upper bound < 4096 / 2049!
        have hT_ub : ∏ p ∈ T, ((p : ℚ) + 1) / p ≤ (380 / 379 : ℚ) ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1)) :=
          hT_prod.trans (pow_le_pow_right₀ (by norm_num) hT_v2_le)
        have hq_un : (4 / 3 : ℚ) * (26 / 25) * (466490 / 466489) *
            ((((g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) : ℚ) / ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ)) *
              (380 / 379 : ℚ) ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1))) < 4096 / 2049 := by
          have h1 : ((4 * 26 * 466490 * (g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1) *
              380 ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1)) * 2049 : ℕ) : ℚ) <
              ((4096 * 3 * 25 * 466489 * (g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2) *
              379 ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1)) : ℕ) : ℚ) := by exact_mod_cast hunder
          push_cast at h1
          have hd379 : (0 : ℚ) < (379 : ℚ) ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1)) := pow_pos (by norm_num) _
          rw [div_pow]
          have hden1 : (0 : ℚ) < 3 * 25 * 466489 * ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ) *
              (379 : ℚ) ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1)) :=
            mul_pos (mul_pos (by norm_num) hD_pos) hd379
          have hrew : (4 / 3 : ℚ) * (26 / 25) * (466490 / 466489) *
              ((((g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) : ℚ) / ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ)) *
                ((380 : ℚ) ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1)) / (379 : ℚ) ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1)))) =
              (4 * 26 * 466490 * ((g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) : ℚ) *
                (380 : ℚ) ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1))) /
              (3 * 25 * 466489 * ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ) *
                (379 : ℚ) ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1))) := by ring
          rw [hrew, div_lt_div_iff₀ hden1 (by norm_num)]
          push_cast
          linarith
        have hlt_lhs : 2 * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) ≤
            (4 / 3 : ℚ) * (26 / 25) * (466490 / 466489) *
            ((((g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) : ℚ) / ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ)) *
              (380 / 379 : ℚ) ^ (20 - (g1.1 + g2.1 + g3.1 + g4.1))) := by
          rw [← hrat]
          have hnnT : (0 : ℚ) ≤ ∏ p ∈ T, ((p : ℚ) + 1) / p := Finset.prod_nonneg fun p hp =>
            div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _)
          have hnnr : (0 : ℚ) ≤ 1 + 1 / ((r : ℚ) ^ n.factorization r) :=
            add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _))
          have hnnND : (0 : ℚ) ≤ ((g1.2.1 * g2.2.1 * g3.2.1 * g4.2.1 : ℕ) : ℚ) /
              ((g1.2.2 * g2.2.2 * g3.2.2 * g4.2.2 : ℕ) : ℚ) := div_nonneg hN_pos.le hD_pos.le
          have hstep1 := mul_le_mul_of_nonneg_left hr_ub (by norm_num : (0 : ℚ) ≤ (4 / 3 : ℚ) * (26 / 25))
          have hstep2 := mul_le_mul_of_nonneg_left hT_ub hnnND
          exact mul_le_mul hstep1 hstep2 (mul_nonneg hnnND hnnT) (by norm_num)
        linarith
  · -- 4 ≤ e_5: linearized potential bound < 4096 / 2049!
    obtain ⟨k5, hk5⟩ := he5_even
    have he5_ge4 : 4 ≤ n.factorization 5 := by omega
    have h5le : (1 : ℚ) + 1 / ((5 : ℚ) ^ n.factorization 5) ≤ 626 / 625 := by
      have h625 : (625 : ℚ) ≤ (5 : ℚ) ^ n.factorization 5 := by
        exact_mod_cast le_trans (by decide : 625 ≤ 5 ^ 4) (Nat.pow_le_pow_right (by decide) he5_ge4)
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 625) h625]
    have hg1_lin : ((g1.2.1 : ℚ) / g1.2.2) ≤ (128 / 103 : ℚ) * (379 / 380) ^ 7 * (380 / 379) ^ g1.1 := by
      simp only [G1L, List.mem_cons, List.not_mem_nil, or_false] at hg1m
      rcases hg1m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hg2_lin : ((g2.2.1 : ℚ) / g2.2.2) ≤ (80 / 73 : ℚ) * (379 / 380) ^ 4 * (380 / 379) ^ g2.1 := by
      simp only [G2L, List.mem_cons, List.not_mem_nil, or_false] at hg2m
      rcases hg2m with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hg3_lin : ((g3.2.1 : ℚ) / g3.2.2) ≤ (64 / 61 : ℚ) * (379 / 380) ^ 6 * (380 / 379) ^ g3.1 := by
      simp only [G3L, List.mem_cons, List.not_mem_nil, or_false] at hg3m
      rcases hg3m with rfl | rfl | rfl <;> norm_num
    have hg4_lin : ((g4.2.1 : ℚ) / g4.2.2) ≤ (320 / 313 : ℚ) * (379 / 380) ^ 6 * (380 / 379) ^ g4.1 := by
      simp only [G4L, List.mem_cons, List.not_mem_nil, or_false] at hg4m
      rcases hg4m with rfl | rfl | rfl | rfl <;> norm_num
    have hP'_ub : ∏ p ∈ P', ((p : ℚ) + 1) / p ≤
        ((128 / 103 : ℚ) * (80 / 73) * (64 / 61) * (320 / 313)) := by
      rw [hP'_prod_eq]
      have hnn1 : (0 : ℚ) ≤ (g1.2.1 : ℚ) / g1.2.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnn2 : (0 : ℚ) ≤ (g2.2.1 : ℚ) / g2.2.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnn3 : (0 : ℚ) ≤ (g3.2.1 : ℚ) / g3.2.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnn4 : (0 : ℚ) ≤ (g4.2.1 : ℚ) / g4.2.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnnT : (0 : ℚ) ≤ ∏ p ∈ T, ((p : ℚ) + 1) / p := Finset.prod_nonneg fun p _ =>
        div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _)
      have hr1 : (0 : ℚ) ≤ (128 / 103 : ℚ) * (379 / 380) ^ 7 * (380 / 379) ^ g1.1 :=
        mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
      have hr2 : (0 : ℚ) ≤ (80 / 73 : ℚ) * (379 / 380) ^ 4 * (380 / 379) ^ g2.1 :=
        mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
      have hr3 : (0 : ℚ) ≤ (64 / 61 : ℚ) * (379 / 380) ^ 6 * (380 / 379) ^ g3.1 :=
        mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
      have hr4 : (0 : ℚ) ≤ (320 / 313 : ℚ) * (379 / 380) ^ 6 * (380 / 379) ^ g4.1 :=
        mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
      have hc12 := mul_le_mul hg1_lin hg2_lin hnn2 hr1
      have hc123 := mul_le_mul hc12 hg3_lin hnn3 (mul_nonneg hr1 hr2)
      have hc1234 := mul_le_mul hc123 hg4_lin hnn4 (mul_nonneg (mul_nonneg hr1 hr2) hr3)
      have hcomb := mul_le_mul hc1234 hT_prod hnnT (mul_nonneg (mul_nonneg (mul_nonneg hr1 hr2) hr3) hr4)
      have hpow_tot : (380 / 379 : ℚ) ^ g1.1 * (380 / 379) ^ g2.1 * (380 / 379) ^ g3.1 *
          (380 / 379) ^ g4.1 * (380 / 379) ^ (∑ p ∈ T, (p + 1).factorization 2) ≤ (380 / 379 : ℚ) ^ 20 := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hrew : ((128 / 103 : ℚ) * (379 / 380) ^ 7 * (380 / 379) ^ g1.1) *
          ((80 / 73 : ℚ) * (379 / 380) ^ 4 * (380 / 379) ^ g2.1) *
          ((64 / 61 : ℚ) * (379 / 380) ^ 6 * (380 / 379) ^ g3.1) *
          ((320 / 313 : ℚ) * (379 / 380) ^ 6 * (380 / 379) ^ g4.1) *
          ((380 / 379 : ℚ) ^ (∑ p ∈ T, (p + 1).factorization 2)) =
          ((128 / 103 : ℚ) * (80 / 73) * (64 / 61) * (320 / 313)) * ((379 / 380) ^ 23 *
          ((380 / 379) ^ g1.1 * (380 / 379) ^ g2.1 * (380 / 379) ^ g3.1 *
            (380 / 379) ^ g4.1 * (380 / 379) ^ (∑ p ∈ T, (p + 1).factorization 2))) := by ring
      have hle1 : (379 / 380 : ℚ) ^ 23 *
          ((380 / 379) ^ g1.1 * (380 / 379) ^ g2.1 * (380 / 379) ^ g3.1 *
            (380 / 379) ^ g4.1 * (380 / 379) ^ (∑ p ∈ T, (p + 1).factorization 2)) ≤ 1 := by
        calc _ ≤ (379 / 380 : ℚ) ^ 23 * (380 / 379 : ℚ) ^ 20 :=
              mul_le_mul_of_nonneg_left hpow_tot (by norm_num)
          _ ≤ 1 := by norm_num
      rw [hrew] at hcomb
      have hstep := mul_le_mul_of_nonneg_left hle1
        (by norm_num : (0 : ℚ) ≤ (128 / 103 : ℚ) * (80 / 73) * (64 / 61) * (320 / 313))
      linarith
    have hnn5 : (0 : ℚ) ≤ 1 + 1 / ((5 : ℚ) ^ n.factorization 5) :=
      add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg (by norm_num) _))
    have hnnr : (0 : ℚ) ≤ 1 + 1 / ((r : ℚ) ^ n.factorization r) :=
      add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _))
    have hnnP' : (0 : ℚ) ≤ ∏ p ∈ P', ((p : ℚ) + 1) / p := Finset.prod_nonneg fun p _ =>
      div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _)
    have h45 := mul_le_mul_of_nonneg_left h5le (by norm_num : (0 : ℚ) ≤ 4 / 3)
    have h45r := mul_le_mul h45 hr_ub hnnr (by norm_num)
    have htot := mul_le_mul h45r hP'_ub hnnP' (by norm_num)
    rw [hrat] at htot
    norm_num at htot htarget_ge; linarith

theorem main_proof :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2.H1 := by
  intro n r hn hS hsimple ha6 h3 hr_ne5
  set a := padicValNat 2 n
  have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
  have hno5 : ¬ 5 ∣ 2 ^ a + 1 := five_not_seed (by omega)
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have ha3 : a % 3 = 2 := by omega
  obtain ⟨p, hp, hpa, hp3⟩ := exists_prime_mod3 a ha3
  obtain ⟨r0, hr0S, hr03, hr0dvd, hr0ord⟩ :=
    primitiveWitness hn hS hsimple ha_odd hp hp3 (k := 0) (by simpa using hpa)
  have hr0_eq : r0 = r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr0S
    rcases hr0S with rfl | rfl
    · exact absurd hr0dvd hno5
    · rfl
  rw [hr0_eq] at hr03 hr0dvd hr0ord
  have hr_ord : orderOf (-2 : ZMod r) = p := by simpa using hr0ord
  have hr_info := (hS r).mp (by simp)
  have hrp : r.Prime := hr_info.1
  have hr2 : r ≠ 2 := hr_info.2.1
  have hno_psq : ¬ p ^ 2 ∣ a := by
    intro hpsq
    obtain ⟨r2, hr2S, _, hr2dvd, hr2ord⟩ :=
      primitiveWitness hn hS hsimple ha_odd hp hp3 (k := 1) hpsq
    have hr2_eq : r2 = r := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr2S
      rcases hr2S with rfl | rfl
      · exact absurd hr2dvd hno5
      · rfl
    rw [hr2_eq, hr_ord] at hr2ord
    have hp2 : 2 ≤ p := hp.two_le
    rw [show (1 + 1 : ℕ) = 2 by rfl, sq] at hr2ord
    nlinarith
  obtain ⟨u, hu_eq⟩ := hpa
  have hu_mod3 : ∀ t : ℕ, t.Prime → t ∣ u → t % 3 = 1 := by
    intro t ht htu
    have hta : t ∣ a := htu.trans ⟨p, by rw [hu_eq, mul_comm]⟩
    have htne3 : t ≠ 3 := by rintro rfl; obtain ⟨k, hk⟩ := hta; omega
    have htne2 : t ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hta; omega
    have ht_not2 : t % 3 ≠ 2 := by
      intro ht3
      obtain ⟨rt, hrtS, _, hrtdvd, hrtord⟩ :=
        primitiveWitness hn hS hsimple ha_odd ht ht3 (k := 0) (by simpa using hta)
      have hrt_eq : rt = r := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrtS
        rcases hrtS with rfl | rfl
        · exact absurd hrtdvd hno5
        · rfl
      rw [hrt_eq, hr_ord] at hrtord
      have htp : t = p := by simpa using hrtord.symm
      subst htp
      obtain ⟨k, hk⟩ := htu
      exact hno_psq ⟨k, by rw [hu_eq, hk]; ring⟩
    have ht0 : t % 3 ≠ 0 := fun h0 =>
      htne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  -- Chasing helpers
  have dvd_pow_eq_r : ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2 ^ a + 1 → t = r := by
    intro t ht ht3 htd
    have ht2 : t ≠ 2 := by
      rintro rfl
      have := dvd_pow_self 2 (by omega : a ≠ 0)
      have := (Nat.dvd_add_right this).mp htd; omega
    have htn : t ∣ n := dvd_of_dvd_two_mul (cop2 ht ht2)
      (dvd_two_mul_of_src hn h2mem (by rwa [fact2_eq, add_comm]))
    have htmem : t ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨ht, htn, hn0⟩
    have htpos := fact_pos htmem
    have htne1 : n.factorization t ≠ 1 := fun h1 => hsimple t htmem ht2 h1 ht3
    have htS : t ∈ ({5, r} : Finset ℕ) :=
      (hS t).mpr ⟨ht, ht2, (ht.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at htS
    rcases htS with rfl | rfl
    · exact absurd htd hno5
    · rfl
  have mod3_dvd_pow_r_dvd : ∀ m : ℕ, m % 3 = 2 → ¬ 5 ∣ m → m ∣ 2 ^ a + 1 → r ∣ m := by
    intro m hm3 hm5 hmd
    obtain ⟨t, ht, htm, ht3⟩ := exists_prime_mod3 m hm3
    exact (dvd_pow_eq_r t ht ht3 (htm.trans hmd)) ▸ htm
  have chase_simple_of_dvd_2n : ∀ q m : ℕ, q.Prime → q % 3 = 1 → q ∣ 2 * n →
      m ∣ q + 1 → m % 2 = 1 → m % 3 = 2 → ¬ 5 ∣ m → r ∣ m := by
    intro q m hq hq1 hq2n hm hm2 hm3 hm5
    have hq2 : q ≠ 2 := by omega
    have hqn : q ∣ n := dvd_of_dvd_two_mul (cop2 hq hq2) hq2n
    have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
    have hqpos := fact_pos hqmem
    have hq_notS : q ∉ ({5, r} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by omega, by omega⟩
    have hqfac1 : n.factorization q = 1 := by
      by_contra hne1
      exact hq_notS ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
    have hqsucc : q + 1 ∣ 2 * n :=
      dvd_two_mul_of_src hn hqmem (by rw [hqfac1, pow_one, add_comm])
    obtain ⟨w, hw, hwm, hw3⟩ := exists_prime_mod3 m hm3
    have hw2 : w ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hwm; omega
    have hwn : w ∣ n := dvd_of_dvd_two_mul (cop2 hw hw2) ((hwm.trans hm).trans hqsucc)
    have hwmem : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hw, hwn, hn0⟩
    have hwpos := fact_pos hwmem
    have hwne1 : n.factorization w ≠ 1 := fun h1 => hsimple w hwmem hw2 h1 hw3
    have hwS : w ∈ ({5, r} : Finset ℕ) :=
      (hS w).mpr ⟨hw, hw2, (hw.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
    rcases hwS with rfl | rfl
    · exact absurd hwm hm5
    · exact hwm
  have chase_simple : ∀ q m : ℕ, q.Prime → q % 3 = 1 → q ∣ 2 ^ a + 1 →
      m ∣ q + 1 → m % 2 = 1 → m % 3 = 2 → ¬ 5 ∣ m → r ∣ m := fun q m hq hq1 hqd hm hm2 hm3 hm5 =>
    chase_simple_of_dvd_2n q m hq hq1
      (dvd_two_mul_of_src hn h2mem (by rwa [fact2_eq, add_comm])) hm hm2 hm3 hm5
  -- Prove the d - 2 congruence!
  have hd_sub2 : ∀ d q : ℕ, d ∣ a → 7 ≤ d → d % 6 = 1 → q.Prime → 2 ^ d + 1 = 3 * q → p ∣ d - 2 := by
    intro d q hda hd7 hd6 hqp h2d
    have h2_mod9 : ∀ k : ℕ, 2 ^ (6 * k) % 9 = 1 := fun k => by
      have h6 : 2 ^ 6 ≡ 1 [MOD 9] := by decide
      have hk := h6.pow k
      rw [← pow_mul, one_pow] at hk
      exact hk
    have hq1 : q % 3 = 1 := by
      have h1 : 2 ^ d % 9 = 2 := by
        have hdeq : d = 6 * (d / 6) + 1 := by omega
        rw [hdeq, pow_add, pow_one, Nat.mul_mod, h2_mod9 (d / 6)]
      omega
    have hqdvd : q ∣ 2 ^ a + 1 := dvd_trans ⟨3, by linarith⟩ (dvd_two_pow_of_odd_dvd ha_odd hda)
    have hdm2_odd : Odd (d - 2) := Nat.odd_iff.mpr (by omega)
    have hdm2_mod9 : 2 ^ (d - 2) % 9 = 5 := by
      have hdeq : d - 2 = 6 * ((d - 2) / 6) + 5 := by omega
      rw [hdeq, pow_add, Nat.mul_mod, h2_mod9 ((d - 2) / 6)]; decide
    set m := (2 ^ (d - 2) + 1) / 3
    have hm_eq : 3 * m = 2 ^ (d - 2) + 1 := by omega
    have hm2 : m % 2 = 1 := by
      have h2e : 2 ^ (d - 2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      omega
    have hm3 : m % 3 = 2 := by omega
    have hm5 : ¬ 5 ∣ m := fun h5 => five_not_seed (a := d - 2) (by omega)
      (h5.trans ⟨3, by linarith⟩)
    have hmq : m ∣ q + 1 := by
      have h2d_eq : 2 ^ d = 4 * 2 ^ (d - 2) := by
        conv_lhs => rw [show d = (d - 2) + 2 by omega]
        rw [pow_add]; ring
      exact ⟨4, by omega⟩
    have hrm : r ∣ m := chase_simple q m hqp hq1 hqdvd hmq hm2 hm3 hm5
    have hrdvd : r ∣ 2 ^ (d - 2) + 1 := hrm.trans ⟨3, by linarith⟩
    have : Fact r.Prime := ⟨hrp⟩
    have hpow1 : (-2 : ZMod r) ^ (d - 2) = 1 := by
      rw [hdm2_odd.neg_pow]
      have hz := (ZMod.natCast_eq_zero_iff (2 ^ (d - 2) + 1) r).mpr hrdvd
      push_cast at hz
      linear_combination -hz
    rw [← hr_ord]
    exact orderOf_dvd_of_pow_eq_one hpow1
  -- Conjunct 1: ∃ q prime | a with 101 ≤ q!
  have hlarge_q : ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ 101 ≤ q := by
    by_contra hnone
    push Not at hnone
    have hlt101 : ∀ q : ℕ, q.Prime → q ∣ a → q < 101 := hnone
    have hp_lt101 : p < 101 := hlt101 p hp ⟨u, hu_eq⟩
    have hp_odd : p % 2 = 1 := by
      have : p ≠ 2 := by rintro rfl; omega
      exact Nat.odd_iff.mp (hp.odd_of_ne_two this)
    have hp_cases : p = 5 ∨ p = 11 ∨ p = 17 ∨ p = 23 ∨ p = 29 ∨ p = 41 ∨ p = 47 ∨ p = 53 ∨
        p = 59 ∨ p = 71 ∨ p = 83 ∨ p = 89 := by
      interval_cases p <;> first | exact absurd hp (by decide) | omega
    have h2p_dvd : 2 ^ p + 1 ∣ 2 ^ a + 1 := dvd_two_pow_of_odd_dvd ha_odd ⟨u, hu_eq⟩
    have hpr_four : (p = 5 ∧ r = 11) ∨ (p = 11 ∧ r = 683) ∨
        (p = 17 ∧ r = 43691) ∨ (p = 23 ∧ r = 2796203) := by
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, (dvd_pow_eq_r 11 p_11 (by decide)
          ((by decide : 11 ∣ 2 ^ 5 + 1).trans h2p_dvd)).symm⟩
      · exact Or.inr (Or.inl ⟨rfl, (dvd_pow_eq_r 683 p_683 (by decide)
          ((by decide : 683 ∣ 2 ^ 11 + 1).trans h2p_dvd)).symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, (dvd_pow_eq_r 43691 p_43691 (by decide)
          ((by decide : 43691 ∣ 2 ^ 17 + 1).trans h2p_dvd)).symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, (dvd_pow_eq_r 2796203 p_2796203 (by decide)
          ((by decide : 2796203 ∣ 2 ^ 23 + 1).trans h2p_dvd)).symm⟩))
      · have hr59 : r = 59 := (dvd_pow_eq_r 59 p_59 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)).symm
        have hdvd := chase_simple 3033169 303317 p_3033169 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
          (by decide) (by decide) (by decide) (by decide)
        rw [hr59] at hdvd; exact absurd hdvd (by decide)
      · have hr83 : r = 83 := (dvd_pow_eq_r 83 p_83 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)).symm
        have hdvd := chase_simple 8831418697 23 p_8831418697 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
          (by decide) (by decide) (by decide) (by decide)
        rw [hr83] at hdvd; exact absurd hdvd (by decide)
      · have hdvd := chase_simple 283 71 p_283 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
          (by decide) (by decide) (by decide) (by decide)
        have hr71 : r = 71 := (Nat.prime_dvd_prime_iff_eq hrp p_71).mp hdvd
        rw [hr71] at hr_ord
        have hbad : (-2 : ZMod 71) ^ 47 = 1 := by rw [← hr_ord]; exact pow_orderOf_eq_one _
        exact absurd hbad (by decide)
      · have hr107 : r = 107 := (dvd_pow_eq_r 107 p_107 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)).symm
        have hdvd := chase_simple 28059810762433 11 p_28059810762433 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
          (by decide) (by decide) (by decide) (by decide)
        rw [hr107] at hdvd; exact absurd hdvd (by decide)
      · have hdvd := chase_simple 37171 9293 p_37171 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
          (by decide) (by decide) (by decide) (by decide)
        have hr9293 : r = 9293 := (Nat.prime_dvd_prime_iff_eq hrp p_9293).mp hdvd
        rw [hr9293] at hr_ord
        have hbad : (-2 : ZMod 9293) ^ 59 = 1 := by rw [← hr_ord]; exact pow_orderOf_eq_one _
        have hpow : ((2 : ℕ) : ZMod 9293) ^ 59 = -1 := by
          have hodd59 : Odd 59 := by decide
          rw [hodd59.neg_pow] at hbad
          have h2 : ((2 : ℕ) : ZMod 9293) = (2 : ZMod 9293) := by norm_num
          rw [h2]; linear_combination -hbad
        rw [← powMod_eq_zmod 2 59 9293 (by decide)] at hpow
        have hval : powMod 2 59 9293 = 7255 := by decide +kernel
        rw [hval] at hpow; exact absurd hpow (by decide)
      · -- p = 71: r ∣ 13952598148481 and r ∣ 14102411, coprime!
        have hd1 := mod3_dvd_pow_r_dvd 13952598148481 (by decide) (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
        have hd2 := chase_simple 56409643 14102411 p_56409643 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
          (by decide) (by decide) (by decide) (by decide)
        have hgcd := Nat.dvd_gcd hd1 hd2
        rw [show Nat.gcd 13952598148481 14102411 = 1 by decide] at hgcd
        exact (hrp.not_dvd_one hgcd).elim
      · -- p = 83: 1163 = r = 2657!
        have h1 := dvd_pow_eq_r 1163 p_1163 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
        have h2 := dvd_pow_eq_r 2657 p_2657 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
        omega
      · -- p = 89: r = 179, 2459 ∣ 62020897 + 1 => 179 ∣ 2459!
        have hr179 : r = 179 := (dvd_pow_eq_r 179 p_179 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)).symm
        have hdvd := chase_simple 62020897 2459 p_62020897 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2p_dvd)
          (by decide) (by decide) (by decide) (by decide)
        rw [hr179] at hdvd; exact absurd hdvd (by decide)
    -- Prove u = 1 by ruling out all d < 101 with d % 6 = 1!
    have hu1 : u = 1 := by
      by_contra hu_ne1
      obtain ⟨d, hd, hdu⟩ := Nat.exists_prime_and_dvd hu_ne1
      have hda : d ∣ a := hdu.trans ⟨p, by rw [hu_eq, mul_comm]⟩
      have hd_lt101 : d < 101 := hlt101 d hd hda
      have hd3 : d % 3 = 1 := hu_mod3 d hd hdu
      have hd_odd : d % 2 = 1 := by
        have : d ≠ 2 := by rintro rfl; omega
        exact Nat.odd_iff.mp (hd.odd_of_ne_two this)
      have hd_cases : d = 7 ∨ d = 13 ∨ d = 19 ∨ d = 31 ∨ d = 37 ∨ d = 43 ∨
          d = 61 ∨ d = 67 ∨ d = 73 ∨ d = 79 ∨ d = 97 := by
        interval_cases d <;> first | exact absurd hd (by decide) | omega
      have h2d_dvd : 2 ^ d + 1 ∣ 2 ^ a + 1 := dvd_two_pow_of_odd_dvd ha_odd hda
      have hpd_dvd : p * d ∣ a := by
        obtain ⟨k, hk⟩ := hdu; exact ⟨k, by rw [hu_eq, hk]; ring⟩
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hr11 : r = 11 := (Nat.prime_dvd_prime_iff_eq hrp p_11).mp
          (chase_simple 43 11 p_43 (by decide) ((by decide : 43 ∣ 2 ^ 7 + 1).trans h2d_dvd)
            (by decide) (by decide) (by decide) (by decide))
        have hp5 : p = 5 := by
          rcases hpr_four with ⟨hp5, _⟩ | ⟨_, hr'⟩ | ⟨_, hr'⟩ | ⟨_, hr'⟩
          · exact hp5
          all_goals omega
        rw [hp5] at hpd_dvd
        have h281 := dvd_pow_eq_r 281 p_281 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans
            (dvd_two_pow_of_odd_dvd ha_odd hpd_dvd))
        omega
      · have hr683 : r = 683 := (Nat.prime_dvd_prime_iff_eq hrp p_683).mp
          (chase_simple 2731 683 p_2731 (by decide) ((by decide : 2731 ∣ 2 ^ 13 + 1).trans h2d_dvd)
            (by decide) (by decide) (by decide) (by decide))
        have hp11 : p = 11 := by
          rcases hpr_four with ⟨_, hr'⟩ | ⟨hp11, _⟩ | ⟨_, hr'⟩ | ⟨_, hr'⟩
          · omega
          · exact hp11
          all_goals omega
        rw [hp11] at hpd_dvd
        have h2003 := dvd_pow_eq_r 2003 p_2003 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans
            (dvd_two_pow_of_odd_dvd ha_odd hpd_dvd))
        omega
      · have hr43691 : r = 43691 := (Nat.prime_dvd_prime_iff_eq hrp p_43691).mp
          (chase_simple 174763 43691 p_174763 (by decide)
            ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2d_dvd)
            (by decide) (by decide) (by decide) (by decide))
        have hp17 : p = 17 := by
          rcases hpr_four with ⟨_, hr'⟩ | ⟨_, hr'⟩ | ⟨hp17, _⟩ | ⟨_, hr'⟩
          · omega
          · omega
          · exact hp17
          · omega
        rw [hp17] at hpd_dvd
        have hM := mod3_dvd_pow_r_dvd 17795830908608814443 (by decide) (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans
            (dvd_two_pow_of_odd_dvd ha_odd hpd_dvd))
        rw [hr43691] at hM; exact absurd hM (by decide)
      · have hdvd := chase_simple 715827883 59 p_715827883 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2d_dvd)
          (by decide) (by decide) (by decide) (by decide)
        rcases hpr_four with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hdvd (by decide)
      · have hdvd := chase_simple 25781083 920753 p_25781083 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2d_dvd)
          (by decide) (by decide) (by decide) (by decide)
        rcases hpr_four with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hdvd (by decide)
      · have hdvd := chase_simple 2932031007403 83 p_2932031007403 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2d_dvd)
          (by decide) (by decide) (by decide) (by decide)
        rcases hpr_four with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hdvd (by decide)
      · -- d = 61: p ∣ 61 - 2 = 59!
        have hp59 := hd_sub2 61 768614336404564651 hda (by decide) (by decide) p_768614336404564651 (by decide +kernel)
        rcases hpr_four with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd hp59 (by decide)
      · -- d = 67: 6713103182899 ∣ 2^67 + 1 => r ∣ 521!
        have hdvd := chase_simple 6713103182899 521 p_6713103182899 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2d_dvd)
          (by decide) (by decide) (by decide) (by decide)
        rcases hpr_four with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hdvd (by decide)
      · -- d = 73: 1795918038741070627 ∣ 2^73 + 1 => r ∣ 448979509685267657!
        have hdvd := chase_simple 1795918038741070627 448979509685267657 p_1795918038741070627 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2d_dvd)
          (by decide +kernel) (by decide) (by decide) (by decide)
        rcases hpr_four with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hdvd (by decide)
      · -- d = 79: p ∣ 77 => p = 11, r = 683; yet 43 ∣ q79 + 1 ∣ 2*n => r ∣ 11!
        have hp77 := hd_sub2 79 201487636602438195784363 hda (by decide) (by decide)
          p_201487636602438195784363 (by decide +kernel)
        have hr683 : r = 683 := by
          rcases hpr_four with ⟨rfl, _⟩ | ⟨_, hr'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd hp77 (by decide)
          · exact hr'
          · exact absurd hp77 (by decide)
          · exact absurd hp77 (by decide)
        have hq79_dvd : 201487636602438195784363 ∣ 2 ^ a + 1 :=
          dvd_trans ⟨3, by decide +kernel⟩ h2d_dvd
        have hq79_n : 201487636602438195784363 ∣ n := dvd_of_dvd_two_mul
          (cop2 p_201487636602438195784363 (by decide))
          (dvd_two_mul_of_src hn h2mem (by rw [fact2_eq, add_comm]; exact hq79_dvd))
        have hq79_mem : 201487636602438195784363 ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨p_201487636602438195784363, hq79_n, hn0⟩
        have hq79_fac1 : n.factorization 201487636602438195784363 = 1 := by
          have hpos := fact_pos hq79_mem
          by_contra hne1
          have hm := (hS 201487636602438195784363).mpr
            ⟨p_201487636602438195784363, by decide,
              (p_201487636602438195784363.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h <;> omega
        have h43_2n : 43 ∣ 2 * n := (by decide +kernel : 43 ∣ 201487636602438195784363 + 1).trans
          (dvd_two_mul_of_src hn hq79_mem (by rw [hq79_fac1, pow_one, add_comm]))
        have hr11 := chase_simple_of_dvd_2n 43 11 p_43 (by decide) h43_2n (by decide) (by decide) (by decide) (by decide)
        rw [hr683] at hr11; exact absurd hr11 (by decide)
      · -- d = 97: 971 = r = 1553!
        have h1 := dvd_pow_eq_r 971 p_971 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2d_dvd)
        have h2 := dvd_pow_eq_r 1553 p_1553 (by decide)
          ((dvd_two_pow_add_one_of_powMod (by decide) (by decide) (by decide +kernel)).trans h2d_dvd)
        omega
    rw [hu1, mul_one] at hu_eq
    have hfour : (a = 5 ∧ r = 11) ∨ (a = 11 ∧ r = 683) ∨
        (a = 17 ∧ r = 43691) ∨ (a = 23 ∧ r = 2796203) := by
      rw [hu_eq]; exact hpr_four
    exact no_small_four hn hS hsimple h3 hfour
  exact ⟨hlarge_q, ⟨p, u, hp, hp3, hu_eq, hr03, hr_ord, hu_mod3, hd_sub2⟩⟩

end ProofR1H2R3H3R2H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R2.H1 :=
  ProofR1H2R3H3R2H1.main_proof
