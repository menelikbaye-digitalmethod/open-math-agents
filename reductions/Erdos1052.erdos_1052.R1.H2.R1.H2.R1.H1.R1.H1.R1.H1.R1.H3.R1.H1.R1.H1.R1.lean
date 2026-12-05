import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1
Credit: @trevorm7

Unconditionally advances the F7 reverse cross-supply branch (`f % (P - 1) = (P - 1) / 2`,
`59932673 ∈ S`):
1. Proves `169093633 ∣ Q ^ ((P - 1) / 2) + 1 ∣ n` via a Lucas primality certificate and
   forces `169093633 ∈ S ∨ 84546817 ∈ S` by eliminating `{6301, 6709} ⊆ S` with the
   `2101 / 2097` admissibility bound.
2. Deduces `4 ≤ S.card` and tightens the global repeater floor from `2626 ≤ z` to `3676 ≤ z`.
3. For `k := n.factorization 59932673`, proves `Even k`, `k % 4 ≠ 2` (`13 ∣ Z^2 + 1`),
   `k % 16 ≠ 8` (`17 ∣ Z^8 + 1`), `k % 128 ≠ 64` (`2689 ∣ Z^64 + 1` violates the `3676` floor),
   and `k % 256 ≠ 128` (`769 ∣ Z^128 + 1`).
4. Splits `4 ∣ k` cleanly into three strictly stronger branches:
   - `H1`: `k % 8 = 4`, forcing `6450963654976918500832014827521 ∈ S`, `5 ≤ S.card`, `4201 ≤ z`;
   - `H2`: `k % 32 = 16`, forcing `463297 ∈ S ∧ 1013249 ∈ S`, `6 ≤ S.card`, `4727 ≤ z`;
   - `H3`: `32 ∣ k` with `k % 128 ≠ 64 ∧ k % 256 ≠ 128`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

private lemma prime_of_lucas {p b : ℕ} {factors : List (ℕ × ℕ)}
    (hfac : p - 1 = (factors.map (fun x => x.1 ^ x.2)).prod)
    (hpow : (b : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ q ∈ factors, q.1.Prime ∧ (b : ZMod p) ^ ((p - 1) / q.1) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (b : ZMod p) hpow (fun q hq hqd => ?_)
  rw [hfac] at hqd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hyPrime, hyPow⟩ := hproper y hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hyPrime).mp (hq.dvd_of_dvd_pow hqx)
  exact hyPow

private lemma prime_169093633 : Nat.Prime 169093633 := by
  refine prime_of_lucas (b := 5) (factors := [(2, 9), (3, 1), (283, 1), (389, 1)])
    (by norm_num) ?_ ?_
  · rw [show (169093633 : ℕ) - 1 = 169093632 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 169093633) ^ ((169093633 - 1) / 2 : ℕ) =
          ((169093632 : ℕ) : ZMod 169093633) := by
        rw [show ((169093633 : ℕ) - 1) / 2 = 84546816 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 169093633) ^ ((169093633 - 1) / 3 : ℕ) =
          ((11237556 : ℕ) : ZMod 169093633) := by
        rw [show ((169093633 : ℕ) - 1) / 3 = 56364544 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 169093633) ^ ((169093633 - 1) / 283 : ℕ) =
          ((118238936 : ℕ) : ZMod 169093633) := by
        rw [show ((169093633 : ℕ) - 1) / 283 = 597504 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 169093633) ^ ((169093633 - 1) / 389 : ℕ) =
          ((125459073 : ℕ) : ZMod 169093633) := by
        rw [show ((169093633 : ℕ) - 1) / 389 = 434688 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private lemma prime_84546817 : Nat.Prime 84546817 := by
  refine prime_of_lucas (b := 7) (factors := [(2, 8), (3, 1), (283, 1), (389, 1)])
    (by norm_num) ?_ ?_
  · rw [show (84546817 : ℕ) - 1 = 84546816 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 84546817) ^ ((84546817 - 1) / 2 : ℕ) =
          ((84546816 : ℕ) : ZMod 84546817) := by
        rw [show ((84546817 : ℕ) - 1) / 2 = 42273408 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 84546817) ^ ((84546817 - 1) / 3 : ℕ) =
          ((58262330 : ℕ) : ZMod 84546817) := by
        rw [show ((84546817 : ℕ) - 1) / 3 = 28182272 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 84546817) ^ ((84546817 - 1) / 283 : ℕ) =
          ((7932902 : ℕ) : ZMod 84546817) := by
        rw [show ((84546817 : ℕ) - 1) / 283 = 298752 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 84546817) ^ ((84546817 - 1) / 389 : ℕ) =
          ((44696168 : ℕ) : ZMod 84546817) := by
        rw [show ((84546817 : ℕ) - 1) / 389 = 217344 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private lemma prime_463297 : Nat.Prime 463297 := by
  refine prime_of_lucas (b := 5) (factors := [(2, 6), (3, 1), (19, 1), (127, 1)])
    (by norm_num) ?_ ?_
  · rw [show (463297 : ℕ) - 1 = 463296 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 463297) ^ ((463297 - 1) / 2 : ℕ) =
          ((463296 : ℕ) : ZMod 463297) := by
        rw [show ((463297 : ℕ) - 1) / 2 = 231648 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 463297) ^ ((463297 - 1) / 3 : ℕ) =
          ((54465 : ℕ) : ZMod 463297) := by
        rw [show ((463297 : ℕ) - 1) / 3 = 154432 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 463297) ^ ((463297 - 1) / 19 : ℕ) =
          ((262707 : ℕ) : ZMod 463297) := by
        rw [show ((463297 : ℕ) - 1) / 19 = 24384 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 463297) ^ ((463297 - 1) / 127 : ℕ) =
          ((370210 : ℕ) : ZMod 463297) := by
        rw [show ((463297 : ℕ) - 1) / 127 = 3648 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private lemma prime_1013249 : Nat.Prime 1013249 := by
  refine prime_of_lucas (b := 3) (factors := [(2, 9), (1979, 1)])
    (by norm_num) ?_ ?_
  · rw [show (1013249 : ℕ) - 1 = 1013248 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((3 : ℕ) : ZMod 1013249) ^ ((1013249 - 1) / 2 : ℕ) =
          ((1013248 : ℕ) : ZMod 1013249) := by
        rw [show ((1013249 : ℕ) - 1) / 2 = 506624 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((3 : ℕ) : ZMod 1013249) ^ ((1013249 - 1) / 1979 : ℕ) =
          ((244018 : ℕ) : ZMod 1013249) := by
        rw [show ((1013249 : ℕ) - 1) / 1979 = 512 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private lemma prime_6450963654976918500832014827521 :
    Nat.Prime 6450963654976918500832014827521 := by
  refine prime_of_lucas (b := 7)
    (factors := [(2, 16), (3, 2), (5, 1), (13, 1), (31, 1), (37, 1), (59, 1),
      (149, 1), (257, 1), (8669, 1), (83233, 1), (89989, 1)])
    (by norm_num) ?_ ?_
  · rw [show (6450963654976918500832014827521 : ℕ) - 1 = 6450963654976918500832014827520 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 2 : ℕ) =
          ((6450963654976918500832014827520 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 2 =
          3225481827488459250416007413760 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 3 : ℕ) =
          ((2288720266115118594844647112765 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 3 =
          2150321218325639500277338275840 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 5 : ℕ) =
          ((517422685820308821846043673010 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 5 =
          1290192730995383700166402965504 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 13 : ℕ) =
          ((3576830219302954820278426116952 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 13 =
          496227973459762961602462679040 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 31 : ℕ) =
          ((3041065496065862086703772335923 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 31 =
          208095601773448983897806929920 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 37 : ℕ) =
          ((2653461578703384320802984161709 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 37 =
          174350369053430229752216616960 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 59 : ℕ) =
          ((2793950126855993227016816595003 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 59 =
          109338367033507093234440929280 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 149 : ℕ) =
          ((3425271949031525583414621940762 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 149 =
          43295058087093412757261844480 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 257 : ℕ) =
          ((1705430871468281288742076014555 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 257 =
          25101025894851822960435855360 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 8669 : ℕ) =
          ((5372752758999304532473651259896 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 8669 =
          744141614370390875629486080 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 83233 : ℕ) =
          ((1641898598099767119449380103484 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 83233 =
          77504879734923870349885440 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 6450963654976918500832014827521) ^
          ((6450963654976918500832014827521 - 1) / 89989 : ℕ) =
          ((5516934548712733173752270471004 : ℕ) : ZMod 6450963654976918500832014827521) := by
        rw [show ((6450963654976918500832014827521 : ℕ) - 1) / 89989 =
          71686135582981458854215680 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private lemma coprime_two_of_mod {m : ℕ} (h : m % 2 = 1) : m.Coprime 2 :=
  Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h)

private lemma not_dvd_of_small {n q : ℕ}
    (hsmall : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (hq : q.Prime) (hqlt : q < 2100)
    (hnot : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)) :
    ¬ q ∣ n :=
  fun hd => hnot (hsmall q hq hd hqlt)

private lemma floor_ge_of_card {c k z b : ℕ}
    (hck : c ≤ k) (hfl : 2101 * k + 6299 ≤ 4 * z) (hb : 4 * b ≤ 2101 * c + 6299 + 3) :
    b ≤ z := by
  omega

private lemma dvd_32_of_excluded {k : ℕ}
    (hEven : Even k) (h4 : k % 4 ≠ 2) (h8 : k % 8 ≠ 4) (h16 : k % 16 ≠ 8) (h32 : k % 32 ≠ 16) :
    32 ∣ k := by
  obtain ⟨m, rfl⟩ := hEven
  omega

private lemma mem_S_of_forbidden_succ {n r d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n)
    (hd2 : d.Coprime 2) (hdr : d ∣ r + 1) (hdn : ¬ d ∣ n) : r ∈ S := by
  have hpos := hr.factorization_pos_of_dvd hn.2.ne' hrn
  have hne1 : n.factorization r ≠ 1 := by
    intro he
    exact hdn (component_divisor hn hr hrn hd2 (by simpa [he] using hdr))
  exact (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

private lemma succ_dvd_of_not_mem_S {n r d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrS : r ∉ S)
    (hd2 : d.Coprime 2) (hdr : d ∣ r + 1) : d ∣ n := by
  have hpos := hr.factorization_pos_of_dvd hn.2.ne' hrn
  have hlt : n.factorization r < 2 := by
    by_contra! hge
    exact hrS ((hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr hge⟩)
  have he : n.factorization r = 1 := by omega
  exact component_divisor hn hr hrn hd2 (by simpa [he] using hdr)

private lemma floor_of_adm {S : Finset ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) :
    2101 * S.card + 6299 ≤ 4 * z := by
  have hloz : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
  have hdenz : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
  have hposz : 0 ≤ (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by positivity
  have hrest : (1 : ℚ) ≤ ∏ w ∈ S.erase z, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) := by
    refine Finset.one_le_prod fun w hw => ?_
    have hlo : (S.card : ℚ) + 3 ≤ (w : ℚ) := by
      exact_mod_cast (hadm w (Finset.mem_of_mem_erase hw)).2
    have hden : 0 < (w : ℚ) - 2 - (S.card : ℚ) := by linarith
    rw [one_le_div hden]
    linarith
  have hsplit := Finset.mul_prod_erase S
    (fun w => (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)))) hz
  have hle : (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by
    nlinarith
  have hq : (2101 : ℚ) * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by
    rw [div_le_div_iff₀ hdenz (by norm_num : (0 : ℚ) < 2097)] at hle
    linarith
  exact_mod_cast hq

private lemma div_169093633 :
    169093633 ∣ 5704689200685129054721 ^ 29824794563748608 + 1 := by
  have hpow256 : ((155378413 : ℕ) : ZMod 169093633) ^ 256 = (-1 : ZMod 169093633) := by
    push_cast
    reduce_mod_char
  have hpowd : ((155378413 : ℕ) : ZMod 169093633) ^ 29824794563748608 =
      ((169093633 - 1 : ℕ) : ZMod 169093633) := by
    have hsplit : (29824794563748608 : ℕ) = 256 * (2 * 58251551882321 + 1) := by norm_num
    rw [hsplit, pow_mul, hpow256, Odd.neg_one_pow ⟨58251551882321, rfl⟩]
    push_cast
    reduce_mod_char
  exact dvd_pow_add_one_mod (r := 155378413) (by norm_num) (by norm_num) hpowd

private lemma not_pair_6301_6709 {S : Finset ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard5 : 5 ≤ S.card) (h6301S : 6301 ∈ S) (h6709S : 6709 ∈ S) : False := by
  have hsum := sum_inv_le_of_adm hadm hprod
  have hpair : ({6301, 6709} : Finset ℕ) ⊆ S := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      (show _ ∧ _ from ⟨h6301S, h6709S⟩)
  have hle : ∑ z ∈ ({6301, 6709} : Finset ℕ), (1 / (z : ℚ)) ≤
      ∑ z ∈ S, (1 / (z : ℚ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => by positivity)
  have hnonneg : 0 ≤ ∑ z ∈ S, (1 / (z : ℚ)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hcast : (5 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard5
  have hmul := mul_le_mul_of_nonneg_right (show (8 : ℚ) ≤ (S.card : ℚ) + 3 by linarith) hnonneg
  rw [Finset.sum_pair (by norm_num)] at hle
  norm_num [one_div] at hle hsum hmul
  linarith

private lemma forced_169093633_or_84546817 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hP : 59649589127497217 ^ 16 ∣ n)
    (hQ : 5704689200685129054721 ^ 8 ∣ n)
    (hf : n.factorization 5704689200685129054721 % (59649589127497217 - 1) =
      (59649589127497217 - 1) / 2)
    (hZ : 59932673 ∈ S) :
    169093633 ∈ S ∨ 84546817 ∈ S := by
  have hq : 5704689200685129054721 ∣ n := (dvd_pow_self _ (by norm_num : 8 ≠ 0)).trans hQ
  have hf' : n.factorization 5704689200685129054721 % (2 * 29824794563748608) =
      29824794563748608 := by
    simpa only [show 59649589127497217 - 1 = 2 * 29824794563748608 by norm_num,
      show (59649589127497217 - 1) / 2 = 29824794563748608 by norm_num] using hf
  have h169n : 169093633 ∣ n :=
    required_divisor hn prime_F7_2 hq (coprime_two_of_mod (by norm_num)) div_169093633 hf'
  by_cases h1 : 169093633 ∈ S
  · exact Or.inl h1
  · have h84n : 84546817 ∣ n :=
      succ_dvd_of_not_mem_S hn hS prime_169093633 (by norm_num) h169n h1
        (coprime_two_of_mod (by norm_num)) ⟨2, by norm_num⟩
    by_cases h2 : 84546817 ∈ S
    · exact Or.inr h2
    · exfalso
      have h6301n : 6301 ∣ n :=
        succ_dvd_of_not_mem_S hn hS prime_84546817 (by norm_num) h84n h2
          (coprime_two_of_mod (by norm_num)) ⟨13418, by norm_num⟩
      have h6709n : 6709 ∣ n :=
        succ_dvd_of_not_mem_S hn hS prime_84546817 (by norm_num) h84n h2
          (coprime_two_of_mod (by norm_num)) ⟨12602, by norm_num⟩
      have h23 : ¬ 23 ∣ n := not_dvd_of_small hsmall (by norm_num) (by norm_num) (by norm_num)
      have h11 : ¬ 11 ∣ n := not_dvd_of_small hsmall (by norm_num) (by norm_num) (by norm_num)
      have h6301S : 6301 ∈ S :=
        mem_S_of_forbidden_succ hn hS (by norm_num) (by norm_num) h6301n
          (coprime_two_of_mod (by norm_num)) ⟨274, by norm_num⟩ h23
      have h6709S : 6709 ∈ S :=
        mem_S_of_forbidden_succ hn hS (by norm_num) (by norm_num) h6709n
          (coprime_two_of_mod (by norm_num)) ⟨610, by norm_num⟩ h11
      have hmemP : 59649589127497217 ∈ S :=
        (hS _).mpr ⟨prime_F7_1, by norm_num, (Nat.pow_dvd_pow _ (by norm_num : 2 ≤ 16)).trans hP⟩
      have hmemQ : 5704689200685129054721 ∈ S :=
        (hS _).mpr ⟨prime_F7_2, by norm_num, (Nat.pow_dvd_pow _ (by norm_num : 2 ≤ 8)).trans hQ⟩
      have hsub5 : ({59649589127497217, 5704689200685129054721, 59932673, 6301, 6709} :
          Finset ℕ) ⊆ S := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hmemP, hmemQ, hZ, h6301S, h6709S⟩)
      have hcard5 : 5 ≤ S.card := by
        have hc := Finset.card_le_card hsub5
        have h5 : ({59649589127497217, 5704689200685129054721, 59932673, 6301, 6709} :
            Finset ℕ).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp)]
          rw [Finset.card_insert_of_notMem (by simp)]
          rw [Finset.card_insert_of_notMem (by simp)]
          rw [Finset.card_insert_of_notMem (by simp)]
          rw [Finset.card_singleton]
        rwa [h5] at hc
      exact not_pair_6301_6709 hadm hprod hcard5 h6301S h6709S

/-- Branch 1: `n.factorization 59932673 % 8 = 4`, forcing `6450963654976918500832014827521 ∈ S`,
`5 ≤ S.card`, and the tightened floor `4201 ≤ z`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let P : ℕ := 59649589127497217
    let Q : ℕ := 5704689200685129054721
    let e := n.factorization P
    let f := n.factorization Q
    let T := ((n.primeFactors.erase 2).erase P).erase Q
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    5 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 4201 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    a % 256 = 128 →
    P ^ 16 ∣ n → e % 128 ≠ 64 → Q ^ 8 ∣ n → f % 128 ≠ 64 →
    e % (Q - 1) ≠ (Q - 1) / 2 →
    f % (P - 1) = (P - 1) / 2 →
    e % 256 ≠ 128 → f % 256 ≠ 128 →
    59932673 ∈ S → (169093633 ∈ S ∨ 84546817 ∈ S) →
    n.factorization 59932673 % 8 = 4 →
    6450963654976918500832014827521 ∈ S →
    e = (1 + a.factorization P) + (1 + f.factorization P) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization P) →
    f = (1 + a.factorization Q) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Q) →
    a ≤ A

/-- Branch 2: `n.factorization 59932673 % 32 = 16`, forcing `463297 ∈ S ∧ 1013249 ∈ S`,
`6 ≤ S.card`, and the tightened floor `4727 ≤ z`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let P : ℕ := 59649589127497217
    let Q : ℕ := 5704689200685129054721
    let e := n.factorization P
    let f := n.factorization Q
    let T := ((n.primeFactors.erase 2).erase P).erase Q
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    6 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 4727 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    a % 256 = 128 →
    P ^ 16 ∣ n → e % 128 ≠ 64 → Q ^ 8 ∣ n → f % 128 ≠ 64 →
    e % (Q - 1) ≠ (Q - 1) / 2 →
    f % (P - 1) = (P - 1) / 2 →
    e % 256 ≠ 128 → f % 256 ≠ 128 →
    59932673 ∈ S → (169093633 ∈ S ∨ 84546817 ∈ S) →
    n.factorization 59932673 % 32 = 16 →
    463297 ∈ S → 1013249 ∈ S →
    e = (1 + a.factorization P) + (1 + f.factorization P) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization P) →
    f = (1 + a.factorization Q) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Q) →
    a ≤ A

/-- Branch 3: `32 ∣ n.factorization 59932673` with `k % 128 ≠ 64` and `k % 256 ≠ 128`,
carrying `4 ≤ S.card`, `3676 ≤ z`, and `169093633 ∈ S ∨ 84546817 ∈ S`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let P : ℕ := 59649589127497217
    let Q : ℕ := 5704689200685129054721
    let e := n.factorization P
    let f := n.factorization Q
    let T := ((n.primeFactors.erase 2).erase P).erase Q
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 3676 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    a % 256 = 128 →
    P ^ 16 ∣ n → e % 128 ≠ 64 → Q ^ 8 ∣ n → f % 128 ≠ 64 →
    e % (Q - 1) ≠ (Q - 1) / 2 →
    f % (P - 1) = (P - 1) / 2 →
    e % 256 ≠ 128 → f % 256 ≠ 128 →
    59932673 ∈ S → (169093633 ∈ S ∨ 84546817 ∈ S) →
    32 ∣ n.factorization 59932673 →
    n.factorization 59932673 % 128 ≠ 64 →
    n.factorization 59932673 % 256 ≠ 128 →
    e = (1 + a.factorization P) + (1 + f.factorization P) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization P) →
    f = (1 + a.factorization Q) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Q) →
    a ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n S
  dsimp only
  intro hn hS hadm hprod h3 h5 h7 h19 hN h31 hsmall h223 h607
    hthick hcardhi hge hsmallRep ha hP heP128 hQ heQ128
    hfwd hrev heP256 heQ256 hZ hbP hbQ
  have hmemP : 59649589127497217 ∈ S :=
    (hS _).mpr ⟨prime_F7_1, by norm_num, (Nat.pow_dvd_pow _ (by norm_num : 2 ≤ 16)).trans hP⟩
  have hmemQ : 5704689200685129054721 ∈ S :=
    (hS _).mpr ⟨prime_F7_2, by norm_num, (Nat.pow_dvd_pow _ (by norm_num : 2 ≤ 8)).trans hQ⟩
  have hU : 169093633 ∈ S ∨ 84546817 ∈ S :=
    forced_169093633_or_84546817 hn hS hadm hprod hsmall hP hQ hrev hZ
  obtain ⟨u, huS, huCases⟩ : ∃ u ∈ S, u = 169093633 ∨ u = 84546817 :=
    hU.elim (fun h => ⟨169093633, h, Or.inl rfl⟩) (fun h => ⟨84546817, h, Or.inr rfl⟩)
  have hcard4 : 4 ≤ S.card := by
    have hsub : ({59649589127497217, 5704689200685129054721, 59932673, u} : Finset ℕ) ⊆ S := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        (show _ ∧ _ ∧ _ ∧ _ from ⟨hmemP, hmemQ, hZ, huS⟩)
    have hc := Finset.card_le_card hsub
    have h4 : ({59649589127497217, 5704689200685129054721, 59932673, u} : Finset ℕ).card = 4 := by
      rcases huCases with rfl | rfl <;>
        (rw [Finset.card_insert_of_notMem (by simp)];
         rw [Finset.card_insert_of_notMem (by simp)];
         rw [Finset.card_insert_of_notMem (by simp)];
         rw [Finset.card_singleton])
    rwa [h4] at hc
  have hge3676 : ∀ z ∈ S, 3676 ≤ z := fun z hz =>
    floor_ge_of_card hcard4 (floor_of_adm hadm hprod hz) (by norm_num)
  obtain ⟨hZp, -, hZ2⟩ := (hS 59932673).mp hZ
  have hZn : 59932673 ∣ n := (dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hZ2
  have hSprimeAdm : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, (hadm z hz).1, (hadm z hz).2⟩
  have hkEven : Even (n.factorization 59932673) :=
    (hN S (Finset.Subset.refl S) hSprimeAdm hprod).2 59932673 hZ (by norm_num)
  have h13 : ¬ 13 ∣ n := not_dvd_of_small hsmall (by norm_num) (by norm_num) (by norm_num)
  have hk4 : n.factorization 59932673 % 4 ≠ 2 :=
    excluded_residue hn hZp hZn (d := 2) (coprime_two_of_mod (by norm_num))
      ⟨276301945609610, by norm_num⟩ h13
  have h17 : ¬ 17 ∣ n := not_dvd_of_small hsmall (by norm_num) (by norm_num) (by norm_num)
  have hk16 : n.factorization 59932673 % 16 ≠ 8 :=
    excluded_residue hn hZp hZn (d := 8) (coprime_two_of_mod (by norm_num))
      (dvd_pow_add_one_mod (r := 6) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char)) h17
  have h769 : ¬ 769 ∣ n := not_dvd_of_small hsmall (by norm_num) (by norm_num) (by norm_num)
  have hk256 : n.factorization 59932673 % 256 ≠ 128 :=
    excluded_residue hn hZp hZn (d := 128) (coprime_two_of_mod (by norm_num))
      (dvd_pow_add_one_mod (r := 658) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char)) h769
  have hk128 : n.factorization 59932673 % 128 ≠ 64 := by
    intro h64
    have h2689d : 2689 ∣ 59932673 ^ 64 + 1 :=
      dvd_pow_add_one_mod (r := 241) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char)
    have h2689n : 2689 ∣ n :=
      required_divisor hn hZp hZn (coprime_two_of_mod (by norm_num)) h2689d (by simpa using h64)
    have h269 : ¬ 269 ∣ n := not_dvd_of_small hsmall (by norm_num) (by norm_num) (by norm_num)
    have h2689S : 2689 ∈ S :=
      mem_S_of_forbidden_succ hn hS (by norm_num) (by norm_num) h2689n
        (coprime_two_of_mod (by norm_num)) ⟨10, by norm_num⟩ h269
    exact absurd (hge3676 2689 h2689S) (by norm_num)
  by_cases hc4 : n.factorization 59932673 % 8 = 4
  · have hBIGd : 6450963654976918500832014827521 ∣ 59932673 ^ 4 + 1 := ⟨2, by norm_num⟩
    have hBIGn : 6450963654976918500832014827521 ∣ n :=
      required_divisor hn hZp hZn (coprime_two_of_mod (by norm_num)) hBIGd (by simpa using hc4)
    have h523 : ¬ 523 ∣ n := not_dvd_of_small hsmall (by norm_num) (by norm_num) (by norm_num)
    have hBIGS : 6450963654976918500832014827521 ∈ S :=
      mem_S_of_forbidden_succ hn hS prime_6450963654976918500832014827521
        (by norm_num) hBIGn (coprime_two_of_mod (by norm_num))
        ⟨12334538537240761951877657414, by norm_num⟩ h523
    have hcard5 : 5 ≤ S.card := by
      have hsub : ({59649589127497217, 5704689200685129054721, 59932673,
          6450963654976918500832014827521, u} : Finset ℕ) ⊆ S := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hmemP, hmemQ, hZ, hBIGS, huS⟩)
      have hc := Finset.card_le_card hsub
      have h5 : ({59649589127497217, 5704689200685129054721, 59932673,
          6450963654976918500832014827521, u} : Finset ℕ).card = 5 := by
        rcases huCases with rfl | rfl <;>
          (rw [Finset.card_insert_of_notMem (by simp)];
           rw [Finset.card_insert_of_notMem (by simp)];
           rw [Finset.card_insert_of_notMem (by simp)];
           rw [Finset.card_insert_of_notMem (by simp)];
           rw [Finset.card_singleton])
      rwa [h5] at hc
    have hge4201 : ∀ z ∈ S, 4201 ≤ z := fun z hz =>
      floor_ge_of_card hcard5 (floor_of_adm hadm hprod hz) (by norm_num)
    exact (hA1 n S hn hS hadm hprod h3 h5 h7 h19 hN h31 hsmall h223 h607
      hthick hcard5 hcardhi hge4201 hsmallRep ha hP heP128 hQ heQ128
      hfwd hrev heP256 heQ256 hZ hU hc4 hBIGS hbP hbQ).trans (le_max_left _ _)
  · by_cases hc16 : n.factorization 59932673 % 32 = 16
    · have h463d : 463297 ∣ 59932673 ^ 16 + 1 :=
        dvd_pow_add_one_mod (r := 167360) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char)
      have h1013d : 1013249 ∣ 59932673 ^ 16 + 1 :=
        dvd_pow_add_one_mod (r := 150982) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char)
      have h463n : 463297 ∣ n :=
        required_divisor hn hZp hZn (coprime_two_of_mod (by norm_num)) h463d (by simpa using hc16)
      have h1013n : 1013249 ∣ n :=
        required_divisor hn hZp hZn (coprime_two_of_mod (by norm_num)) h1013d (by simpa using hc16)
      have h11 : ¬ 11 ∣ n := not_dvd_of_small hsmall (by norm_num) (by norm_num) (by norm_num)
      have h193 : ¬ 193 ∣ n := not_dvd_of_small hsmall (by norm_num) (by norm_num) (by norm_num)
      have h463S : 463297 ∈ S :=
        mem_S_of_forbidden_succ hn hS prime_463297 (by norm_num) h463n
          (coprime_two_of_mod (by norm_num)) ⟨42118, by norm_num⟩ h11
      have h1013S : 1013249 ∈ S :=
        mem_S_of_forbidden_succ hn hS prime_1013249 (by norm_num) h1013n
          (coprime_two_of_mod (by norm_num)) ⟨5250, by norm_num⟩ h193
      have hcard6 : 6 ≤ S.card := by
        have hsub : ({59649589127497217, 5704689200685129054721, 59932673,
            463297, 1013249, u} : Finset ℕ) ⊆ S := by
          simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
            (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hmemP, hmemQ, hZ, h463S, h1013S, huS⟩)
        have hc := Finset.card_le_card hsub
        have h6 : ({59649589127497217, 5704689200685129054721, 59932673,
            463297, 1013249, u} : Finset ℕ).card = 6 := by
          rcases huCases with rfl | rfl <;>
            (rw [Finset.card_insert_of_notMem (by simp)];
             rw [Finset.card_insert_of_notMem (by simp)];
             rw [Finset.card_insert_of_notMem (by simp)];
             rw [Finset.card_insert_of_notMem (by simp)];
             rw [Finset.card_insert_of_notMem (by simp)];
             rw [Finset.card_singleton])
        rwa [h6] at hc
      have hge4727 : ∀ z ∈ S, 4727 ≤ z := fun z hz =>
        floor_ge_of_card hcard6 (floor_of_adm hadm hprod hz) (by norm_num)
      exact (hA2 n S hn hS hadm hprod h3 h5 h7 h19 hN h31 hsmall h223 h607
        hthick hcard6 hcardhi hge4727 hsmallRep ha hP heP128 hQ heQ128
        hfwd hrev heP256 heQ256 hZ hU hc16 h463S h1013S hbP hbQ).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hk32 : 32 ∣ n.factorization 59932673 :=
        dvd_32_of_excluded hkEven hk4 hc4 hk16 hc16
      exact (hA3 n S hn hS hadm hprod h3 h5 h7 h19 hN h31 hsmall h223 h607
        hthick hcard4 hcardhi hge3676 hsmallRep ha hP heP128 hQ heQ128
        hfwd hrev heP256 heQ256 hZ hU hk32 hk128 hk256 hbP hbQ).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
