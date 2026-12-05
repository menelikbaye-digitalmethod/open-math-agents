import OMAReductions.R_oeis_a086558_R1
-- Step oeis-a086558.R1.H2: hypothesis H2 of reduction oeis-a086558.R1
-- Credit: @muhuuh

/-! Every listed number is prime. Numbers below 10^5 are checked by `norm_num`; larger ones by
Lucas's criterion (`lucas_primality`) with an explicit witness and the full factorization of
`p - 1` (a Pratt certificate), whose prime factors are certified in turn. The modular powers
are computed by a fuelled binary exponentiation that the kernel evaluates. -/

namespace OMA.A086558Cert

/-- `pm m f b e` is `b ^ e % m` when `e < 2 ^ f` (binary exponentiation with fuel `f`). -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m else (if e % 2 = 1 then b else 1) * pm m f (b * b % m) (e / 2) % m

theorem pm_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → (pm m f b e : ZMod m) = (b : ZMod m) ^ e := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [pm, ZMod.natCast_mod]
  | succ f ih =>
    intro b e he
    have hlt : e / 2 < 2 ^ f := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact he)
    have hsplit : (b : ZMod m) ^ e = (b : ZMod m) ^ (e % 2) * ((b : ZMod m) * b) ^ (e / 2) := by
      conv_lhs => rw [← Nat.mod_add_div e 2]
      rw [pow_add, pow_mul, sq]
    simp only [pm]
    split_ifs with h0 h1
    · subst h0; simp [ZMod.natCast_mod]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ hlt, ZMod.natCast_mod, Nat.cast_mul, hsplit, h1,
        pow_one]
    · have h2 : e % 2 = 0 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ hlt, ZMod.natCast_mod, Nat.cast_mul, hsplit, h2,
        pow_zero, Nat.cast_one]

/-- Lucas's criterion with the factorization of `p - 1` given as a list of primes. -/
theorem cert (p a : ℕ) (fs : List ℕ) (hprod : fs.prod = p - 1 ∧ p < 2 ^ 128)
    (hfs : ∀ q ∈ fs, q.Prime)
    (hc : pm p 128 a (p - 1) = 1 % p ∧
      fs.all (fun q => pm p 128 a ((p - 1) / q) % p != 1 % p) = true) :
    p.Prime := by
  have hpow : ∀ e, e < 2 ^ 128 → (pm p 128 a e : ZMod p) = (a : ZMod p) ^ e :=
    fun e he => pm_eq p 128 a e he
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow _ (by omega), hc.1, ZMod.natCast_mod, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ fs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hfs b hb)) (hprod.1 ▸ hd)
    have hv := List.all_eq_true.mp hc.2 q hmem
    rw [bne_iff_ne] at hv
    rw [← hpow _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    intro h1
    apply hv
    have h1' : ((pm p 128 a ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [h1, Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1'

theorem P106453 : Nat.Prime 106453 := by
  refine cert 106453 6 [2, 2, 3, 3, 2957] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P115613 : Nat.Prime 115613 := by
  refine cert 115613 2 [2, 2, 7, 4129] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P158449 : Nat.Prime 158449 := by
  refine cert 158449 19 [2, 2, 2, 2, 3, 3301] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P200003 : Nat.Prime 200003 := by
  refine cert 200003 2 [2, 11, 9091] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num

theorem P347489 : Nat.Prime 347489 := by
  refine cert 347489 3 [2, 2, 2, 2, 2, 10859] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P622669 : Nat.Prime 622669 := by
  refine cert 622669 2 [2, 2, 3, 19, 2731] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P633797 : Nat.Prime 633797 := by
  refine cert 633797 2 [2, 2, 158449] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl
  · norm_num
  · norm_num
  · exact P158449

theorem P694979 : Nat.Prime 694979 := by
  refine cert 694979 2 [2, 347489] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl
  · norm_num
  · exact P347489

theorem P800281 : Nat.Prime 800281 := by
  refine cert 800281 21 [2, 2, 2, 3, 3, 3, 3, 5, 13, 19] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P1312177 : Nat.Prime 1312177 := by
  refine cert 1312177 5 [2, 2, 2, 2, 3, 27337] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P2113511 : Nat.Prime 2113511 := by
  refine cert 2113511 7 [2, 5, 7, 109, 277] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P2184859 : Nat.Prime 2184859 := by
  refine cert 2184859 2 [2, 3, 3, 13, 9337] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P3260591 : Nat.Prime 3260591 := by
  refine cert 3260591 11 [2, 5, 19, 131, 131] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P4227023 : Nat.Prime 4227023 := by
  refine cert 4227023 5 [2, 2113511] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl
  · norm_num
  · exact P2113511

theorem P5882353 : Nat.Prime 5882353 := by
  refine cert 5882353 15 [2, 2, 2, 2, 3, 7, 7, 41, 61] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P6023153 : Nat.Prime 6023153 := by
  refine cert 6023153 3 [2, 2, 2, 2, 19, 19813] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P7000003 : Nat.Prime 7000003 := by
  refine cert 7000003 2 [2, 3, 3, 157, 2477] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P7524707 : Nat.Prime 7524707 := by
  refine cert 7524707 2 [2, 7, 109, 4931] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P43088699 : Nat.Prime 43088699 := by
  refine cert 43088699 2 [2, 31, 694979] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl
  · norm_num
  · norm_num
  · exact P694979

theorem P45403639 : Nat.Prime 45403639 := by
  refine cert 45403639 6 [2, 3, 7, 593, 1823] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P46181623 : Nat.Prime 46181623 := by
  refine cert 46181623 3 [2, 3, 17, 17, 26633] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P66666667 : Nat.Prime 66666667 := by
  refine cert 66666667 3 [2, 3, 11, 73, 101, 137] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P99990001 : Nat.Prime 99990001 := by
  refine cert 99990001 13 [2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 11, 101] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P177676801 : Nat.Prime 177676801 := by
  refine cert 177676801 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 661] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P200000033 : Nat.Prime 200000033 := by
  refine cert 200000033 3 [2, 2, 2, 2, 2, 97, 64433] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P201450463 : Nat.Prime 201450463 := by
  refine cert 201450463 3 [2, 3, 31, 83, 13049] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P503875969 : Nat.Prime 503875969 := by
  refine cert 503875969 23 [2, 2, 2, 2, 2, 2, 2, 3, 1312177] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P1312177

theorem P550000001 : Nat.Prime 550000001 := by
  refine cert 550000001 7 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 11] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P642507497 : Nat.Prime 642507497 := by
  refine cert 642507497 3 [2, 2, 2, 19, 4227023] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P4227023

theorem P646330423 : Nat.Prime 646330423 := by
  refine cert 646330423 3 [2, 3, 173, 622669] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P622669

theorem P1822410991 : Nat.Prime 1822410991 := by
  refine cert 1822410991 3 [2, 3, 3, 5, 61, 137, 2423] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P2000000011 : Nat.Prime 2000000011 := by
  refine cert 2000000011 2 [2, 3, 5, 66666667] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P66666667

theorem P2547279793 : Nat.Prime 2547279793 := by
  refine cert 2547279793 5 [2, 2, 2, 2, 3, 3, 3, 79, 101, 739] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P6817384543 : Nat.Prime 6817384543 := by
  refine cert 6817384543 3 [2, 3, 151, 7524707] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P7524707

theorem P10245462533 : Nat.Prime 10245462533 := by
  refine cert 10245462533 2 [2, 2, 24061, 106453] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P106453

theorem P11000000021 : Nat.Prime 11000000021 := by
  refine cert 11000000021 2 [2, 2, 5, 550000001] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P550000001

theorem P13788887533 : Nat.Prime 13788887533 := by
  refine cert 13788887533 5 [2, 2, 3, 7, 7, 37, 633797] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P633797

theorem P44776119403 : Nat.Prime 44776119403 := by
  refine cert 44776119403 5 [2, 3, 3, 7, 59, 6023153] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P6023153

theorem P49038797077 : Nat.Prime 49038797077 := by
  refine cert 49038797077 2 [2, 2, 3, 23, 177676801] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P177676801

theorem P790569415043 : Nat.Prime 790569415043 := by
  refine cert 790569415043 2 [2, 11, 103, 107, 3260591] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P3260591

theorem P1300000000021 : Nat.Prime 1300000000021 := by
  refine cert 1300000000021 13 [2, 2, 3, 5, 43, 503875969] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P503875969

theorem P1581138830087 : Nat.Prime 1581138830087 := by
  refine cert 1581138830087 5 [2, 790569415043] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl
  · norm_num
  · exact P790569415043

theorem P2000000000003 : Nat.Prime 2000000000003 := by
  refine cert 2000000000003 2 [2, 73, 137, 99990001] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P99990001

theorem P7087795205191 : Nat.Prime 7087795205191 := by
  refine cert 7087795205191 7 [2, 3, 5, 7, 257, 379, 419, 827] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P10678391959799 : Nat.Prime 10678391959799 := by
  refine cert 10678391959799 7 [2, 115613, 46181623] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl
  · norm_num
  · exact P115613
  · exact P46181623

theorem P20000000000021 : Nat.Prime 20000000000021 := by
  refine cert 20000000000021 2 [2, 2, 5, 73, 137, 99990001] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P99990001

theorem P30000000000011 : Nat.Prime 30000000000011 := by
  refine cert 30000000000011 10 [2, 5, 67, 44776119403] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P44776119403

theorem P85053542462293 : Nat.Prime 85053542462293 := by
  refine cert 85053542462293 5 [2, 2, 3, 7087795205191] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P7087795205191

theorem P145342678490237 : Nat.Prime 145342678490237 := by
  refine cert 145342678490237 2 [2, 2, 800281, 45403639] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · exact P800281
  · exact P45403639

theorem P340214169849173 : Nat.Prime 340214169849173 := by
  refine cert 340214169849173 2 [2, 2, 85053542462293] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl
  · norm_num
  · norm_num
  · exact P85053542462293

theorem P9999999900000001 : Nat.Prime 9999999900000001 := by
  refine cert 9999999900000001 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 11, 73, 101, 137] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P17000000000000009 : Nat.Prime 17000000000000009 := by
  refine cert 17000000000000009 3 [2, 2, 2, 199, 10678391959799] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P10678391959799

theorem P20000000000000003 : Nat.Prime 20000000000000003 := by
  refine cert 20000000000000003 2 [2, 353, 449, 641, 1409, 69857] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P234552687831667897 : Nat.Prime 234552687831667897 := by
  refine cert 234552687831667897 5 [2, 2, 2, 3, 23, 31, 5381, 2547279793] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P2547279793

theorem P378880611391237201 : Nat.Prime 378880611391237201 := by
  refine cert 378880611391237201 17 [2, 2, 2, 2, 3, 5, 5, 7, 71, 193, 277, 1039, 11437] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem P1900000000000000009 : Nat.Prime 1900000000000000009 := by
  refine cert 1900000000000000009 7 [2, 2, 2, 3, 3, 11, 293, 1201, 6817384543] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P6817384543

theorem P30000000000000000041 : Nat.Prime 30000000000000000041 := by
  refine cert 30000000000000000041 3 [2, 2, 2, 5, 7, 2184859, 49038797077] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P2184859
  · exact P49038797077

theorem P200000000000000000089 : Nat.Prime 200000000000000000089 := by
  refine cert 200000000000000000089 34 [2, 2, 2, 3, 3, 201450463, 13788887533] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P201450463
  · exact P13788887533

theorem P23000000000000000000003 : Nat.Prime 23000000000000000000003 := by
  refine cert 23000000000000000000003 2 [2, 7, 67, 72073, 340214169849173] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P340214169849173

theorem P2000000000000000000000003 : Nat.Prime 2000000000000000000000003 := by
  refine cert 2000000000000000000000003 2 [2, 17, 5882353, 9999999900000001] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · exact P5882353
  · exact P9999999900000001

theorem P20000000000000000000000000131 : Nat.Prime 20000000000000000000000000131 := by
  refine cert 20000000000000000000000000131 2 [2, 3, 5, 11, 11, 59, 642507497, 145342678490237] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P642507497
  · exact P145342678490237

theorem P29000000000000000000000000023 : Nat.Prime 29000000000000000000000000023 := by
  refine cert 29000000000000000000000000023 3 [2, 3, 7, 1822410991, 378880611391237201] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact P1822410991
  · exact P378880611391237201

theorem P3100000000000000000000000000291 : Nat.Prime 3100000000000000000000000000291 := by
  refine cert 3100000000000000000000000000291 3 [2, 3, 5, 43, 10245462533, 234552687831667897] (by decide +kernel) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P10245462533
  · exact P234552687831667897

end OMA.A086558Cert

open OMA.A086558Cert in
theorem OMA.solution : OMA.R_oeis_a086558_R1.H2 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact P200003
  · exact P7000003
  · norm_num
  · norm_num
  · exact P200000033
  · exact P11000000021
  · exact P200003
  · exact P1300000000021
  · exact P2000000000003
  · exact P30000000000011
  · norm_num
  · exact P17000000000000009
  · exact P20000000000000003
  · exact P1900000000000000009
  · exact P2000000011
  · exact P30000000000000000041
  · exact P200000000000000000089
  · exact P23000000000000000000003
  · exact P43088699
  · exact P1581138830087
  · exact P2000000000000000000000003
  · exact P646330423
  · exact P20000000000021
  · exact P29000000000000000000000000023
  · exact P20000000000000000000000000131
  · exact P3100000000000000000000000000291
