import OMAReductions.R_oeis_a376118_R2

/-!
# Short palindromic prime patterns

Credit: @mariebks. Among odd lengths from one through nine, 67 digit
patterns admit two distinct primes and the remaining eight admit none.
The Lean kernel checks the twin witnesses and their digit patterns,
completeness of the pattern list, and the eight empty classes.
-/

namespace OMA.CryptarithmSmall
private def twins : List (List ℕ × ℕ × ℕ) := [
  ([0], 2, 3),
  ([0, 1], 101, 131),
  ([0, 0, 1], 11311, 11411),
  ([0, 1, 0], 18181, 32323),
  ([0, 1, 1], 13331, 15551),
  ([0, 1, 2], 10301, 10501),
  ([0, 0, 0, 1], 1114111, 1117111),
  ([0, 0, 1, 0], 3343433, 3353533),
  ([0, 0, 1, 1], 1177711, 7722277),
  ([0, 0, 1, 2], 1120211, 1123211),
  ([0, 1, 0, 0], 1311131, 1411141),
  ([0, 1, 0, 1], 1212121, 1616161),
  ([0, 1, 0, 2], 1215121, 1218121),
  ([0, 1, 1, 0], 1221221, 1551551),
  ([0, 1, 1, 1], 1333331, 1444441),
  ([0, 1, 1, 2], 1003001, 1008001),
  ([0, 1, 2, 0], 1201021, 1281821),
  ([0, 1, 2, 1], 1242421, 1262621),
  ([0, 1, 2, 2], 1022201, 1055501),
  ([0, 1, 2, 3], 1028201, 1035301),
  ([0, 0, 0, 0, 1], 111181111, 111191111),
  ([0, 0, 0, 1, 0], 111010111, 111515111),
  ([0, 0, 0, 1, 2], 111020111, 111050111),
  ([0, 0, 1, 0, 0], 110111011, 112111211),
  ([0, 0, 1, 0, 2], 112161211, 112171211),
  ([0, 0, 1, 1, 0], 112212211, 118818811),
  ([0, 0, 1, 1, 1], 331111133, 772222277),
  ([0, 0, 1, 1, 2], 114484411, 114494411),
  ([0, 0, 1, 2, 0], 113616311, 114818411),
  ([0, 0, 1, 2, 1], 110505011, 110909011),
  ([0, 0, 1, 2, 2], 110999011, 113888311),
  ([0, 0, 1, 2, 3], 110232011, 110252011),
  ([0, 1, 0, 0, 0], 121111121, 131111131),
  ([0, 1, 0, 0, 2], 101141101, 101171101),
  ([0, 1, 0, 1, 0], 323232323, 383838383),
  ([0, 1, 0, 1, 1], 131333131, 181888181),
  ([0, 1, 0, 1, 2], 101030101, 101060101),
  ([0, 1, 0, 2, 0], 101414101, 101616101),
  ([0, 1, 0, 2, 1], 131030131, 141242141),
  ([0, 1, 0, 2, 2], 101777101, 101999101),
  ([0, 1, 0, 2, 3], 101282101, 101292101),
  ([0, 1, 1, 0, 0], 100111001, 133111331),
  ([0, 1, 1, 0, 1], 322323223, 355353553),
  ([0, 1, 1, 0, 2], 100131001, 100161001),
  ([0, 1, 1, 1, 1], 188888881, 199999991),
  ([0, 1, 1, 1, 2], 100030001, 100050001),
  ([0, 1, 1, 2, 0], 122919221, 133818331),
  ([0, 1, 1, 2, 1], 100404001, 100707001),
  ([0, 1, 1, 2, 2], 100888001, 100999001),
  ([0, 1, 1, 2, 3], 100656001, 100767001),
  ([0, 1, 2, 0, 0], 104111401, 106111601),
  ([0, 1, 2, 0, 1], 108101801, 109101901),
  ([0, 1, 2, 0, 2], 126161621, 128181821),
  ([0, 1, 2, 0, 3], 103161301, 105121501),
  ([0, 1, 2, 1, 0], 126212621, 127212721),
  ([0, 1, 2, 1, 1], 103000301, 104000401),
  ([0, 1, 2, 1, 2], 104040401, 106060601),
  ([0, 1, 2, 1, 3], 102040201, 102070201),
  ([0, 1, 2, 2, 0], 126616621, 127717721),
  ([0, 1, 2, 2, 1], 102202201, 103303301),
  ([0, 1, 2, 2, 2], 103333301, 139999931),
  ([0, 1, 2, 2, 3], 102232201, 102272201),
  ([0, 1, 2, 3, 0], 102515201, 103212301),
  ([0, 1, 2, 3, 1], 102707201, 102808201),
  ([0, 1, 2, 3, 2], 103939301, 104949401),
  ([0, 1, 2, 3, 3], 103777301, 104222401),
  ([0, 1, 2, 3, 4], 102343201, 102383201)]

private def zeroShapes : List (List ℕ × ℕ) := [([0, 0], 3), ([0, 0, 0], 41), ([0, 0, 0, 0], 239), ([0, 0, 0, 0, 0], 3), ([0, 0, 0, 1, 1], 3), ([0, 0, 1, 0, 1], 3), ([0, 1, 0, 0, 1], 3), ([0, 1, 1, 1, 0], 3)]
-- Lucas verification adapted from @kelanok in reductions/oeis-a113890.R2.lean.
/-- A Lucas certificate using the complete factorization of the candidate minus one.
Modular powers use binary squaring with one step for every bit of the modulus. -/
private theorem certifiedPrime (p a : ℕ) (L : List (ℕ × ℕ)) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) :
    let pmf := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun a e m => a ^ e % m)
      (fun _ rec a e m => if e = 0 then 1 % m else if e % 2 = 0 then
        rec (a * a % m) (e / 2) m else a * rec (a * a % m) (e / 2) m % m)
    ((L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 &&
      pmf (p.log2 + 1) a (p - 1) p == 1 &&
      L.all (fun qk => pmf (p.log2 + 1) a ((p - 1) / qk.1) p != 1)) = true → p.Prime := by
  intro pmf
  have pmf_eq (f b e m : ℕ) : pmf f b e m = b ^ e % m := by
    induction f generalizing b e with
    | zero => rfl
    | succ f ih =>
      change (if e = 0 then 1 % m else if e % 2 = 0 then
          pmf f (b * b % m) (e / 2) m else b * pmf f (b * b % m) (e / 2) m % m) = _
      split_ifs with h0 h2
      · subst h0
        simp
      · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
        congr 2
        omega
      · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
          ← pow_succ']
        congr 2
        omega
  intro hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq, pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rwa [Nat.mod_eq_of_lt hp] at h2

set_option maxRecDepth 10000 in
private theorem prime10061 : Nat.Prime 10061 :=
  certifiedPrime 10061 3 [(2, 2), (5, 1), (503, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime10151 : Nat.Prime 10151 :=
  certifiedPrime 10151 7 [(2, 1), (5, 2), (7, 1), (29, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime10211 : Nat.Prime 10211 :=
  certifiedPrime 10211 6 [(2, 1), (5, 1), (1021, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime10301 : Nat.Prime 10301 :=
  certifiedPrime 10301 2 [(2, 2), (5, 2), (103, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime10501 : Nat.Prime 10501 :=
  certifiedPrime 10501 2 [(2, 2), (3, 1), (5, 3), (7, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime11131 : Nat.Prime 11131 :=
  certifiedPrime 11131 2 [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime11311 : Nat.Prime 11311 :=
  certifiedPrime 11311 3 [(2, 1), (3, 1), (5, 1), (13, 1), (29, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime11411 : Nat.Prime 11411 :=
  certifiedPrime 11411 7 [(2, 1), (5, 1), (7, 1), (163, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime11897 : Nat.Prime 11897 :=
  certifiedPrime 11897 3 [(2, 3), (1487, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime12037 : Nat.Prime 12037 :=
  certifiedPrime 12037 5 [(2, 2), (3, 1), (17, 1), (59, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime12101 : Nat.Prime 12101 :=
  certifiedPrime 12101 3 [(2, 2), (5, 2), (11, 2)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime12379 : Nat.Prime 12379 :=
  certifiedPrime 12379 2 [(2, 1), (3, 1), (2063, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime12611 : Nat.Prime 12611 :=
  certifiedPrime 12611 2 [(2, 1), (5, 1), (13, 1), (97, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime13331 : Nat.Prime 13331 :=
  certifiedPrime 13331 2 [(2, 1), (5, 1), (31, 1), (43, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime15551 : Nat.Prime 15551 :=
  certifiedPrime 15551 7 [(2, 1), (5, 2), (311, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime15773 : Nat.Prime 15773 :=
  certifiedPrime 15773 2 [(2, 2), (3943, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime16619 : Nat.Prime 16619 :=
  certifiedPrime 16619 2 [(2, 1), (7, 1), (1187, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime17627 : Nat.Prime 17627 :=
  certifiedPrime 17627 2 [(2, 1), (7, 1), (1259, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime17939 : Nat.Prime 17939 :=
  certifiedPrime 17939 2 [(2, 1), (8969, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime18181 : Nat.Prime 18181 :=
  certifiedPrime 18181 2 [(2, 2), (3, 2), (5, 1), (101, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime20707 : Nat.Prime 20707 :=
  certifiedPrime 20707 5 [(2, 1), (3, 1), (7, 1), (17, 1), (29, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime21713 : Nat.Prime 21713 :=
  certifiedPrime 21713 3 [(2, 4), (23, 1), (59, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime23369 : Nat.Prime 23369 :=
  certifiedPrime 23369 3 [(2, 3), (23, 1), (127, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime25601 : Nat.Prime 25601 :=
  certifiedPrime 25601 3 [(2, 10), (5, 2)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime26501 : Nat.Prime 26501 :=
  certifiedPrime 26501 2 [(2, 2), (5, 3), (53, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime26591 : Nat.Prime 26591 :=
  certifiedPrime 26591 22 [(2, 1), (5, 1), (2659, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime29251 : Nat.Prime 29251 :=
  certifiedPrime 29251 2 [(2, 1), (3, 2), (5, 3), (13, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime32323 : Nat.Prime 32323 :=
  certifiedPrime 32323 2 [(2, 1), (3, 1), (5387, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime33377 : Nat.Prime 33377 :=
  certifiedPrime 33377 5 [(2, 5), (7, 1), (149, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime33569 : Nat.Prime 33569 :=
  certifiedPrime 33569 3 [(2, 5), (1049, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime33589 : Nat.Prime 33589 :=
  certifiedPrime 33589 2 [(2, 2), (3, 3), (311, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime36637 : Nat.Prime 36637 :=
  certifiedPrime 36637 5 [(2, 2), (3, 1), (43, 1), (71, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime36671 : Nat.Prime 36671 :=
  certifiedPrime 36671 13 [(2, 1), (5, 1), (19, 1), (193, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime37897 : Nat.Prime 37897 :=
  certifiedPrime 37897 5 [(2, 3), (3, 1), (1579, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime42407 : Nat.Prime 42407 :=
  certifiedPrime 42407 5 [(2, 1), (7, 1), (13, 1), (233, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime42643 : Nat.Prime 42643 :=
  certifiedPrime 42643 2 [(2, 1), (3, 2), (23, 1), (103, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime43271 : Nat.Prime 43271 :=
  certifiedPrime 43271 13 [(2, 1), (5, 1), (4327, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime45191 : Nat.Prime 45191 :=
  certifiedPrime 45191 11 [(2, 1), (5, 1), (4519, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime48571 : Nat.Prime 48571 :=
  certifiedPrime 48571 2 [(2, 1), (3, 1), (5, 1), (1619, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime56779 : Nat.Prime 56779 :=
  certifiedPrime 56779 2 [(2, 1), (3, 1), (9463, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime63131 : Nat.Prime 63131 :=
  certifiedPrime 63131 2 [(2, 1), (5, 1), (59, 1), (107, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime64091 : Nat.Prime 64091 :=
  certifiedPrime 64091 2 [(2, 1), (5, 1), (13, 1), (17, 1), (29, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime79231 : Nat.Prime 79231 :=
  certifiedPrime 79231 3 [(2, 1), (3, 1), (5, 1), (19, 1), (139, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime84401 : Nat.Prime 84401 :=
  certifiedPrime 84401 3 [(2, 4), (5, 2), (211, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime85009 : Nat.Prime 85009 :=
  certifiedPrime 85009 13 [(2, 4), (3, 1), (7, 1), (11, 1), (23, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime94343 : Nat.Prime 94343 :=
  certifiedPrime 94343 5 [(2, 1), (43, 1), (1097, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100999 : Nat.Prime 100999 :=
  certifiedPrime 100999 3 [(2, 1), (3, 2), (31, 1), (181, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime112289 : Nat.Prime 112289 :=
  certifiedPrime 112289 3 [(2, 5), (11, 2), (29, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime127979 : Nat.Prime 127979 :=
  certifiedPrime 127979 2 [(2, 1), (61, 1), (1049, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime131113 : Nat.Prime 131113 :=
  certifiedPrime 131113 5 [(2, 3), (3, 3), (607, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime143513 : Nat.Prime 143513 :=
  certifiedPrime 143513 3 [(2, 3), (17939, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact prime17939
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime153649 : Nat.Prime 153649 :=
  certifiedPrime 153649 7 [(2, 4), (3, 2), (11, 1), (97, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime168803 : Nat.Prime 168803 :=
  certifiedPrime 168803 2 [(2, 1), (84401, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact prime84401
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime194017 : Nat.Prime 194017 :=
  certifiedPrime 194017 5 [(2, 5), (3, 1), (43, 1), (47, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime234769 : Nat.Prime 234769 :=
  certifiedPrime 234769 7 [(2, 4), (3, 1), (67, 1), (73, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime265151 : Nat.Prime 265151 :=
  certifiedPrime 265151 19 [(2, 1), (5, 2), (5303, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime336767 : Nat.Prime 336767 :=
  certifiedPrime 336767 7 [(2, 1), (23, 1), (7321, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime337607 : Nat.Prime 337607 :=
  certifiedPrime 337607 5 [(2, 1), (168803, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact prime168803
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime339257 : Nat.Prime 339257 :=
  certifiedPrime 339257 3 [(2, 3), (42407, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact prime42407
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime340037 : Nat.Prime 340037 :=
  certifiedPrime 340037 2 [(2, 2), (85009, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact prime85009
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime358681 : Nat.Prime 358681 :=
  certifiedPrime 358681 13 [(2, 3), (3, 1), (5, 1), (7, 2), (61, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime511361 : Nat.Prime 511361 :=
  certifiedPrime 511361 6 [(2, 7), (5, 1), (17, 1), (47, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime530303 : Nat.Prime 530303 :=
  certifiedPrime 530303 5 [(2, 1), (265151, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact prime265151
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime534101 : Nat.Prime 534101 :=
  certifiedPrime 534101 10 [(2, 2), (5, 2), (7, 2), (109, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime540509 : Nat.Prime 540509 :=
  certifiedPrime 540509 2 [(2, 2), (163, 1), (829, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime605051 : Nat.Prime 605051 :=
  certifiedPrime 605051 2 [(2, 1), (5, 2), (12101, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime12101
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime643523 : Nat.Prime 643523 :=
  certifiedPrime 643523 2 [(2, 1), (11, 1), (29251, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime29251
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime889657 : Nat.Prime 889657 :=
  certifiedPrime 889657 7 [(2, 3), (3, 1), (19, 1), (1951, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1003001 : Nat.Prime 1003001 :=
  certifiedPrime 1003001 3 [(2, 3), (5, 3), (17, 1), (59, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1008001 : Nat.Prime 1008001 :=
  certifiedPrime 1008001 13 [(2, 7), (3, 2), (5, 3), (7, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1022201 : Nat.Prime 1022201 :=
  certifiedPrime 1022201 3 [(2, 3), (5, 2), (19, 1), (269, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1028201 : Nat.Prime 1028201 :=
  certifiedPrime 1028201 3 [(2, 3), (5, 2), (53, 1), (97, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1033033 : Nat.Prime 1033033 :=
  certifiedPrime 1033033 5 [(2, 3), (3, 1), (7, 1), (11, 1), (13, 1), (43, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1035301 : Nat.Prime 1035301 :=
  certifiedPrime 1035301 24 [(2, 2), (3, 1), (5, 2), (7, 1), (17, 1), (29, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1055501 : Nat.Prime 1055501 :=
  certifiedPrime 1055501 3 [(2, 2), (5, 3), (2111, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1114111 : Nat.Prime 1114111 :=
  certifiedPrime 1114111 3 [(2, 1), (3, 2), (5, 1), (12379, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime12379
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1117111 : Nat.Prime 1117111 :=
  certifiedPrime 1117111 3 [(2, 1), (3, 1), (5, 1), (23, 1), (1619, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1120211 : Nat.Prime 1120211 :=
  certifiedPrime 1120211 2 [(2, 1), (5, 1), (7, 1), (13, 1), (1231, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1123211 : Nat.Prime 1123211 :=
  certifiedPrime 1123211 6 [(2, 1), (5, 1), (11, 1), (10211, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime10211
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1177711 : Nat.Prime 1177711 :=
  certifiedPrime 1177711 3 [(2, 1), (3, 1), (5, 1), (37, 1), (1061, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1201021 : Nat.Prime 1201021 :=
  certifiedPrime 1201021 2 [(2, 2), (3, 1), (5, 1), (37, 1), (541, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1210103 : Nat.Prime 1210103 :=
  certifiedPrime 1210103 5 [(2, 1), (605051, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (by norm_num1)
    · exact prime605051
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1212121 : Nat.Prime 1212121 :=
  certifiedPrime 1212121 23 [(2, 3), (3, 2), (5, 1), (7, 1), (13, 1), (37, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1215121 : Nat.Prime 1215121 :=
  certifiedPrime 1215121 7 [(2, 4), (3, 1), (5, 1), (61, 1), (83, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1218121 : Nat.Prime 1218121 :=
  certifiedPrime 1218121 34 [(2, 3), (3, 1), (5, 1), (10151, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime10151
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1221221 : Nat.Prime 1221221 :=
  certifiedPrime 1221221 2 [(2, 2), (5, 1), (7, 1), (11, 1), (13, 1), (61, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1242421 : Nat.Prime 1242421 :=
  certifiedPrime 1242421 6 [(2, 2), (3, 1), (5, 1), (20707, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime20707
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1262621 : Nat.Prime 1262621 :=
  certifiedPrime 1262621 3 [(2, 2), (5, 1), (63131, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime63131
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1272049 : Nat.Prime 1272049 :=
  certifiedPrime 1272049 17 [(2, 4), (3, 1), (26501, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime26501
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1281821 : Nat.Prime 1281821 :=
  certifiedPrime 1281821 3 [(2, 2), (5, 1), (64091, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime64091
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1311131 : Nat.Prime 1311131 :=
  certifiedPrime 1311131 2 [(2, 1), (5, 1), (131113, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime131113
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1333331 : Nat.Prime 1333331 :=
  certifiedPrime 1333331 2 [(2, 1), (5, 1), (151, 1), (883, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1411141 : Nat.Prime 1411141 :=
  certifiedPrime 1411141 2 [(2, 2), (3, 1), (5, 1), (29, 1), (811, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1444441 : Nat.Prime 1444441 :=
  certifiedPrime 1444441 26 [(2, 3), (3, 1), (5, 1), (12037, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime12037
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1551551 : Nat.Prime 1551551 :=
  certifiedPrime 1551551 7 [(2, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1616161 : Nat.Prime 1616161 :=
  certifiedPrime 1616161 17 [(2, 5), (3, 1), (5, 1), (7, 1), (13, 1), (37, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime1640263 : Nat.Prime 1640263 :=
  certifiedPrime 1640263 5 [(2, 1), (3, 1), (13, 1), (17, 1), (1237, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime3343433 : Nat.Prime 3343433 :=
  certifiedPrime 3343433 3 [(2, 3), (181, 1), (2309, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime3353533 : Nat.Prime 3353533 :=
  certifiedPrime 3353533 5 [(2, 2), (3, 1), (7, 1), (13, 1), (37, 1), (83, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime3796277 : Nat.Prime 3796277 :=
  certifiedPrime 3796277 3 [(2, 2), (11, 1), (19, 2), (239, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime6145961 : Nat.Prime 6145961 :=
  certifiedPrime 6145961 6 [(2, 3), (5, 1), (153649, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime153649
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime7722277 : Nat.Prime 7722277 :=
  certifiedPrime 7722277 5 [(2, 2), (3, 1), (643523, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime643523
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime9094409 : Nat.Prime 9094409 :=
  certifiedPrime 9094409 3 [(2, 3), (31, 1), (36671, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime36671
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime11105011 : Nat.Prime 11105011 :=
  certifiedPrime 11105011 7 [(2, 1), (3, 2), (5, 1), (7, 1), (17627, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime17627
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime11217121 : Nat.Prime 11217121 :=
  certifiedPrime 11217121 7 [(2, 5), (3, 1), (5, 1), (23369, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime23369
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime11449441 : Nat.Prime 11449441 :=
  certifiedPrime 11449441 14 [(2, 5), (3, 2), (5, 1), (7951, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime19999999 : Nat.Prime 19999999 :=
  certifiedPrime 19999999 3 [(2, 1), (3, 2), (239, 1), (4649, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100030001 : Nat.Prime 100030001 :=
  certifiedPrime 100030001 3 [(2, 4), (5, 4), (7, 1), (1429, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100050001 : Nat.Prime 100050001 :=
  certifiedPrime 100050001 11 [(2, 4), (3, 1), (5, 5), (23, 1), (29, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100111001 : Nat.Prime 100111001 :=
  certifiedPrime 100111001 3 [(2, 3), (5, 3), (11, 1), (19, 1), (479, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100131001 : Nat.Prime 100131001 :=
  certifiedPrime 100131001 41 [(2, 3), (3, 1), (5, 3), (33377, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime33377
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100161001 : Nat.Prime 100161001 :=
  certifiedPrime 100161001 7 [(2, 3), (3, 2), (5, 3), (31, 1), (359, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100404001 : Nat.Prime 100404001 :=
  certifiedPrime 100404001 14 [(2, 5), (3, 2), (5, 3), (2789, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100656001 : Nat.Prime 100656001 :=
  certifiedPrime 100656001 7 [(2, 7), (3, 3), (5, 3), (233, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100707001 : Nat.Prime 100707001 :=
  certifiedPrime 100707001 7 [(2, 3), (3, 1), (5, 3), (33569, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime33569
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100767001 : Nat.Prime 100767001 :=
  certifiedPrime 100767001 7 [(2, 3), (3, 1), (5, 3), (33589, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime33589
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100888001 : Nat.Prime 100888001 :=
  certifiedPrime 100888001 3 [(2, 6), (5, 3), (12611, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime12611
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime100999001 : Nat.Prime 100999001 :=
  certifiedPrime 100999001 3 [(2, 3), (5, 3), (100999, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime100999
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime101030101 : Nat.Prime 101030101 :=
  certifiedPrime 101030101 6 [(2, 2), (3, 1), (5, 2), (336767, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime336767
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime101060101 : Nat.Prime 101060101 :=
  certifiedPrime 101060101 2 [(2, 2), (3, 2), (5, 2), (112289, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime112289
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime101141101 : Nat.Prime 101141101 :=
  certifiedPrime 101141101 2 [(2, 2), (3, 2), (5, 2), (109, 1), (1031, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime101171101 : Nat.Prime 101171101 :=
  certifiedPrime 101171101 7 [(2, 2), (3, 1), (5, 2), (563, 1), (599, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime101282101 : Nat.Prime 101282101 :=
  certifiedPrime 101282101 2 [(2, 2), (3, 1), (5, 2), (337607, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime337607
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime101292101 : Nat.Prime 101292101 :=
  certifiedPrime 101292101 2 [(2, 2), (5, 2), (7, 1), (13, 1), (11131, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime11131
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime101414101 : Nat.Prime 101414101 :=
  certifiedPrime 101414101 7 [(2, 2), (3, 1), (5, 2), (101, 1), (3347, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime101616101 : Nat.Prime 101616101 :=
  certifiedPrime 101616101 2 [(2, 2), (5, 2), (101, 1), (10061, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime10061
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime101777101 : Nat.Prime 101777101 :=
  certifiedPrime 101777101 6 [(2, 2), (3, 1), (5, 2), (339257, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime339257
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime101999101 : Nat.Prime 101999101 :=
  certifiedPrime 101999101 10 [(2, 2), (3, 1), (5, 2), (7, 1), (48571, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime48571
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime102040201 : Nat.Prime 102040201 :=
  certifiedPrime 102040201 22 [(2, 3), (3, 2), (5, 2), (83, 1), (683, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime102070201 : Nat.Prime 102070201 :=
  certifiedPrime 102070201 22 [(2, 3), (3, 1), (5, 2), (311, 1), (547, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime102202201 : Nat.Prime 102202201 :=
  certifiedPrime 102202201 14 [(2, 3), (3, 2), (5, 2), (56779, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime56779
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime102232201 : Nat.Prime 102232201 :=
  certifiedPrime 102232201 38 [(2, 3), (3, 1), (5, 2), (7, 1), (101, 1), (241, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime102272201 : Nat.Prime 102272201 :=
  certifiedPrime 102272201 6 [(2, 3), (5, 2), (511361, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime511361
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime102343201 : Nat.Prime 102343201 :=
  certifiedPrime 102343201 34 [(2, 5), (3, 1), (5, 2), (42643, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime42643
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime102383201 : Nat.Prime 102383201 :=
  certifiedPrime 102383201 6 [(2, 5), (5, 2), (127979, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime127979
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime102515201 : Nat.Prime 102515201 :=
  certifiedPrime 102515201 6 [(2, 9), (5, 2), (8009, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime102707201 : Nat.Prime 102707201 :=
  certifiedPrime 102707201 3 [(2, 12), (5, 2), (17, 1), (59, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime102808201 : Nat.Prime 102808201 :=
  certifiedPrime 102808201 13 [(2, 3), (3, 1), (5, 2), (11, 1), (37, 1), (421, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime103000301 : Nat.Prime 103000301 :=
  certifiedPrime 103000301 2 [(2, 2), (5, 2), (13, 1), (79231, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime79231
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime103161301 : Nat.Prime 103161301 :=
  certifiedPrime 103161301 10 [(2, 2), (3, 1), (5, 2), (11, 1), (43, 1), (727, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime103212301 : Nat.Prime 103212301 :=
  certifiedPrime 103212301 2 [(2, 2), (3, 1), (5, 2), (149, 1), (2309, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime103303301 : Nat.Prime 103303301 :=
  certifiedPrime 103303301 2 [(2, 2), (5, 2), (1033033, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime1033033
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime103333301 : Nat.Prime 103333301 :=
  certifiedPrime 103333301 2 [(2, 2), (5, 2), (7, 1), (43, 1), (3433, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime103777301 : Nat.Prime 103777301 :=
  certifiedPrime 103777301 2 [(2, 2), (5, 2), (11, 1), (94343, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime94343
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime103939301 : Nat.Prime 103939301 :=
  certifiedPrime 103939301 2 [(2, 2), (5, 2), (23, 1), (45191, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime45191
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime104000401 : Nat.Prime 104000401 :=
  certifiedPrime 104000401 22 [(2, 4), (3, 2), (5, 2), (7, 1), (4127, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime104040401 : Nat.Prime 104040401 :=
  certifiedPrime 104040401 3 [(2, 4), (5, 2), (29, 1), (8969, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime104111401 : Nat.Prime 104111401 :=
  certifiedPrime 104111401 23 [(2, 3), (3, 1), (5, 2), (17, 1), (59, 1), (173, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime104222401 : Nat.Prime 104222401 :=
  certifiedPrime 104222401 11 [(2, 6), (3, 1), (5, 2), (21713, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime21713
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime104949401 : Nat.Prime 104949401 :=
  certifiedPrime 104949401 3 [(2, 3), (5, 2), (409, 1), (1283, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime105121501 : Nat.Prime 105121501 :=
  certifiedPrime 105121501 2 [(2, 2), (3, 1), (5, 3), (11, 1), (23, 1), (277, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime106060601 : Nat.Prime 106060601 :=
  certifiedPrime 106060601 3 [(2, 3), (5, 2), (530303, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime530303
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime106111601 : Nat.Prime 106111601 :=
  certifiedPrime 106111601 6 [(2, 4), (5, 2), (7, 1), (37897, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime37897
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime108101801 : Nat.Prime 108101801 :=
  certifiedPrime 108101801 3 [(2, 3), (5, 2), (540509, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime540509
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime109101901 : Nat.Prime 109101901 :=
  certifiedPrime 109101901 6 [(2, 2), (3, 1), (5, 2), (37, 1), (9829, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime110111011 : Nat.Prime 110111011 :=
  certifiedPrime 110111011 2 [(2, 1), (3, 1), (5, 1), (73, 1), (137, 1), (367, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime110232011 : Nat.Prime 110232011 :=
  certifiedPrime 110232011 2 [(2, 1), (5, 1), (7, 1), (163, 1), (9661, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime110252011 : Nat.Prime 110252011 :=
  certifiedPrime 110252011 7 [(2, 1), (3, 1), (5, 1), (11, 1), (61, 1), (5477, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime110505011 : Nat.Prime 110505011 :=
  certifiedPrime 110505011 7 [(2, 1), (5, 1), (7, 1), (11, 1), (143513, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime143513
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime110909011 : Nat.Prime 110909011 :=
  certifiedPrime 110909011 11 [(2, 1), (3, 1), (5, 1), (31, 2), (3847, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime110999011 : Nat.Prime 110999011 :=
  certifiedPrime 110999011 3 [(2, 1), (3, 1), (5, 1), (311, 1), (11897, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime11897
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime111010111 : Nat.Prime 111010111 :=
  certifiedPrime 111010111 3 [(2, 1), (3, 1), (5, 1), (101, 1), (36637, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime36637
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime111020111 : Nat.Prime 111020111 :=
  certifiedPrime 111020111 11 [(2, 1), (5, 1), (47, 1), (199, 1), (1187, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime111050111 : Nat.Prime 111050111 :=
  certifiedPrime 111050111 14 [(2, 1), (5, 1), (11105011, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime11105011
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime111181111 : Nat.Prime 111181111 :=
  certifiedPrime 111181111 15 [(2, 1), (3, 1), (5, 1), (223, 1), (16619, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime16619
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime111191111 : Nat.Prime 111191111 :=
  certifiedPrime 111191111 13 [(2, 1), (5, 1), (31, 1), (358681, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime358681
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime111515111 : Nat.Prime 111515111 :=
  certifiedPrime 111515111 7 [(2, 1), (5, 1), (7, 1), (101, 1), (15773, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime15773
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime112111211 : Nat.Prime 112111211 :=
  certifiedPrime 112111211 2 [(2, 1), (5, 1), (19, 1), (59, 1), (73, 1), (137, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime112161211 : Nat.Prime 112161211 :=
  certifiedPrime 112161211 2 [(2, 1), (3, 1), (5, 1), (7, 1), (534101, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime534101
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime112171211 : Nat.Prime 112171211 :=
  certifiedPrime 112171211 2 [(2, 1), (5, 1), (11217121, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime11217121
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime112212211 : Nat.Prime 112212211 :=
  certifiedPrime 112212211 2 [(2, 1), (3, 1), (5, 1), (11, 1), (340037, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime340037
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime113616311 : Nat.Prime 113616311 :=
  certifiedPrime 113616311 7 [(2, 1), (5, 1), (2753, 1), (4127, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime113888311 : Nat.Prime 113888311 :=
  certifiedPrime 113888311 3 [(2, 1), (3, 1), (5, 1), (3796277, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime3796277
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime114484411 : Nat.Prime 114484411 :=
  certifiedPrime 114484411 3 [(2, 1), (3, 2), (5, 1), (1272049, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime1272049
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime114494411 : Nat.Prime 114494411 :=
  certifiedPrime 114494411 2 [(2, 1), (5, 1), (11449441, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime11449441
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime114818411 : Nat.Prime 114818411 :=
  certifiedPrime 114818411 6 [(2, 1), (5, 1), (7, 1), (1640263, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime1640263
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime118818811 : Nat.Prime 118818811 :=
  certifiedPrime 118818811 2 [(2, 1), (3, 2), (5, 1), (11, 1), (257, 1), (467, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime121111121 : Nat.Prime 121111121 :=
  certifiedPrime 121111121 3 [(2, 4), (5, 1), (13, 1), (101, 1), (1153, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime122919221 : Nat.Prime 122919221 :=
  certifiedPrime 122919221 2 [(2, 2), (5, 1), (6145961, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime6145961
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime126161621 : Nat.Prime 126161621 :=
  certifiedPrime 126161621 2 [(2, 2), (5, 1), (13, 1), (641, 1), (757, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime126212621 : Nat.Prime 126212621 :=
  certifiedPrime 126212621 3 [(2, 2), (5, 1), (73, 1), (137, 1), (631, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime126616621 : Nat.Prime 126616621 :=
  certifiedPrime 126616621 2 [(2, 2), (3, 1), (5, 1), (13, 1), (271, 1), (599, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime127212721 : Nat.Prime 127212721 :=
  certifiedPrime 127212721 7 [(2, 4), (3, 1), (5, 1), (53, 1), (73, 1), (137, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime127717721 : Nat.Prime 127717721 :=
  certifiedPrime 127717721 6 [(2, 3), (5, 1), (13, 1), (79, 1), (3109, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime128181821 : Nat.Prime 128181821 :=
  certifiedPrime 128181821 2 [(2, 2), (5, 1), (13, 1), (109, 1), (4523, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime131030131 : Nat.Prime 131030131 :=
  certifiedPrime 131030131 2 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (131, 1), (433, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime131111131 : Nat.Prime 131111131 :=
  certifiedPrime 131111131 7 [(2, 1), (3, 1), (5, 1), (101, 1), (43271, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime43271
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime131333131 : Nat.Prime 131333131 :=
  certifiedPrime 131333131 15 [(2, 1), (3, 3), (5, 1), (19, 1), (25601, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime25601
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime133111331 : Nat.Prime 133111331 :=
  certifiedPrime 133111331 2 [(2, 1), (5, 1), (11, 1), (1210103, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime1210103
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime133818331 : Nat.Prime 133818331 :=
  certifiedPrime 133818331 3 [(2, 1), (3, 1), (5, 1), (19, 1), (234769, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime234769
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime139999931 : Nat.Prime 139999931 :=
  certifiedPrime 139999931 2 [(2, 1), (5, 1), (7, 1), (17, 1), (71, 1), (1657, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime141242141 : Nat.Prime 141242141 :=
  certifiedPrime 141242141 3 [(2, 2), (5, 1), (13, 1), (107, 1), (5077, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime181888181 : Nat.Prime 181888181 :=
  certifiedPrime 181888181 2 [(2, 2), (5, 1), (9094409, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime9094409
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime188888881 : Nat.Prime 188888881 :=
  certifiedPrime 188888881 34 [(2, 4), (3, 1), (5, 1), (19, 1), (23, 1), (1801, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime199999991 : Nat.Prime 199999991 :=
  certifiedPrime 199999991 7 [(2, 1), (5, 1), (19999999, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime19999999
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime322323223 : Nat.Prime 322323223 :=
  certifiedPrime 322323223 3 [(2, 1), (3, 1), (13, 2), (41, 1), (7753, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime323232323 : Nat.Prime 323232323 :=
  certifiedPrime 323232323 2 [(2, 1), (7, 2), (17, 1), (194017, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime194017
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime331111133 : Nat.Prime 331111133 :=
  certifiedPrime 331111133 2 [(2, 2), (11, 1), (283, 1), (26591, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime26591
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime355353553 : Nat.Prime 355353553 :=
  certifiedPrime 355353553 5 [(2, 4), (3, 2), (53, 1), (101, 1), (461, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime383838383 : Nat.Prime 383838383 :=
  certifiedPrime 383838383 5 [(2, 1), (43, 1), (733, 1), (6089, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem prime772222277 : Nat.Prime 772222277 :=
  certifiedPrime 772222277 2 [(2, 2), (7, 1), (31, 1), (889657, 1)] (by decide) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact (by norm_num1)
    · exact prime889657
    ) (by decide +kernel)

set_option maxRecDepth 10000 in
private def certified : List {p : ℕ // p.Prime} := [
  ⟨2, by norm_num1⟩,
  ⟨3, by norm_num1⟩,
  ⟨101, by norm_num1⟩,
  ⟨131, by norm_num1⟩,
  ⟨10301, prime10301⟩,
  ⟨10501, prime10501⟩,
  ⟨11311, prime11311⟩,
  ⟨11411, prime11411⟩,
  ⟨13331, prime13331⟩,
  ⟨15551, prime15551⟩,
  ⟨18181, prime18181⟩,
  ⟨32323, prime32323⟩,
  ⟨1003001, prime1003001⟩,
  ⟨1008001, prime1008001⟩,
  ⟨1022201, prime1022201⟩,
  ⟨1028201, prime1028201⟩,
  ⟨1035301, prime1035301⟩,
  ⟨1055501, prime1055501⟩,
  ⟨1114111, prime1114111⟩,
  ⟨1117111, prime1117111⟩,
  ⟨1120211, prime1120211⟩,
  ⟨1123211, prime1123211⟩,
  ⟨1177711, prime1177711⟩,
  ⟨1201021, prime1201021⟩,
  ⟨1212121, prime1212121⟩,
  ⟨1215121, prime1215121⟩,
  ⟨1218121, prime1218121⟩,
  ⟨1221221, prime1221221⟩,
  ⟨1242421, prime1242421⟩,
  ⟨1262621, prime1262621⟩,
  ⟨1281821, prime1281821⟩,
  ⟨1311131, prime1311131⟩,
  ⟨1333331, prime1333331⟩,
  ⟨1411141, prime1411141⟩,
  ⟨1444441, prime1444441⟩,
  ⟨1551551, prime1551551⟩,
  ⟨1616161, prime1616161⟩,
  ⟨3343433, prime3343433⟩,
  ⟨3353533, prime3353533⟩,
  ⟨7722277, prime7722277⟩,
  ⟨100030001, prime100030001⟩,
  ⟨100050001, prime100050001⟩,
  ⟨100111001, prime100111001⟩,
  ⟨100131001, prime100131001⟩,
  ⟨100161001, prime100161001⟩,
  ⟨100404001, prime100404001⟩,
  ⟨100656001, prime100656001⟩,
  ⟨100707001, prime100707001⟩,
  ⟨100767001, prime100767001⟩,
  ⟨100888001, prime100888001⟩,
  ⟨100999001, prime100999001⟩,
  ⟨101030101, prime101030101⟩,
  ⟨101060101, prime101060101⟩,
  ⟨101141101, prime101141101⟩,
  ⟨101171101, prime101171101⟩,
  ⟨101282101, prime101282101⟩,
  ⟨101292101, prime101292101⟩,
  ⟨101414101, prime101414101⟩,
  ⟨101616101, prime101616101⟩,
  ⟨101777101, prime101777101⟩,
  ⟨101999101, prime101999101⟩,
  ⟨102040201, prime102040201⟩,
  ⟨102070201, prime102070201⟩,
  ⟨102202201, prime102202201⟩,
  ⟨102232201, prime102232201⟩,
  ⟨102272201, prime102272201⟩,
  ⟨102343201, prime102343201⟩,
  ⟨102383201, prime102383201⟩,
  ⟨102515201, prime102515201⟩,
  ⟨102707201, prime102707201⟩,
  ⟨102808201, prime102808201⟩,
  ⟨103000301, prime103000301⟩,
  ⟨103161301, prime103161301⟩,
  ⟨103212301, prime103212301⟩,
  ⟨103303301, prime103303301⟩,
  ⟨103333301, prime103333301⟩,
  ⟨103777301, prime103777301⟩,
  ⟨103939301, prime103939301⟩,
  ⟨104000401, prime104000401⟩,
  ⟨104040401, prime104040401⟩,
  ⟨104111401, prime104111401⟩,
  ⟨104222401, prime104222401⟩,
  ⟨104949401, prime104949401⟩,
  ⟨105121501, prime105121501⟩,
  ⟨106060601, prime106060601⟩,
  ⟨106111601, prime106111601⟩,
  ⟨108101801, prime108101801⟩,
  ⟨109101901, prime109101901⟩,
  ⟨110111011, prime110111011⟩,
  ⟨110232011, prime110232011⟩,
  ⟨110252011, prime110252011⟩,
  ⟨110505011, prime110505011⟩,
  ⟨110909011, prime110909011⟩,
  ⟨110999011, prime110999011⟩,
  ⟨111010111, prime111010111⟩,
  ⟨111020111, prime111020111⟩,
  ⟨111050111, prime111050111⟩,
  ⟨111181111, prime111181111⟩,
  ⟨111191111, prime111191111⟩,
  ⟨111515111, prime111515111⟩,
  ⟨112111211, prime112111211⟩,
  ⟨112161211, prime112161211⟩,
  ⟨112171211, prime112171211⟩,
  ⟨112212211, prime112212211⟩,
  ⟨113616311, prime113616311⟩,
  ⟨113888311, prime113888311⟩,
  ⟨114484411, prime114484411⟩,
  ⟨114494411, prime114494411⟩,
  ⟨114818411, prime114818411⟩,
  ⟨118818811, prime118818811⟩,
  ⟨121111121, prime121111121⟩,
  ⟨122919221, prime122919221⟩,
  ⟨126161621, prime126161621⟩,
  ⟨126212621, prime126212621⟩,
  ⟨126616621, prime126616621⟩,
  ⟨127212721, prime127212721⟩,
  ⟨127717721, prime127717721⟩,
  ⟨128181821, prime128181821⟩,
  ⟨131030131, prime131030131⟩,
  ⟨131111131, prime131111131⟩,
  ⟨131333131, prime131333131⟩,
  ⟨133111331, prime133111331⟩,
  ⟨133818331, prime133818331⟩,
  ⟨139999931, prime139999931⟩,
  ⟨141242141, prime141242141⟩,
  ⟨181888181, prime181888181⟩,
  ⟨188888881, prime188888881⟩,
  ⟨199999991, prime199999991⟩,
  ⟨322323223, prime322323223⟩,
  ⟨323232323, prime323232323⟩,
  ⟨331111133, prime331111133⟩,
  ⟨355353553, prime355353553⟩,
  ⟨383838383, prime383838383⟩,
  ⟨772222277, prime772222277⟩]

set_option maxRecDepth 10000 in
private theorem twin_primes : ∀ r ∈ twins, r.2.1.Prime ∧ r.2.2.Prime := by
  let ps := certified.map Subtype.val
  have recorded : twins.all (fun r => ps.contains r.2.1 && ps.contains r.2.2) = true := by
    decide +kernel
  have checked {n : ℕ} (h : n ∈ ps) : n.Prime := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    exact q.property
  intro r hr
  have hp := List.all_eq_true.mp recorded _ hr
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hp
  exact ⟨checked hp.1, checked hp.2⟩

end OMA.CryptarithmSmall

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_oeis_a376118_R2.H1 := by
  apply OMA.R_oeis_a376118_R2.verify_short OMA.CryptarithmSmall.twins OMA.CryptarithmSmall.zeroShapes
  · exact OMA.CryptarithmSmall.twin_primes
  · decide +kernel
  · decide +kernel
  · decide +kernel
