import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R2.H2.R1.H2.R1
-- Credit: @muhuuh

/-!
The class `a ≡ 104 (mod 208)` of `a = v₂(n)` is empty. Then `2 ^ 104 + 1 ∣ 2 ^ a + 1`, and
`2 ^ 104 + 1 = 257 * c₁` with `c₁ = 78919881726271091143763623681` prime. The successors form a
Cunningham chain: `c₁ + 1 = 2 c₂`, `c₂ + 1 = 2 c₃`, `c₃ + 1 = 2 c₄`, all four prime (Lucas
certificates; `cᵢ - 1` factors over primes up to `22253377`). So `c₁, …, c₄` are simple primes of
`n`. Finally `c₄ + 1 = 2 * 11 * 18457 * 24294761819324243556203`, so `18457` is a simple prime of `n`
as well, and `11` divides both `c₄ + 1` and `18457 + 1`: two different members share the factor
`11` of their successors, which unitary perfection forbids.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_c1 : Nat.Prime 78919881726271091143763623681 := by
  refine lucas_primality 78919881726271091143763623681 (47 : ZMod 78919881726271091143763623681) ?_ (fun q hq hd => ?_)
  · rw [show 78919881726271091143763623681 - 1 = 78919881726271091143763623680 from by norm_num]
    reduce_mod_char
  · have e : 78919881726271091143763623681 - 1 = [2 ^ 8, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 17 ^ 1, 97 ^ 1, 193 ^ 1, 241 ^ 1, 673 ^ 1, 65537 ^ 1, 22253377 ^ 1].prod := by
      norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 2 = 39459940863135545571881811840 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 39459940863135545571881811840 = ((78919881726271091143763623680 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 3 = 26306627242090363714587874560 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 26306627242090363714587874560 = ((8214642464917845850339246354 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 5 = 15783976345254218228752724736 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 15783976345254218228752724736 = ((31854139748206241317368478197 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 7 = 11274268818038727306251946240 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 11274268818038727306251946240 = ((21302793566101981363153694503 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 13 = 6070760132790083934135663360 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 6070760132790083934135663360 = ((78919881726271090044251995905 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 17 = 4642345983898299479044919040 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 4642345983898299479044919040 = ((39535619060177055188489950195 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 97 = 813607028105887537564573440 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 813607028105887537564573440 = ((51697113434694986693332778386 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 193 = 408911304281197363439189760 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 408911304281197363439189760 = ((48743744806705915190953386915 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 241 = 327468388905689174870388480 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 327468388905689174870388480 = ((76946074205182011108173878933 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 673 = 117265797513032824879292160 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 117265797513032824879292160 = ((39595816621489989450750861552 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 65537 = 1204203453412134994640640 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 1204203453412134994640640 = ((62084221376730397287934025095 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 22253377 = 3546422717157539331840 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 3546422717157539331840 = ((28547152273361814519905640550 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_c2 : Nat.Prime 39459940863135545571881811841 := by
  refine lucas_primality 39459940863135545571881811841 (23 : ZMod 39459940863135545571881811841) ?_ (fun q hq hd => ?_)
  · rw [show 39459940863135545571881811841 - 1 = 39459940863135545571881811840 from by norm_num]
    reduce_mod_char
  · have e : 39459940863135545571881811841 - 1 = [2 ^ 7, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 17 ^ 1, 97 ^ 1, 193 ^ 1, 241 ^ 1, 673 ^ 1, 65537 ^ 1, 22253377 ^ 1].prod := by
      norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 2 = 19729970431567772785940905920 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 19729970431567772785940905920 = ((39459940863135545571881811840 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 3 = 13153313621045181857293937280 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 13153313621045181857293937280 = ((39217345858976652508074178636 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 5 = 7891988172627109114376362368 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 7891988172627109114376362368 = ((20380168119287385906301143989 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 7 = 5637134409019363653125973120 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 5637134409019363653125973120 = ((13380944174232866041095229720 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 13 = 3035380066395041967067831680 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 3035380066395041967067831680 = ((24745956665057359303134273624 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 17 = 2321172991949149739522459520 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 2321172991949149739522459520 = ((9184356594572997438725056611 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 97 = 406803514052943768782286720 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 406803514052943768782286720 = ((4114705258024739740005425002 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 193 = 204455652140598681719594880 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 204455652140598681719594880 = ((15666056825064694354548227679 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 241 = 163734194452844587435194240 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 163734194452844587435194240 = ((14089849546075145621943352980 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 673 = 58632898756516412439646080 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 58632898756516412439646080 = ((8813390274325502539643483010 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 65537 = 602101726706067497320320 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 602101726706067497320320 = ((7728550258037527879866018562 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 22253377 = 1773211358578769665920 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 1773211358578769665920 = ((2059565084969888498130179539 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_c3 : Nat.Prime 19729970431567772785940905921 := by
  refine lucas_primality 19729970431567772785940905921 (22 : ZMod 19729970431567772785940905921) ?_ (fun q hq hd => ?_)
  · rw [show 19729970431567772785940905921 - 1 = 19729970431567772785940905920 from by norm_num]
    reduce_mod_char
  · have e : 19729970431567772785940905921 - 1 = [2 ^ 6, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 17 ^ 1, 97 ^ 1, 193 ^ 1, 241 ^ 1, 673 ^ 1, 65537 ^ 1, 22253377 ^ 1].prod := by
      norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 2 = 9864985215783886392970452960 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 9864985215783886392970452960 = ((19729970431567772785940905920 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 3 = 6576656810522590928646968640 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 6576656810522590928646968640 = ((9622386831297383732792173527 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 5 = 3945994086313554557188181184 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 3945994086313554557188181184 = ((6913475373460510520722007056 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 7 = 2818567204509681826562986560 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 2818567204509681826562986560 = ((14292593964574779767895659196 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 13 = 1517690033197520983533915840 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 1517690033197520983533915840 = ((9431147359863237225918603695 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 17 = 1160586495974574869761229760 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 1160586495974574869761229760 = ((15914327967838321037169770649 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 97 = 203401757026471884391143360 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 203401757026471884391143360 = ((15619466099747315215999803101 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 193 = 102227826070299340859797440 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 102227826070299340859797440 = ((17324429200036549644466141513 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 241 = 81867097226422293717597120 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 81867097226422293717597120 = ((2285300649970218387238211418 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 673 = 29316449378258206219823040 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 29316449378258206219823040 = ((15657842976115509111525984398 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 65537 = 301050863353033748660160 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 301050863353033748660160 = ((18678769332342394453315266862 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 22253377 = 886605679289384832960 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 886605679289384832960 = ((5159055463131104032371628220 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_c4 : Nat.Prime 9864985215783886392970452961 := by
  refine lucas_primality 9864985215783886392970452961 (22 : ZMod 9864985215783886392970452961) ?_ (fun q hq hd => ?_)
  · rw [show 9864985215783886392970452961 - 1 = 9864985215783886392970452960 from by norm_num]
    reduce_mod_char
  · have e : 9864985215783886392970452961 - 1 = [2 ^ 5, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 17 ^ 1, 97 ^ 1, 193 ^ 1, 241 ^ 1, 673 ^ 1, 65537 ^ 1, 22253377 ^ 1].prod := by
      norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 2 = 4932492607891943196485226480 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 4932492607891943196485226480 = ((9864985215783886392970452960 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 3 = 3288328405261295464323484320 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 3288328405261295464323484320 = ((1370950800923509901867947876 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 5 = 1972997043156777278594090592 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 1972997043156777278594090592 = ((2306205942038158337588354256 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 7 = 1409283602254840913281493280 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 1409283602254840913281493280 = ((6694988963205026561048928318 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 13 = 758845016598760491766957920 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 758845016598760491766957920 = ((189032893469805174127725152 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 17 = 580293247987287434880614880 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 580293247987287434880614880 = ((534236587989126161303339127 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 97 = 101700878513235942195571680 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 101700878513235942195571680 = ((9465594342738468873431350388 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 193 = 51113913035149670429898720 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 51113913035149670429898720 = ((9596057805721895791066337269 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 241 = 40933548613211146858798560 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 40933548613211146858798560 = ((8621503188500762433696094400 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 673 = 14658224689129103109911520 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 14658224689129103109911520 = ((2426402769772901353903747413 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 65537 = 150525431676516874330080 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 150525431676516874330080 = ((9630190872468189644976636103 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 22253377 = 443302839644692416480 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 443302839644692416480 = ((6963457736354780959136908660 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ _ _ _ _ _ _ _ h13
  exfalso
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : (257 : ℕ).Prime := by norm_num
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn hzmem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨successor, root, collide, _, _, _, _, _⟩ := facts hP hK balance
  have hmod : padicValNat 2 n % (2 * 104) = 104 := by omega
  have hpow := one_add_pow_dvd_of_odd_mul (z := 2) hmod
  have h1 := root 78919881726271091143763623681 prime_c1 (by decide) (by decide)
    (by rw [add_comm (2 ^ padicValNat 2 n) 1]; exact (by decide : 78919881726271091143763623681 ∣ 1 + 2 ^ 104).trans hpow)
  have h2 := successor 39459940863135545571881811841 prime_c2 (by decide) (by decide) _ h1 (by decide)
  have h3 := successor 19729970431567772785940905921 prime_c3 (by decide) (by decide) _ h2 (by decide)
  have h4 := successor 9864985215783886392970452961 prime_c4 (by decide) (by decide) _ h3 (by decide)
  have h5 := successor 18457 (by norm_num) (by decide) (by decide) _ h4 (by decide)
  exact absurd (collide 11 (by norm_num) (by decide) (by decide) _ h4 _ h5 (by decide) (by decide))
    (by decide)
