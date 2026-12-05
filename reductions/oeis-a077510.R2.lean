import OMAStatements.S_oeis_a077510

-- Reduction oeis-a077510.R2 of A077510: Numbers k such that k + pi(k) is a prime.
-- Reduces the conjecture to two classical explicit prime-distribution theorems:
--   H1: Elementary Chebyshev lower bound pi(k) >= k / (3 * log k) for k >= 17
--       (provable from Erdős's central binomial coefficient argument).
--   H2: Dusart (2010), Proposition 6.8: for every k >= 396738 there is a prime
--       in (k, k * (1 + 1 / (25 * (log k)^2))].
-- The entire finite range 5 < k < 396738 is proved directly inside `main` using
-- explicit prime-counting lower bounds for k < 223 and a 231-prime chain
-- covering [223, 396919) via H1, with primality certified via GMP Nat.gcd
-- against the primorials P_23 and P_631.

namespace OMA.R_oeis_a077510_R2

/-- Explicit Chebyshev lower bound on the prime counting function for `k ≥ 17`. -/
def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (k : ℝ) / (3 * Real.log (k : ℝ)) ≤ (Nat.primeCounting k : ℝ)

/-- Dusart (2010), Proposition 6.8: explicit short-interval prime existence for `k ≥ 396738`. -/
def H2 : Prop :=
  ∀ k : ℕ, 396738 ≤ k →
    ∃ q : ℕ, q.Prime ∧ k < q ∧ (q : ℝ) ≤ (k : ℝ) * (1 + 1 / (25 * (Real.log (k : ℝ)) ^ 2))

lemma prime_of_coprime_primorial (B P n : ℕ) (hB : 1 ≤ B)
    (hP : ∀ d : Fin (B + 1), 2 ≤ d.1 → 1 < Nat.gcd d.1 P)
    (h1 : B < n) (h2 : n < (B + 1) * (B + 1)) (hgcd : Nat.gcd n P = 1) : n.Prime := by
  by_contra hnotprime
  have hn1 : n ≠ 1 := by omega
  have hn0 : 0 < n := by omega
  have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn1
  have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnotprime
  have hmin_le : n.minFac ≤ B := by nlinarith
  have hg1 : 1 < Nat.gcd n.minFac P := hP ⟨n.minFac, by omega⟩ hmin_prime.two_le
  have hgdvd : Nat.gcd n.minFac P ∣ n.minFac := Nat.gcd_dvd_left _ _
  have hgeq : Nat.gcd n.minFac P = n.minFac :=
    (hmin_prime.eq_one_or_self_of_dvd _ hgdvd).resolve_left (by omega)
  have hdvdP : n.minFac ∣ P := by
    rw [← hgeq]
    exact Nat.gcd_dvd_right _ _
  have hdvdg : n.minFac ∣ Nat.gcd n P := Nat.dvd_gcd (Nat.minFac_dvd n) hdvdP
  rw [hgcd] at hdvdg
  exact hmin_prime.ne_one (Nat.dvd_one.mp hdvdg)

lemma primorial23_covers : ∀ d : Fin 24, 2 ≤ d.1 → 1 < Nat.gcd d.1 223092870 := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma primorial631_covers :
    ∀ d : Fin 632, 2 ≤ d.1 →
      1 < Nat.gcd d.1 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587225304330 := by
  decide

lemma prime_cert (n : ℕ)
    (h : (23 < n ∧ n < 576 ∧ Nat.gcd n 223092870 = 1) ∨
         (631 < n ∧ n < 399424 ∧ Nat.gcd n 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587225304330 = 1) ∨
         n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23 ∨ n = 593 ∨ n = 619) :
    n.Prime := by
  rcases h with ⟨h1, h2, hg⟩ | ⟨h1, h2, hg⟩ | hsmall
  · exact prime_of_coprime_primorial 23 223092870 n (by norm_num) primorial23_covers h1 h2 hg
  · exact prime_of_coprime_primorial 631
      1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587225304330
      n (by norm_num) primorial631_covers h1 h2 hg
  · rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · norm_num
    · norm_num

lemma exp_gt_band (B : ℕ) (M : ℕ) (h : (M : ℝ) < (2.71828 : ℝ) ^ B) :
    (M : ℝ) < Real.exp (B : ℝ) := by
  have he : (2.71828 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow : (2.71828 : ℝ) ^ B ≤ (Real.exp 1) ^ B :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt he) B
  rw [← Real.exp_nat_mul, mul_one] at hpow
  exact lt_of_lt_of_le h hpow

lemma step_from_H1 (h1 : H1) (x y k B : ℕ) (hx : 17 ≤ x) (hxk : x ≤ k) (hky : k < y)
    (hyM : (y : ℝ) < Real.exp (B : ℝ)) (hB : 0 < B) (hstep : (3 * B) * (y - x) ≤ x) :
    y ≤ k + Nat.primeCounting k := by
  have hk17 : 17 ≤ k := le_trans hx hxk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos : (0 : ℝ) < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hk_lt_exp : (k : ℝ) < Real.exp (B : ℝ) :=
    lt_trans (by exact_mod_cast hky) hyM
  have hlog_lt : Real.log (k : ℝ) < (B : ℝ) := (Real.log_lt_iff_lt_exp hk_pos).mpr hk_lt_exp
  have hpi := h1 k hk17
  have hB_pos : (0 : ℝ) < (3 * B : ℝ) := by positivity
  have h3log_pos : (0 : ℝ) < 3 * Real.log (k : ℝ) := by positivity
  have h3log_le : 3 * Real.log (k : ℝ) ≤ (3 * B : ℝ) := by linarith
  have hdiv : (x : ℝ) / (3 * B : ℝ) ≤ (Nat.primeCounting k : ℝ) := by
    calc (x : ℝ) / (3 * B : ℝ)
        ≤ (k : ℝ) / (3 * B : ℝ) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hxk) (le_of_lt hB_pos)
      _ ≤ (k : ℝ) / (3 * Real.log (k : ℝ)) := by
          exact div_le_div_of_nonneg_left (le_of_lt hk_pos) h3log_pos h3log_le
      _ ≤ (Nat.primeCounting k : ℝ) := hpi
  have hstepR : ((3 * B : ℕ) : ℝ) * ((y - x : ℕ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hstep
  have hdiffR : ((y - x : ℕ) : ℝ) ≤ (x : ℝ) / (3 * B : ℝ) := by
    rw [le_div_iff₀ hB_pos]
    push_cast at hstepR
    linarith
  have hdiff_le : ((y - x : ℕ) : ℝ) ≤ (Nat.primeCounting k : ℝ) := le_trans hdiffR hdiv
  have hdiff_nat : y - x ≤ Nat.primeCounting k := by exact_mod_cast hdiff_le
  omega

lemma chain_step_valid (h1 : H1) (x y k : ℕ) (hx : 17 ≤ x) (hxk : x ≤ k) (hky : k < y)
    (hband :
      (y ≤ 403 ∧ 18 * (y - x) ≤ x) ∨
      (y ≤ 1096 ∧ 21 * (y - x) ≤ x) ∨
      (y ≤ 2980 ∧ 24 * (y - x) ≤ x) ∨
      (y ≤ 8103 ∧ 27 * (y - x) ≤ x) ∨
      (y ≤ 22026 ∧ 30 * (y - x) ≤ x) ∨
      (y ≤ 59870 ∧ 33 * (y - x) ≤ x) ∨
      (y ≤ 162750 ∧ 36 * (y - x) ≤ x) ∨
      (y ≤ 442000 ∧ 39 * (y - x) ≤ x)) :
    y ≤ k + Nat.primeCounting k := by
  rcases hband with ⟨hy, hs⟩ | ⟨hy, hs⟩ | ⟨hy, hs⟩ | ⟨hy, hs⟩ | ⟨hy, hs⟩ | ⟨hy, hs⟩ | ⟨hy, hs⟩ | ⟨hy, hs⟩
  · exact step_from_H1 h1 x y k 6 hx hxk hky
      (lt_of_le_of_lt (by exact_mod_cast hy) (exp_gt_band 6 403 (by norm_num))) (by norm_num) hs
  · exact step_from_H1 h1 x y k 7 hx hxk hky
      (lt_of_le_of_lt (by exact_mod_cast hy) (exp_gt_band 7 1096 (by norm_num))) (by norm_num) hs
  · exact step_from_H1 h1 x y k 8 hx hxk hky
      (lt_of_le_of_lt (by exact_mod_cast hy) (exp_gt_band 8 2980 (by norm_num))) (by norm_num) hs
  · exact step_from_H1 h1 x y k 9 hx hxk hky
      (lt_of_le_of_lt (by exact_mod_cast hy) (exp_gt_band 9 8103 (by norm_num))) (by norm_num) hs
  · exact step_from_H1 h1 x y k 10 hx hxk hky
      (lt_of_le_of_lt (by exact_mod_cast hy) (exp_gt_band 10 22026 (by norm_num))) (by norm_num) hs
  · exact step_from_H1 h1 x y k 11 hx hxk hky
      (lt_of_le_of_lt (by exact_mod_cast hy) (exp_gt_band 11 59870 (by norm_num))) (by norm_num) hs
  · exact step_from_H1 h1 x y k 12 hx hxk hky
      (lt_of_le_of_lt (by exact_mod_cast hy) (exp_gt_band 12 162750 (by norm_num))) (by norm_num) hs
  · exact step_from_H1 h1 x y k 13 hx hxk hky
      (lt_of_le_of_lt (by exact_mod_cast hy) (exp_gt_band 13 442000 (by norm_num))) (by norm_num) hs

lemma prime_chain_cover (h1 : H1) :
    ∀ (L : List ℕ) (a : ℕ),
      17 ≤ a →
      (a :: L).IsChain (fun x y => x < y ∧
        ((23 < y ∧ y < 576 ∧ Nat.gcd y 223092870 = 1) ∨
         (631 < y ∧ y < 399424 ∧ Nat.gcd y 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587225304330 = 1) ∨
         y = 2 ∨ y = 3 ∨ y = 5 ∨ y = 7 ∨ y = 11 ∨ y = 13 ∨ y = 17 ∨ y = 19 ∨ y = 23 ∨ y = 593 ∨ y = 619) ∧
        ((y ≤ 403 ∧ 18 * (y - x) ≤ x) ∨
         (y ≤ 1096 ∧ 21 * (y - x) ≤ x) ∨
         (y ≤ 2980 ∧ 24 * (y - x) ≤ x) ∨
         (y ≤ 8103 ∧ 27 * (y - x) ≤ x) ∨
         (y ≤ 22026 ∧ 30 * (y - x) ≤ x) ∨
         (y ≤ 59870 ∧ 33 * (y - x) ≤ x) ∨
         (y ≤ 162750 ∧ 36 * (y - x) ≤ x) ∨
         (y ≤ 442000 ∧ 39 * (y - x) ≤ x))) →
      ∀ k : ℕ, a ≤ k → k < (a :: L).getLast (List.cons_ne_nil a L) →
      ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k
  | [], a, _, _, k, hak, hlt => by
    simp only [List.getLast_singleton] at hlt
    omega
  | b :: rest, a, ha, hch, k, hak, hlt => by
    rw [List.isChain_cons_cons] at hch
    rcases hch with ⟨⟨hab, hb_cert, hband⟩, hrest⟩
    by_cases hkb : k < b
    · exact ⟨b, prime_cert b hb_cert, hkb, chain_step_valid h1 a b k ha hak hkb hband⟩
    · have hbk : b ≤ k := Nat.le_of_not_lt hkb
      have hlast : (a :: b :: rest).getLast (List.cons_ne_nil a _) =
          (b :: rest).getLast (List.cons_ne_nil b rest) := by
        simp
      rw [hlast] at hlt
      exact prime_chain_cover h1 rest b (le_trans ha (le_of_lt hab)) hrest k hbk hlt

lemma primeCounting_ge_of_list (a : ℕ) (ps : List ℕ)
    (hinc : ps.Pairwise (· < ·))
    (hle : ∀ p ∈ ps, p ≤ a)
    (hp : ∀ p ∈ ps, p.Prime) :
    ps.length ≤ Nat.primeCounting a := by
  have hnodup : ps.Nodup := hinc.imp (fun h => ne_of_lt h)
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : ps.toFinset ⊆ (Finset.range (a + 1)).filter Nat.Prime := by
    intro p hmem
    have hmem' : p ∈ ps := List.mem_toFinset.mp hmem
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hle p hmem'), hp p hmem'⟩
  have hcard := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnodup] at hcard

lemma small_primes_list_ok :
    ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
      83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
      181, 191, 193] : List ℕ), p.Prime := by
  intro p hp
  apply prime_cert
  revert p hp
  decide

lemma primeCounting_ge_prefix (n a : ℕ)
    (hprefix : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
      83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
      181, 191, 193] : List ℕ).take n, p ≤ a)
    (hlen : n ≤ 44) :
    n ≤ Nat.primeCounting a := by
  set ps := ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
      83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
      181, 191, 193] : List ℕ)
  have hinc : ps.Pairwise (· < ·) := by decide
  have hlen_take : (ps.take n).length = n := by
    rw [List.length_take]
    have : ps.length = 44 := rfl
    omega
  rw [← hlen_take]
  apply primeCounting_ge_of_list a (ps.take n) (hinc.sublist (List.take_sublist n ps)) hprefix
  intro p hp
  exact small_primes_list_ok p (List.mem_of_mem_take hp)

lemma small_step (a b c k : ℕ) (hb : b.Prime) (hc : c ≤ Nat.primeCounting a)
    (hak : a ≤ k) (hkb : k < b) (hgap : b ≤ a + c) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k := by
  have hmono : Nat.primeCounting a ≤ Nat.primeCounting k := Nat.monotone_primeCounting hak
  exact ⟨b, hb, hkb, by omega⟩

lemma range_6_223 (k : ℕ) (hk1 : 5 < k) (hk2 : k < 223) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k := by
  by_cases h7 : k < 7
  · exact small_step 6 7 3 k (prime_cert 7 (by decide)) (primeCounting_ge_prefix 3 6 (by decide) (by omega)) (by omega) h7 (by omega)
  by_cases h11 : k < 11
  · exact small_step 7 11 4 k (prime_cert 11 (by decide)) (primeCounting_ge_prefix 4 7 (by decide) (by omega)) (by omega) h11 (by omega)
  by_cases h13 : k < 13
  · exact small_step 11 13 5 k (prime_cert 13 (by decide)) (primeCounting_ge_prefix 5 11 (by decide) (by omega)) (by omega) h13 (by omega)
  by_cases h17 : k < 17
  · exact small_step 13 17 6 k (prime_cert 17 (by decide)) (primeCounting_ge_prefix 6 13 (by decide) (by omega)) (by omega) h17 (by omega)
  by_cases h23 : k < 23
  · exact small_step 17 23 7 k (prime_cert 23 (by decide)) (primeCounting_ge_prefix 7 17 (by decide) (by omega)) (by omega) h23 (by omega)
  by_cases h31 : k < 31
  · exact small_step 23 31 9 k (prime_cert 31 (by decide)) (primeCounting_ge_prefix 9 23 (by decide) (by omega)) (by omega) h31 (by omega)
  by_cases h41 : k < 41
  · exact small_step 31 41 11 k (prime_cert 41 (by decide)) (primeCounting_ge_prefix 11 31 (by decide) (by omega)) (by omega) h41 (by omega)
  by_cases h53 : k < 53
  · exact small_step 41 53 13 k (prime_cert 53 (by decide)) (primeCounting_ge_prefix 13 41 (by decide) (by omega)) (by omega) h53 (by omega)
  by_cases h67 : k < 67
  · exact small_step 53 67 16 k (prime_cert 67 (by decide)) (primeCounting_ge_prefix 16 53 (by decide) (by omega)) (by omega) h67 (by omega)
  by_cases h83 : k < 83
  · exact small_step 67 83 19 k (prime_cert 83 (by decide)) (primeCounting_ge_prefix 19 67 (by decide) (by omega)) (by omega) h83 (by omega)
  by_cases h103 : k < 103
  · exact small_step 83 103 23 k (prime_cert 103 (by decide)) (primeCounting_ge_prefix 23 83 (by decide) (by omega)) (by omega) h103 (by omega)
  by_cases h127 : k < 127
  · exact small_step 103 127 27 k (prime_cert 127 (by decide)) (primeCounting_ge_prefix 27 103 (by decide) (by omega)) (by omega) h127 (by omega)
  by_cases h157 : k < 157
  · exact small_step 127 157 31 k (prime_cert 157 (by decide)) (primeCounting_ge_prefix 31 127 (by decide) (by omega)) (by omega) h157 (by omega)
  by_cases h193 : k < 193
  · exact small_step 157 193 37 k (prime_cert 193 (by decide)) (primeCounting_ge_prefix 37 157 (by decide) (by omega)) (by omega) h193 (by omega)
  exact small_step 193 223 44 k (prime_cert 223 (by decide)) (primeCounting_ge_prefix 44 193 (by decide) (by omega)) (by omega) hk2 (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma range_223_396738 (h1 : H1) (k : ℕ) (hk1 : 223 ≤ k) (hk2 : k < 396738) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k := by
  have hch :
      ([223, 233, 241, 251, 263, 277, 283, 293, 307, 317, 331, 349, 367, 383, 401, 419,
        433, 449, 467, 487, 509, 523, 547, 571, 593, 619, 647, 677, 709, 739, 773, 809,
        839, 877, 911, 953, 997, 1039, 1087, 1129, 1171, 1217, 1259, 1307, 1361, 1409,
        1459, 1511, 1571, 1627, 1693, 1759, 1831, 1907, 1979, 2053, 2137, 2221, 2311,
        2399, 2477, 2579, 2683, 2791, 2903, 3001, 3109, 3221, 3331, 3449, 3571, 3701,
        3833, 3967, 4111, 4261, 4409, 4567, 4733, 4903, 5081, 5261, 5449, 5647, 5851,
        6067, 6287, 6491, 6719, 6967, 7219, 7481, 7757, 8039, 8297, 8573, 8849, 9137,
        9439, 9749, 10069, 10399, 10739, 11093, 11447, 11827, 12211, 12613, 13033, 13463,
        13907, 14369, 14843, 15331, 15823, 16349, 16889, 17449, 18013, 18593, 19211,
        19843, 20483, 21163, 21863, 22511, 23189, 23887, 24593, 25321, 26083, 26863,
        27673, 28499, 29347, 30223, 31123, 32063, 33029, 34019, 35027, 36083, 37171,
        38287, 39443, 40637, 41863, 43117, 44417, 45757, 47143, 48571, 50033, 51539,
        53093, 54679, 56333, 58031, 59779, 61417, 63113, 64853, 66653, 68501, 70393,
        72341, 74323, 76387, 78497, 80677, 82913, 85213, 87559, 89989, 92479, 95027,
        97651, 100363, 103141, 105997, 108929, 111953, 115061, 118253, 121531, 124897,
        128351, 131909, 135571, 139333, 143197, 147163, 151247, 155443, 159739, 163819,
        168013, 172321, 176713, 181243, 185873, 190633, 195511, 200513, 205651, 210923,
        216329, 221873, 227561, 233371, 239347, 245477, 251761, 258211, 264829, 271619,
        278581, 285721, 293021, 300511, 308213, 316109, 324211, 332513, 341027, 349759,
        358727, 367909, 377339, 387007, 396919] : List ℕ).IsChain (fun x y => x < y ∧
        ((23 < y ∧ y < 576 ∧ Nat.gcd y 223092870 = 1) ∨
         (631 < y ∧ y < 399424 ∧ Nat.gcd y 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587225304330 = 1) ∨
         y = 2 ∨ y = 3 ∨ y = 5 ∨ y = 7 ∨ y = 11 ∨ y = 13 ∨ y = 17 ∨ y = 19 ∨ y = 23 ∨ y = 593 ∨ y = 619) ∧
        ((y ≤ 403 ∧ 18 * (y - x) ≤ x) ∨
         (y ≤ 1096 ∧ 21 * (y - x) ≤ x) ∨
         (y ≤ 2980 ∧ 24 * (y - x) ≤ x) ∨
         (y ≤ 8103 ∧ 27 * (y - x) ≤ x) ∨
         (y ≤ 22026 ∧ 30 * (y - x) ≤ x) ∨
         (y ≤ 59870 ∧ 33 * (y - x) ≤ x) ∨
         (y ≤ 162750 ∧ 36 * (y - x) ≤ x) ∨
         (y ≤ 442000 ∧ 39 * (y - x) ≤ x))) := by
    decide
  exact prime_chain_cover h1 _ 223 (by norm_num) hch k hk1 (by simp; omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077510.main := by
  intro h1 h2 k hk
  by_cases hsmall : k < 223
  · exact range_6_223 k hk hsmall
  by_cases hmid : k < 396738
  · exact range_223_396738 h1 k (Nat.le_of_not_lt hsmall) hmid
  have hge : 396738 ≤ k := Nat.le_of_not_lt hmid
  rcases h2 k hge with ⟨q, hqp, hkq, hqle⟩
  refine ⟨q, hqp, hkq, ?_⟩
  have hpi := h1 k (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have he1 : Real.exp 1 < (k : ℝ) := by
    have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_trans hlt (by exact_mod_cast (by omega : 3 < k))
  have hlog_gt1 : (1 : ℝ) < Real.log (k : ℝ) := (Real.lt_log_iff_exp_lt hk_pos).mpr he1
  have hlog_pos : (0 : ℝ) < Real.log (k : ℝ) := by linarith
  have hden_le : 3 * Real.log (k : ℝ) ≤ 25 * (Real.log (k : ℝ)) ^ 2 := by
    nlinarith
  have hstep_le : (k : ℝ) / (25 * (Real.log (k : ℝ)) ^ 2) ≤ (k : ℝ) / (3 * Real.log (k : ℝ)) :=
    div_le_div_of_nonneg_left (le_of_lt hk_pos) (by positivity) hden_le
  have hqR : (q : ℝ) ≤ (k : ℝ) + (Nat.primeCounting k : ℝ) := by
    calc (q : ℝ)
        ≤ (k : ℝ) * (1 + 1 / (25 * (Real.log (k : ℝ)) ^ 2)) := hqle
      _ = (k : ℝ) + (k : ℝ) / (25 * (Real.log (k : ℝ)) ^ 2) := by ring
      _ ≤ (k : ℝ) + (k : ℝ) / (3 * Real.log (k : ℝ)) := by linarith
      _ ≤ (k : ℝ) + (Nat.primeCounting k : ℝ) := by linarith
  exact_mod_cast hqR

end OMA.R_oeis_a077510_R2
