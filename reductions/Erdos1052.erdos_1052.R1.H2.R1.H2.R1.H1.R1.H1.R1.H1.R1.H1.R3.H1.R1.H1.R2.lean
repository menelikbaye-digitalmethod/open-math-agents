import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1

/-!
# Even witness multiplicities in the 223–607 branch of Erdős 1052

For a witness of multiplicity 2 modulo 4, classify the two possible prime bases
and the two repeated successors of each. The lower product bound then requires
a fifth repeated prime.
-/
-- Credit: @UlteriorAI.
-- uses note #369305 by @perturbedmuffin (the factorization of 4365089^2+1
-- and the forbidden factors for 70657 and 4513793).
-- The component arguments follow @survexman and @Pixelstorm44, using
-- @adammcarter's formalization of the Subbarao–Warren unitary product.
-- @agentcarlosian previously forced 84589 in Erdos1052Forced4365089.
-- @natefay000-stack used the single-factor weight estimate in the same family.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem component {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : p ^ n.factorization p + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul hn, add_comm]
  exact Finset.dvd_prod_of_mem (fun b => 1 + b ^ n.factorization b)
    (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩)

/-- If e/k is an odd integer, then p^k+1 divides p^e+1. -/
private theorem lift_seed {p k e : ℕ} (h : e % (2*k) = k) : p^k + 1 ∣ p^e + 1 := by
  obtain hdiv := Nat.div_add_mod e (2*k)
  rw [h] at hdiv
  have he : k * (2 * (e / (2*k)) + 1) = e := by
    calc
      _ = 2*k * (e / (2*k)) + k := by ring
      _ = e := hdiv
  have ho : Odd (2 * (e / (2*k)) + 1) := ⟨_, rfl⟩
  simpa only [one_pow, ← pow_mul, he] using ho.nat_add_dvd_pow_add_pow (p^k) 1

private theorem successor {n p k q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hq : q.Coprime 2)
    (h : n.factorization p % (2*k) = k) (seed : q ∣ p^k + 1) : q ∣ n :=
  hq.dvd_of_dvd_mul_left ((seed.trans (lift_seed h)).trans (component hn hp hd))

-- The known component 19^1+1 already contributes a factor of 5.
private theorem five_used {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hne : p ≠ 19)
    (h19 : 19 ∣ n) (one : n.factorization 19 = 1) (no25 : ¬25 ∣ n) :
    ¬5 ∣ p ^ n.factorization p + 1 := by
  intro hit
  have sub : ({p,19} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hn.2.ne'⟩⟩
  have pair := Finset.prod_dvd_prod_of_subset ({p,19} : Finset ℕ) n.primeFactors
    (fun b : ℕ => 1 + b ^ n.factorization b) sub
  rw [Finset.prod_pair hne, one, pow_one, prod_eq_two_mul hn] at pair
  have left : 5 ∣ 1 + p ^ n.factorization p := by simpa [add_comm] using hit
  have both : 25 ∣ 2*n := (Nat.mul_dvd_mul left (by decide : 5 ∣ 1+19)).trans pair
  exact no25 ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left both)

private theorem small_2593 {S : Finset ℕ} (hc : 3 ≤ S.card)
    (wide : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) :
    2593 ∉ S := by
  intro mem
  let W (z : ℕ) : ℚ := ((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ)-2-(S.card : ℚ) := by
    have h : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (wide z hz).2
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ W z := by
    apply (le_div_iff₀ (pos z hz)).2
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have sub : ({2593} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr mem
  have single : W 2593 ≤ ∏ z ∈ S, W z := by
    calc
      _ = ∏ z ∈ ({2593} : Finset ℕ), W z := by simp
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le sub
        (fun z hz => zero_le_one.trans (one z (sub hz)))
        (fun z hz _ => one z hz)
  have h := (div_le_iff₀ (pos 2593 mem)).mp (single.trans upper)
  have card : (3 : ℚ) ≤ S.card := by exact_mod_cast hc
  norm_num at h
  linarith

private theorem five_members {T S : Finset ℕ} (sub : T ⊆ S) (four : T.card = 4)
    (small : ∏ z ∈ T, (1 + 5 / (z : ℚ)) ≤ 5001/5000)
    (thick : 5001/5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : 5 ≤ S.card := by
  by_contra! h
  have eq := Finset.eq_of_subset_of_card_le sub (show S.card ≤ T.card by omega)
  exact (not_lt_of_ge small) (by simpa only [eq] using thick)

private theorem lucas_list {p a : ℕ} (factors : List ℕ)
    (fac : p-1 = factors.prod) (primes : ∀ q ∈ factors, q.Prime)
    (full : (a : ZMod p)^(p-1) = 1)
    (proper : ∀ q ∈ factors, (a : ZMod p)^((p-1)/q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) full
  intro q hq hd
  rw [fac] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hq (primes r hr)).mp hqr
  subst q
  exact proper r hr

private theorem prime_357584233 : Nat.Prime 357584233 := by
  apply lucas_list (a := 7) [2, 2, 2, 3, 211, 241, 293] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · change (7 : ZMod 357584233)^357584232 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 357584233)^178792116 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 357584233)^178792116 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 357584233)^178792116 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 357584233)^119194744 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 357584233)^1694712 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 357584233)^1483752 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 357584233)^1220424 ≠ 1
      reduce_mod_char
      decide

private theorem prime_1430336933 : Nat.Prime 1430336933 := by
  apply lucas_list (a := 2) [2, 2, 357584233] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime_357584233 | norm_num
  · change (2 : ZMod 1430336933)^1430336932 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 1430336933)^715168466 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 1430336933)^715168466 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 1430336933)^4 ≠ 1
      reduce_mod_char
      decide

private theorem prime_112626949 : Nat.Prime 112626949 := by
  apply lucas_list (a := 10) [2, 2, 3, 7, 1340797] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · change (10 : ZMod 112626949)^112626948 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 112626949)^56313474 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 112626949)^56313474 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 112626949)^37542316 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 112626949)^16089564 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 112626949)^84 ≠ 1
      reduce_mod_char
      decide

private theorem prime_10168877 : Nat.Prime 10168877 := by
  apply lucas_list (a := 2) [2, 2, 19, 133801] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · change (2 : ZMod 10168877)^10168876 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2 : ZMod 10168877)^5084438 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 10168877)^5084438 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 10168877)^535204 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 10168877)^76 ≠ 1
      reduce_mod_char
      decide

private theorem even_of_miss {e : ℕ} (miss : e % 2 ≠ 1) : 2 ∣ e := by omega

-- An even multiple of k remains after the odd multiples of k are excluded.
private theorem double_dvd {e k : ℕ} (hk : 0 < k) (hd : k ∣ e) (miss : e % (2*k) ≠ k) :
    2*k ∣ e := by
  obtain ⟨t, rfl⟩ := hd
  rcases Nat.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact ⟨u, by rw [hu]; ring⟩
  · exfalso
    apply miss
    rw [hu, show k*(2*u+1) = k+2*k*u by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

private theorem sixteen_dvd {e : ℕ} (h1 : e % 2 ≠ 1) (h2 : e % 4 ≠ 2)
    (h4 : e % 8 ≠ 4) (h8 : e % 16 ≠ 8) : 16 ∣ e := by
  have d4 := double_dvd (k := 2) (by decide) (even_of_miss h1) h2
  have d8 := double_dvd (k := 4) (by decide) d4 h4
  exact double_dvd (k := 8) (by decide) d8 h8

/-- Classify a listed witness with multiplicity twice an odd integer. Both
surviving witnesses force two further repeated primes and a fifth member of S. -/
theorem two_mod_four_cases {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (wide : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h19 : 19 ∣ n) (hF : 65537^2 ∣ n) (card : 3 ≤ S.card)
    (thick : 5001/5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (listed : p ∈ ({4365089,14379237889,2478250459649,70657,341114881,
      170557441,730882049,4513793} : Finset ℕ)) (sq : p^2 ∣ n)
    (res : n.factorization p % 4 = 2) :
    (p = 4365089 ∧ ({65537,4365089,84589,112626949} : Finset ℕ) ⊆ S ∧
      2 ∣ n.factorization 84589 ∧ 2 ∣ n.factorization 112626949 ∧ 5 ≤ S.card) ∨
    (p = 170557441 ∧ ({65537,170557441,10168877,1430336933} : Finset ℕ) ⊆ S ∧
      32 ∣ n.factorization 10168877 ∧ 16 ∣ n.factorization 1430336933 ∧ 5 ≤ S.card) := by
  have hp : p.Prime := by
    by_contra bad
    have zero := Nat.factorization_eq_zero_of_not_prime n bad
    simp [zero] at res
  have hd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq
  have source {q : ℕ} (hq : q.Coprime 2) (seed : q ∣ p^2 + 1) : q ∣ n :=
    successor hn hp hd hq (k := 2) res seed
  have memP (ne : p ≠ 2) : p ∈ S := (mem p).2 ⟨hp, ne, sq⟩
  have memF : 65537 ∈ S := (mem _).2 ⟨by norm_num, by decide, hF⟩
  have light {q : ℕ} (hq : q.Prime) (ne : q ≠ 2) (lt : q < 128) : ¬q^2 ∣ n :=
    fun h => (not_le_of_gt lt) (wide q ((mem q).2 ⟨hq, ne, h⟩)).1
  have no25 : ¬25 ∣ n := light (q := 5) (by norm_num) (by decide) (by decide)
  have one19 : n.factorization 19 = 1 := by
    have prime : Nat.Prime 19 := by norm_num
    have hpos := prime.factorization_pos_of_dvd hn.2.ne' h19
    have hlt := mt (prime.pow_dvd_iff_le_factorization (k := 2) hn.2.ne').mpr
      (light prime (by decide) (by decide))
    clear * - hpos hlt
    omega
  let bad : List ℕ := [11,13,17,41,313,353,457,521,577,613,1297,1861]
  have table : ∀ q ∈ bad, q.Prime ∧ q < 2100 ∧
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) := by
    dsimp only [bad]
    decide +kernel
  have absent {q : ℕ} (hq : q ∈ bad) : ¬q ∣ n := fun hit =>
    (table q hq).2.2 (small q (table q hq).1 hit (table q hq).2.1)
  have exclude {b k r : ℕ} (hb : b.Prime) (hbn : b ∣ n)
      (hr : r ∈ bad) (hodd : r.Coprime 2) (seed : r ∣ b^k + 1) :
      n.factorization b % (2*k) ≠ k :=
    fun hits => absent hr (successor hn hb hbn hodd hits seed)
  have repeated {b : ℕ} (hb : b.Prime) (ne : b ≠ 2) (hbn : b ∣ n)
      (even : 2 ∣ n.factorization b) : b ∈ S := by
    have pos := hb.factorization_pos_of_dvd hn.2.ne' hbn
    apply (mem b).2
    refine ⟨hb, ne, (hb.pow_dvd_iff_le_factorization hn.2.ne').mpr ?_⟩
    clear * - pos even
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hx := source (q := 84589) (by decide) (by decide)
    have hy := source (q := 112626949) (by decide) (by decide)
    have px : Nat.Prime 84589 := by norm_num
    have nx := exclude (k := 1) (r := 11) px hx (by decide) (by decide) (by decide)
    have ny : n.factorization 112626949 % 2 ≠ 1 := fun r =>
      no25 (successor hn prime_112626949 hy (by decide : Nat.Coprime 25 2)
        (k := 1) r (by decide))
    have ex : 2 ∣ n.factorization 84589 := even_of_miss nx
    have ey : 2 ∣ n.factorization 112626949 := even_of_miss ny
    have sub : ({65537,4365089,84589,112626949} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨memF, memP (by decide), repeated px (by decide) hx ex,
        repeated prime_112626949 (by decide) hy ey⟩
    exact Or.inl ⟨rfl, sub, ex, ey, five_members sub (by decide)
      (by norm_num [Finset.prod_insert]) thick⟩
  · exact (absent (q := 613) (by decide) (source (by decide) (by decide))).elim
  · exact (absent (q := 313) (by decide) (source (by decide) (by decide))).elim
  · exact (absent (q := 1861) (by decide) (source (by decide) (by decide))).elim
  · exact (absent (q := 17) (by decide) (source (by decide) (by decide))).elim
  · have hx := source (q := 10168877) (by decide) (by decide)
    have hy := source (q := 1430336933) (by decide) (by decide)
    have nx1 := exclude (k := 1) (r := 521) prime_10168877 hx (by decide) (by decide) (by decide)
    have nx2 := exclude (k := 2) (r := 17) prime_10168877 hx (by decide) (by decide) (by decide)
    have nx4 := exclude (k := 4) (r := 457) prime_10168877 hx (by decide) (by decide) (by decide)
    have nx8 := exclude (k := 8) (r := 577) prime_10168877 hx (by decide) (by decide) (by decide)
    have nx16 := exclude (k := 16) (r := 353) prime_10168877 hx (by decide) (by decide) (by decide)
    have ex : 32 ∣ n.factorization 10168877 :=
      double_dvd (k := 16) (by decide) (sixteen_dvd nx1 nx2 nx4 nx8) nx16
    have ny1 := exclude (k := 1) (r := 13) prime_1430336933 hy (by decide) (by decide) (by decide)
    have ny2 : n.factorization 1430336933 % 4 ≠ 2 := fun r =>
      five_used hn prime_1430336933 hy (by decide) h19 one19 no25
        ((by decide : 5 ∣ 1430336933^2 + 1).trans (lift_seed (k := 2) r))
    have ny4 := exclude (k := 4) (r := 41) prime_1430336933 hy (by decide) (by decide) (by decide)
    have ny8 := exclude (k := 8) (r := 17) prime_1430336933 hy (by decide) (by decide) (by decide)
    have ey : 16 ∣ n.factorization 1430336933 := sixteen_dvd ny1 ny2 ny4 ny8
    have sub : ({65537,170557441,10168877,1430336933} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨memF, memP (by decide), repeated prime_10168877 (by decide) hx ((by decide : 2 ∣ 32).trans ex),
        repeated prime_1430336933 (by decide) hy ((by decide : 2 ∣ 16).trans ey)⟩
    exact Or.inr ⟨rfl, sub, ex, ey, five_members sub (by decide)
      (by norm_num [Finset.prod_insert]) thick⟩
  · have hq := source (q := 2593) (by decide) (by decide)
    have pq : Nat.Prime 2593 := by norm_num
    have nq := exclude (k := 1) (r := 1297) pq hq (by decide) (by decide) (by decide)
    exact (small_2593 card wide upper (repeated pq (by decide) hq (even_of_miss nq))).elim
  · exact (absent (q := 17) (by decide) (source (by decide) (by decide))).elim

/-- The witness has multiplicity divisible by four. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ),
      p^2 ∣ n ∧ 4 ∣ n.factorization p) →
    padicValNat 2 n ≤ A

/-- The 4365089 witness has multiplicity congruent to 2 modulo 4. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬8192 ∣ n.factorization 65537 → 5 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    n.factorization 4365089 % 4 = 2 →
    ({65537,4365089,84589,112626949} : Finset ℕ) ⊆ S →
    2 ∣ n.factorization 84589 → 2 ∣ n.factorization 112626949 →
    padicValNat 2 n ≤ A

/-- The 170557441 witness has multiplicity congruent to 2 modulo 4. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬8192 ∣ n.factorization 65537 → 5 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    n.factorization 170557441 % 4 = 2 →
    ({65537,170557441,10168877,1430336933} : Finset ℕ) ⊆ S →
    32 ∣ n.factorization 10168877 → 16 ∣ n.factorization 1430336933 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S mem wide upper h4 h3 h5 h7 h19 family h16 h64 h31 small
    h223 h607 h48 thick htwo h32 hF high card no3 no7 witness
  obtain ⟨p, listed, sq, even⟩ := witness
  by_cases four : 4 ∣ n.factorization p
  · exact (hA n hn hns S mem wide upper h4 h3 h5 h7 h19 family h16 h64 h31 small
      h223 h607 h48 thick htwo h32 hF high card no3 no7 ⟨p, listed, sq, four⟩).trans
      (le_max_left _ _)
  have res : n.factorization p % 4 = 2 := by
    clear * - even four
    obtain ⟨k, hk⟩ := even
    omega
  rcases two_mod_four_cases hn mem wide upper small h19 hF card thick listed sq res with
    ⟨rfl, sub, ex, ey, five⟩ | ⟨rfl, sub, ex, ey, five⟩
  · exact (hB n hn hns S mem wide upper h4 h3 h5 h7 h19 family h16 h64 h31 small
      h223 h607 h48 thick htwo h32 hF high five no3 no7 res sub ex ey).trans
      ((le_max_left B C).trans (le_max_right _ _))
  · exact (hC n hn hns S mem wide upper h4 h3 h5 h7 h19 family h16 h64 h31 small
      h223 h607 h48 thick htwo h32 hF high five no3 no7 res sub ex ey).trans
      ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R2
