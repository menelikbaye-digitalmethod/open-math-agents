import OMAReductions.R_oeis_a398768_R1_H1_R1

/-!
# Suffixes of potential odd terms of A398768 ending in five

The odd digits form a complete residue system modulo five. The first nine
suffixes of odd-digit multiples of powers of five are recorded in OEIS
A151752. The ninth requires a one. We apply this obstruction to the entire
divisor, including the digit sum, and retain the shorter suffixes as well.
-/

namespace OMA.R_oeis_a398768_R1_H1_R1_H3_R1

theorem digits_of_tail {k : ℕ}
    (hd : ∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) (e : ℕ) :
    Nat.digits 10 (k % 10 ^ e) = (Nat.digits 10 k).take e := by
  rw [Nat.self_mod_pow_eq_ofDigits_take e k (by decide : 2 ≤ 10)]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d h
    exact Nat.digits_lt_base (by decide : 2 ≤ 10) (List.mem_of_mem_take h)
  · intro h
    have hm := List.mem_of_mem_take (List.getLast_mem h)
    rcases hd _ hm with h | h | h | h <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem five_suffix {k e : ℕ} (he : 0 < e) (hb : e ≤ 9) (last : k % 10 = 5)
    (hd : ∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9)
    (div : 5 ^ e ∣ k) :
    k % 10 ^ e ∈ ([[], [5], [75], [375], [9375], [9375, 59375], [359375],
      [3359375], [93359375], []] : List (List ℕ)).getD e [] := by
  have htab : ∀ i : Fin 10, ∀ j : Fin 512, j.val < 2 ^ i.val →
      0 < j.val → (Nat.digits 10 (5 ^ i.val * j.val)).all (fun d =>
        [3, 5, 7, 9].contains d) = true →
      5 ^ i.val * j.val ∈ ([[], [5], [75], [375], [9375], [9375, 59375], [359375],
        [3359375], [93359375], []] : List (List ℕ)).getD i.val [] := by decide
  have d10 : 10 ∣ 10 ^ e := dvd_pow_self _ he.ne'
  have tailpos : 0 < k % 10 ^ e := by
    have h := Nat.mod_mod_of_dvd k d10
    omega
  have dt : 5 ^ e ∣ k % 10 ^ e :=
    (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) e)).mpr div
  obtain ⟨q, hq⟩ := dt
  have bound : q < 2 ^ e := by
    have h := Nat.mod_lt k (by positivity : 0 < 10 ^ e)
    rw [hq, show 10 ^ e = 5 ^ e * 2 ^ e by rw [← mul_pow]; norm_num] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have q512 : q < 512 := lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) hb)
  have qp : 0 < q := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hq; omega
  rw [hq]
  apply htab ⟨e, by omega⟩ ⟨q, q512⟩ bound qp
  apply List.all_eq_true.mpr
  intro d h
  rw [← hq, digits_of_tail hd] at h
  rcases hd d (List.mem_of_mem_take h) with rfl | rfl | rfl | rfl <;> decide

theorem long_suffix {x e : ℕ} (hb : e ≤ 8)
    (len : (Nat.digits 10 x).length = e)
    (h : x ∈ ([[], [5], [75], [375], [9375], [9375, 59375], [359375],
      [3359375], [93359375], []] : List (List ℕ)).getD e []) :
    x = ([0, 5, 75, 375, 9375, 59375, 359375, 3359375, 93359375] : List ℕ).getD e 0 := by
  have rows : ∀ i : Fin 9,
      (([[], [5], [75], [375], [9375], [9375, 59375], [359375], [3359375],
        [93359375], []] : List (List ℕ)).getD i.val []).all (fun y => decide
          ((Nat.digits 10 y).length = i.val → y =
          ([0, 5, 75, 375, 9375, 59375, 359375, 3359375, 93359375] : List ℕ).getD i.val 0)) = true := by decide
  exact (of_decide_eq_true (List.all_eq_true.mp (rows ⟨e, by omega⟩) x h)) len

theorem digit_statistics (ds : List ℕ)
    (h : ∀ d ∈ ds, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) :
    ds.sum = 3 * ds.count 3 + 5 * ds.count 5 + 7 * ds.count 7 + 9 * ds.count 9 ∧
    ds.prod = 3 ^ ds.count 3 * 5 ^ ds.count 5 * 7 ^ ds.count 7 * 9 ^ ds.count 9 ∧
    ds.length = ds.count 3 + ds.count 5 + ds.count 7 + ds.count 9 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hs, hp, hl⟩ := ih (fun x hx => h x (by simp [hx]))
    rcases h d (by simp) with rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp [hs, hp, hl, pow_succ] <;> ring

theorem five_power_dvd (ds : List ℕ) (hd : ∀ d ∈ ds, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) :
    5 ^ (ds.count 5 + ds.sum.factorization 5) ∣ ds.prod * ds.sum := by
  have hprod : 5 ^ ds.count 5 ∣ ds.prod := by
    rw [(digit_statistics ds hd).2.1]
    exact ⟨3 ^ ds.count 3 * 7 ^ ds.count 7 * 9 ^ ds.count 9, by ring⟩
  have hsum : 5 ^ ds.sum.factorization 5 ∣ ds.sum := Nat.ordProj_dvd _ _
  rw [pow_add]
  exact Nat.mul_dvd_mul hprod hsum

theorem five_budget {k : ℕ} (last : k % 10 = 5)
    (hd : ∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9)
    (div : (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k) :
    (Nat.digits 10 k).count 5 + (Nat.digits 10 k).sum.factorization 5 ≤ 8 := by
  let ds := Nat.digits 10 k
  have hk := (five_power_dvd ds hd).trans div
  change ds.count 5 + ds.sum.factorization 5 ≤ 8
  by_contra! h
  have hx := five_suffix (e := 9) (by decide) (by decide) last hd
    ((pow_dvd_pow 5 h).trans hk)
  simp at hx

/-- A three or a nine in the digit product forces nine to divide the digit sum. -/
theorem nine_dvd_sum {k : ℕ} (hp : 3 ∣ (Nat.digits 10 k).prod)
    (h : (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k) :
    9 ∣ (Nat.digits 10 k).sum := by
  let ds := Nat.digits 10 k
  have hk : 3 ∣ k := (dvd_mul_of_dvd_left hp _).trans h
  have eq9 := Nat.modEq_digits_sum 9 10 (by decide) k
  change k % 9 = ds.sum % 9 at eq9
  have hs : 3 ∣ ds.sum := by omega
  have hn : 9 ∣ k := (Nat.mul_dvd_mul hp hs).trans h
  change 9 ∣ ds.sum
  omega

theorem all_sevens (ds : List ℕ) (h : ∀ d ∈ ds, d = 7) :
    9 * Nat.ofDigits 10 ds + 7 = 7 * 10 ^ ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    obtain rfl := h d (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

theorem single_five (ds : List ℕ) (h : ∀ d ∈ ds, d = 5 ∨ d = 7) (hc : ds.count 5 = 1) :
    ∃ j < ds.length, 9 * Nat.ofDigits 10 ds + 7 + 18 * 10 ^ j = 7 * 10 ^ ds.length := by
  induction ds with
  | nil => simp at hc
  | cons d ds ih =>
    have ht : ∀ x ∈ ds, x = 5 ∨ x = 7 := fun x hx => h x (by simp [hx])
    rcases h d (by simp) with rfl | rfl
    · have hn : 5 ∉ ds := List.count_eq_zero.mp (by simpa using hc)
      have hi := all_sevens ds (fun x hx => (ht x hx).resolve_left (by rintro rfl; exact hn hx))
      refine ⟨0, by simp, ?_⟩
      simp only [Nat.ofDigits_cons, List.length_cons, pow_succ, pow_zero]
      omega
    · obtain ⟨j, hj, hi⟩ := ih ht (by simpa [List.count_cons] using hc)
      refine ⟨j + 1, by simp [hj], ?_⟩
      simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
      omega

theorem seventh_residue {j : ℕ} (h : 7 ∣ 25 + 18 * 10 ^ j) : j % 6 = 3 := by
  have per : 10 ^ 6 ≡ 1 [MOD 7] := by decide
  have shift : 10 ^ j ≡ 10 ^ (j % 6) [MOD 7] := by
    calc
      10 ^ j = 10 ^ (6 * (j / 6) + j % 6) := by rw [Nat.div_add_mod]
      _ = (10 ^ 6) ^ (j / 6) * 10 ^ (j % 6) := by rw [pow_add, pow_mul]
      _ ≡ 1 ^ (j / 6) * 10 ^ (j % 6) [MOD 7] := (per.pow _).mul_right _
      _ = 10 ^ (j % 6) := by simp
  have hm := ((shift.mul_left 18).add_left 25).symm.trans h.modEq_zero_nat
  have small : ∀ i : Fin 6, (25 + 18 * 10 ^ i.val) % 7 = 0 → i.val = 3 := by decide
  exact small ⟨_, Nat.mod_lt _ (by decide)⟩ hm

/- Verify all words ending in five through eleven digits. At each suffix the
gcd of its product and the next decimal place must already divide its value. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem short_words (ds : List ℕ) (hl : ds.length ≤ 10)
    (hd : ∀ d ∈ ds, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) :
    ¬ (5 * ds.prod) * (5 + ds.sum) ∣ 5 + 10 * Nat.ofDigits 10 ds := by
  let check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
    (fun _ v p s => decide (¬ p * s ∣ v))
    (fun _ next place v p s =>
      if ¬ p.gcd place ∣ v then true else
        decide (¬ p * s ∣ v) && [3, 5, 7, 9].all (fun d =>
          next (place * 10) (v + place * d) (p * d) (s + d)))
  have sound (fuel place v p s : ℕ) (rest : List ℕ) (hr : rest.length ≤ fuel)
      (allowed : ∀ d ∈ rest, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9)
      (h : check fuel place v p s = true) :
      ¬ (p * rest.prod) * (s + rest.sum) ∣ v + place * Nat.ofDigits 10 rest := by
    induction fuel generalizing rest place v p s with
    | zero =>
      have eq : rest = [] := List.length_eq_zero_iff.mp (by omega)
      subst rest
      simpa [check] using h
    | succ fuel ih =>
      by_cases cut : ¬ p.gcd place ∣ v
      · intro hit
        have dp := ((Nat.gcd_dvd_left p place).trans (dvd_mul_right p rest.prod)).trans
          ((dvd_mul_right (p * rest.prod) (s + rest.sum)).trans hit)
        have dq := (Nat.gcd_dvd_right p place).trans (dvd_mul_right place (Nat.ofDigits 10 rest))
        exact cut (by simpa using Nat.dvd_sub dp dq)
      · have keep : (decide (¬ p * s ∣ v) && [3, 5, 7, 9].all (fun d =>
            check fuel (place * 10) (v + place * d) (p * d) (s + d))) = true := by
          simpa only [check, Nat.rec_add_one, if_neg cut] using h
        obtain ⟨here, more⟩ := Bool.and_eq_true_iff.mp keep
        cases rest with
        | nil => simpa using of_decide_eq_true here
        | cons d tail =>
          have dm : d ∈ [3, 5, 7, 9] := by
            rcases allowed d (by simp) with rfl | rfl | rfl | rfl <;> decide
          have child := List.all_eq_true.mp more d dm
          have ht := ih _ _ _ _ tail (by simpa using hr)
            (fun x hx => allowed x (by simp [hx])) child
          simpa only [List.prod_cons, List.sum_cons, Nat.ofDigits_cons, Nat.mul_add,
            Nat.mul_assoc, Nat.add_assoc] using ht
  have initial : check 10 10 5 5 5 = true := by dsimp only [check]; decide
  exact sound 10 10 5 5 5 ds hl hd initial

/- For a word of fives and sevens, compare the two sparse powers modulo 7^8.
All of the left residues through exponent 1000 miss the right residues. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem two_letter_gap {L j k : ℕ} (lo : 11 < L) (hj : j < L) (modj : j % 6 = 3)
    (div : 7 ^ (L - 2) ∣ k) (h : 9 * k + 25 + 18 * 10 ^ j = 7 * 10 ^ L) :
    1000 < L := by
  by_contra! small
  have dk : 7 ^ 8 ∣ k := (pow_dvd_pow 7 (by omega)).trans div
  have eq : (7 * 10 ^ L) % (7 ^ 8) = (25 + 18 * 10 ^ j) % (7 ^ 8) := by
    rw [← h, Nat.add_assoc]
    have dm : 9 * k ≡ 0 [MOD 7 ^ 8] := (dvd_mul_of_dvd_right dk 9).modEq_zero_nat
    simpa only [Nat.ModEq, zero_add] using dm.add_right (25 + 18 * 10 ^ j)
  let ten (n : ℕ) := ((10 : ℕ) ^ 32) ^ (n / 32) * 10 ^ (n % 32)
  have ten_eq (n : ℕ) : ten n = 10 ^ n := by
    calc
      ten n = 10 ^ (32 * (n / 32)) * 10 ^ (n % 32) := by rw [pow_mul]
      _ = 10 ^ (32 * (n / 32) + n % 32) := (pow_add _ _ _).symm
      _ = 10 ^ n := by rw [Nat.div_add_mod]
  have cert : ∀ a : Fin 1001,
      (7 * ten a.val) % (7 ^ 8) ∉
        (List.range 167).map (fun b => (25 + 18 * ten (6*b+3)) % (7 ^ 8)) := by
    dsimp only [ten]; decide
  simp only [ten_eq] at cert
  apply cert ⟨L, by omega⟩
  apply List.mem_map.mpr
  refine ⟨j / 6, List.mem_range.mpr (by omega), ?_⟩
  change (25 + 18 * 10 ^ (6 * (j / 6) + 3)) % (7 ^ 8) = (7 * 10 ^ L) % (7 ^ 8)
  rw [show 6 * (j / 6) + 3 = j by omega, eq]

/- The decimal exponents in one node of the sieve form the progression
   start + stride * u. A node either contradicts a lower power of seven or
   splits into the seven possible residues of u. Euler's theorem supplies
   the period at each level, without assuming that ten is a primitive root. -/
theorem exponent_sieve_sound
    (scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (leaf : ∀ r step q v g b, scan 0 r step q v g b =
      decide (10^20 < r ∨ v % (7^40) ≠ b % (7^40)))
    (node : ∀ f r step q v g b, scan (f+1) r step q v g b =
      if 10^20 < r ∨ v % q ≠ b % q then true else
        (List.range 7).all (fun d => scan f (r + step*d) (7*step) (7*q)
          ((v*g^d) % (7^40)) (g^7 % (7^40)) b))
    (a b n : ℕ) (limit : n ≤ 10^20)
    (checked : (List.range 6).all (fun i =>
      scan 23 i 6 7 ((a*10^i) % (7^40)) (10^6 % (7^40)) b) = true) :
    ¬ (a*10^n ≡ b [MOD 7^40]) := by
  intro hit
  have sound (f s r v g u : ℕ) (depth : s+f=23) (index : n=r+(6*7^s)*u)
      (value : v ≡ a*10^r [MOD 7^40]) (generator : g ≡ 10^(6*7^s) [MOD 7^40])
      (ok : scan f r (6*7^s) (7^(s+1)) v g b=true) : False := by
    induction f generalizing s r v g u with
    | zero =>
      have hs : s=23 := by omega
      have big : 10^20 < 6*7^s := hs ▸ (by decide : 10^20 < 6*7^23)
      have uz : u=0 := by
        by_contra! h
        have := Nat.le_mul_of_pos_right (6*7^s) (by omega : 0<u)
        omega
      have nr : n=r := by simpa [uz] using index
      rw [leaf] at ok
      have bad := of_decide_eq_true ok
      have same : v % (7^40) = b % (7^40) := value.trans (nr ▸ hit)
      exact bad.elim (by omega) (· same)
    | succ f ih =>
      have step7 : 7*(6*7^s) = 6*7^(s+1) := by ring
      have mod7 : 7*7^(s+1) = 7^(s+1+1) := (pow_succ' ..).symm
      have reduce : 7^(s+1) ∣ (7:ℕ)^40 := pow_dvd_pow _ (by omega)
      have per : 10^(6*7^s) ≡ 1 [MOD 7^(s+1)] := by
        have h := Nat.ModEq.pow_totient ((by decide : Nat.Coprime 10 7).pow_right (s+1))
        rwa [Nat.totient_prime_pow_succ (by decide : Nat.Prime 7),
          show 7-1=6 by decide, Nat.mul_comm (7^s) 6] at h
      have inClass : a*10^n ≡ a*10^r [MOD 7^(s+1)] := by
        rw [index, pow_add (10 : ℕ) r ((6*7^s)*u), pow_mul (10 : ℕ) (6*7^s) u]
        simpa only [one_pow, mul_one, mul_assoc] using (per.pow u).mul_left (a * 10^r)
      have eq : v % (7^(s+1)) = b % (7^(s+1)) :=
        ((value.of_dvd reduce).trans inClass.symm).trans (hit.of_dvd reduce)
      have unc : ¬ (10^20 < r ∨ v % (7^(s+1)) ≠ b % (7^(s+1))) := by omega
      rw [node, if_neg unc] at ok
      have child := List.all_eq_true.mp ok (u%7) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      rw [step7, mod7] at child
      apply ih (s+1) (r+(6*7^s)*(u%7)) _ _ (u/7) (by omega) _ _ _ child
      · calc
          n = r+(6*7^s)*(u%7 + 7*(u/7)) := by rw [Nat.mod_add_div, index]
          _ = _ := by ring
      · rw [pow_add (10 : ℕ) r ((6*7^s)*(u%7)), pow_mul (10 : ℕ) (6*7^s) (u%7), ← Nat.mul_assoc]
        exact (Nat.mod_modEq _ _).trans (value.mul (generator.pow (u%7)))
      · rw [show 6*7^(s+1)=(6*7^s)*7 by ring, pow_mul (10 : ℕ) (6*7^s) 7]
        exact (Nat.mod_modEq _ _).trans (generator.pow 7)
  have start := List.all_eq_true.mp checked (n%6) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  apply sound 23 0 (n%6) _ _ (n/6) (by decide) _ (Nat.mod_modEq _ _) _ start
  · simpa using (Nat.mod_add_div n 6).symm
  · decide

/- Each of the 1,000 fixed positions is checked against every opposite
   exponent through 10^20, using the same search tree for both ends. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem end_positions_window {L j : ℕ} (cap : L ≤ 10^20) (pos : 0<j) (inner : j < L)
    (hit : 7*10^L ≡ 25+18*10^j [MOD 7^40]) : 1000 < j ∧ 1000 < L-j := by
  let scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
    (fun r _ _ v _ b => decide (10^20 < r ∨ v % (7^40) ≠ b % (7^40)))
    (fun _ next r step q v g b =>
      if 10^20 < r ∨ v % q ≠ b % q then true else
        (List.range 7).all (fun d => next (r+step*d) (7*step) (7*q)
          ((v*g^d) % (7^40)) (g^7 % (7^40)) b))
  let rejects (a b : ℕ) := (List.range 6).all (fun i =>
    scan 23 i 6 7 ((a*10^i) % (7^40)) (10^6 % (7^40)) b)
  let ten (i : ℕ) := ((10 : ℕ)^32)^(i/32) * 10^(i%32)
  have ten_eq (i : ℕ) : ten i = 10^i := by
    calc
      ten i = 10^(32*(i/32)) * 10^(i%32) := by rw [pow_mul]
      _ = 10^(32*(i/32)+i%32) := (pow_add ..).symm
      _ = 10^i := by rw [Nat.div_add_mod]
  have checked : ∀ i : Fin 1000, let t := ten (i.val+1)
      (rejects 7 ((25+18*t) % (7^40)) && rejects ((7*t-18) % (7^40)) 25) = true := by
    dsimp only [rejects, ten, scan]; decide +kernel
  have sound (a b n : ℕ) (hn : n ≤ 10^20) (ok : rejects a b=true) :=
    exponent_sieve_sound scan (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) a b n hn ok
  constructor
  · by_contra! small
    have chk := checked ⟨j-1, by omega⟩
    simp only [show j-1+1=j by omega, ten_eq] at chk
    have nope := sound 7 _ L cap (Bool.and_eq_true_iff.mp chk).1
    exact nope (hit.trans (Nat.mod_modEq _ _).symm)
  · by_contra! small
    let h := L-j
    have hp : 0<h := by dsimp [h]; omega
    have chk := checked ⟨h-1, by dsimp [h]; omega⟩
    simp only [show h-1+1=h by omega, ten_eq] at chk
    have bound : 18 ≤ 7*10^h := by
      have := Nat.pow_le_pow_right (by decide : 0<10) (show 1≤h by omega)
      omega
    have eq : 18*10^j+(7*10^h-18)*10^j = 7*10^L := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' bound, Nat.mul_assoc, ← pow_add]
      congr 2; dsimp [h]; omega
    have sum : 18*10^j+(7*10^h-18)*10^j ≡ 18*10^j+25 [MOD 7^40] := by
      rw [eq, Nat.add_comm (18*10^j) 25]; exact hit
    have left := Nat.ModEq.add_left_cancel' (18*10^j) sum
    have nope := sound _ 25 j (by omega) (Bool.and_eq_true_iff.mp chk).2
    exact nope (((Nat.mod_modEq _ _).mul_right _).trans left)

/- The only hypothesis about logarithms in the following implication is an
   explicit integer specialization of Yu's published valuation bound. The
   finite end-position certificate above does not use that hypothesis. -/
theorem end_positions_of_valuation_estimate {L j : ℕ} (big : 1000<L) (jp : 0<j) (jl : j<L)
    (hit : 7^(L-2) ∣ 7*10^L-(25+18*10^j))
    (yu : ∀ a b t s u : ℕ, 0<a → 0<b → 0<t → t≤L → a≤10^(s+2) → b≤10^(s+2) →
      b<a*10^t → ¬49∣b → 7^u∣a*10^t-b →
      u ≤ 1 + max (10^15*(s+2)) (L/1000)) :
    L < 10^16*(min j (L-j)+2) ∧ 1000<j ∧ 1000<L-j := by
  let h := L-j
  have hpos : 0<h := by dsimp [h]; omega
  have powStep : 10^j*10 ≤ (10:ℕ)^L := by
    simpa only [pow_succ] using Nat.pow_le_pow_right (by decide : 0<10) (show j+1≤L by omega)
  have powPos : 0 < (10:ℕ)^j := pow_pos (by decide) _
  have lt : 25+18*10^j < 7*10^L := by omega
  have n49 : ¬49 ∣ 25+18*10^j := by
    intro bad
    have d : 49 ∣ 7*10^L-(25+18*10^j) := (pow_dvd_pow 7 (by omega : 2≤L-2)).trans hit
    have sum := Nat.dvd_add d bad
    rw [Nat.sub_add_cancel lt.le] at sum
    have dv : 7 ∣ (10:ℕ)^L := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<7) sum
    exact (by decide : ¬7∣10) ((by decide : Nat.Prime 7).dvd_of_dvd_pow dv)
  have bin (s : ℕ) (z : L-2 ≤ 1+max (10^15*(s+2)) (L/1000)) : L<10^16*(s+2) := by
    rcases le_total (10^15*(s+2)) (L/1000) with w | w
    · rw [max_eq_right w] at z; omega
    · rw [max_eq_left w] at z; omega
  have left : L<10^16*(j+2) := by
    apply bin
    apply yu 7 (25+18*10^j) L j (L-2) (by decide) (by omega) (by omega) le_rfl _ _ lt n49 hit
    · rw [pow_add]; norm_num; omega
    · rw [pow_add]; norm_num; omega
  have ph : 10 ≤ (10:ℕ)^h := Nat.pow_le_pow_right (by decide : 0<10) (show 1≤h by omega)
  have eq : 18*10^j+(7*10^h-18)*10^j = 7*10^L := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega : 18≤7*10^h), Nat.mul_assoc, ← pow_add]
    congr 2; dsimp [h]; omega
  have right : L<10^16*(h+2) := by
    have ah : 7*10^h-18 ≤ 10^(h+2) := by rw [pow_add]; norm_num; omega
    have bh : 25 ≤ (10:ℕ)^(h+2) := by rw [pow_add]; norm_num; omega
    have div : 7^(L-2) ∣ (7*10^h-18)*10^j-25 := by
      rwa [show (7*10^h-18)*10^j-25 = 7*10^L-(25+18*10^j) by omega]
    exact bin h (yu (7*10^h-18) 25 j h (L-2) (by omega) (by decide) jp jl.le ah bh
      (by omega) (by decide) div)
  have linear : L < 10^16*(min j h + 2) := by
    rcases le_total j h with w | w
    · rwa [min_eq_left w]
    · rwa [min_eq_right w]
  refine ⟨linear, ?_⟩
  by_cases cap : L ≤ 10^20
  · apply end_positions_window cap jp jl
    exact ((Nat.modEq_iff_dvd' lt.le).mpr ((pow_dvd_pow 7 (by omega : 40≤L-2)).trans hit)).symm
  · change 1000<j ∧ 1000<h
    omega

/-- The two-letter case has exactly two fives, at positions zero and j. The
end-position sieve excludes the first thousand offsets on each side for
lengths through 10^20. -/
def H1 : Prop := ∀ L j : ℕ, 1000 < L → Odd L → j < L → j % 6 = 3 →
    (L ≤ 10^20 → 1000 < j ∧ 1000 < L-j) →
    ¬ 225 * 7 ^ (L - 2) * (7 * L - 4) ∣ 7 * 10 ^ L - 25 - 18 * 10 ^ j

/-- In the mixed case the digit sum is a multiple of nine. Removing the
forced decimal suffix and canceling its power of five leaves a divisibility
test that is linear in the remaining prefix. -/
def H2 : Prop := ∀ k : ℕ, let ds := Nat.digits 10 k
    let e := ds.count 5 + ds.sum.factorization 5
    let t := ([0, 5, 75, 375, 9375, 59375, 359375, 3359375, 93359375] : List ℕ).getD e 0
    11 < ds.length → Odd ds.length → (∀ d ∈ ds, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) →
    5 ∈ ds → 7 ∈ ds → (3 ∈ ds ∨ 9 ∈ ds) → 9 ∣ ds.sum →
    1 ≤ e → e ≤ 8 → k % 10 ^ e = t →
    ¬ (ds.prod * ds.sum / 5 ^ e) ∣ 2 ^ e * (k / 10 ^ e) + t / 5 ^ e

section

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a398768_R1_H1_R1.H3 := by
  intro two mixed k _ hd h5 odd last hit
  let ds := Nat.digits 10 k
  let tail := Nat.digits 10 (k / 10)
  let L := ds.length
  let e := ds.count 5 + ds.sum.factorization 5
  have decom : ds = 5 :: tail := by
    change Nat.digits 10 k = 5 :: Nat.digits 10 (k / 10)
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : k ≠ 0), last]
  have val : k = 5 + 10 * Nat.ofDigits 10 tail := by
    calc k = Nat.ofDigits 10 ds := (Nat.ofDigits_digits 10 k).symm
         _ = _ := by rw [decom, Nat.ofDigits_cons]
  have dt : ∀ d ∈ tail, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 :=
    fun d h => hd d (show d ∈ ds by rw [decom]; simp [h])
  have long : 11 < L := by
    by_contra! short
    have hl : tail.length ≤ 10 := by
      change ds.length ≤ 11 at short
      rw [decom, List.length_cons] at short
      omega
    apply short_words tail hl dt
    change ds.prod * ds.sum ∣ k at hit
    simpa only [decom, val, List.prod_cons, List.sum_cons] using hit
  obtain ⟨hs, hp, hl⟩ := digit_statistics ds hd
  have epos : 0 < e := by
    have : 0 < ds.count 5 := List.count_pos_iff.mpr h5
    dsimp [e]; omega
  have cap : e ≤ 8 := five_budget last hd hit
  have gC : 5 ^ e ∣ ds.prod * ds.sum := five_power_dvd ds hd
  have gk : 5 ^ e ∣ k := gC.trans hit
  have seven_if : 2 ≤ e → 7 ∈ ds := by
    intro le
    have tr := five_suffix (e := 2) (by decide) (by decide) last hd ((pow_dvd_pow 5 le).trans gk)
    have hv : k % 10 ^ 2 = 75 := by simpa using tr
    have hm : 7 ∈ Nat.digits 10 (k % 10 ^ 2) := by rw [hv]; decide
    rw [digits_of_tail hd] at hm
    exact List.mem_of_mem_take hm
  have three_if : 3 ≤ e → 3 ∈ ds := by
    intro le
    have tr := five_suffix (e := 3) (by decide) (by decide) last hd ((pow_dvd_pow 5 le).trans gk)
    have hv : k % 10 ^ 3 = 375 := by simpa using tr
    have hm : 3 ∈ Nat.digits 10 (k % 10 ^ 3) := by rw [hv]; decide
    rw [digits_of_tail hd] at hm
    exact List.mem_of_mem_take hm
  have sum9 : 3 ∈ ds ∨ 9 ∈ ds → 9 ∣ ds.sum := by
    rintro (h | h)
    · exact nine_dvd_sum (List.dvd_prod h) hit
    · exact nine_dvd_sum ((by decide : 3 ∣ 9).trans (List.dvd_prod h)) hit
  have has7 : 7 ∈ ds := by
    by_contra no7
    have z7 := List.count_eq_zero.mpr no7
    have pos5 := List.count_pos_iff.mpr (show 5 ∈ ds from h5)
    have low : e < 2 := by by_contra! he; exact no7 (seven_if he)
    have c5 : ds.count 5 = 1 := by dsimp [e] at low; omega
    have any : 3 ∈ ds ∨ 9 ∈ ds := by
      by_contra! missing
      have h3 := List.count_eq_zero.mpr missing.1
      have h9 := List.count_eq_zero.mpr missing.2
      change 11 < ds.length at long
      omega
    have := sum9 any
    omega
  by_cases other : 3 ∈ ds ∨ 9 ∈ ds
  · let t := ([0, 5, 75, 375, 9375, 59375, 359375, 3359375, 93359375] : List ℕ).getD e 0
    have sf := five_suffix epos (by omega) last hd gk
    have len : (Nat.digits 10 (k % 10 ^ e)).length = e := by
      rw [digits_of_tail hd, List.length_take, Nat.min_eq_left]
      change e ≤ L
      omega
    have suffix : k % 10 ^ e = t := long_suffix cap len sf
    apply mixed k long odd hd h5 has7 other (sum9 other) epos cap suffix
    have cut : k / 5 ^ e = 2 ^ e * (k / 10 ^ e) + t / 5 ^ e := by
      calc
        k / 5 ^ e = (t + 5 ^ e * (2 ^ e * (k / 10 ^ e))) / 5 ^ e := by
          congr 1
          rw [← suffix, ← Nat.mul_assoc, ← mul_pow, show (5:ℕ)*2 = 10 by decide, Nat.mod_add_div]
        _ = _ := by rw [Nat.add_mul_div_left _ _ (by positivity)]; omega
    rw [← cut]
    exact Nat.div_dvd_div gC hit
  · push Not at other
    obtain ⟨n3, n9⟩ := other
    have twos : ∀ d ∈ tail, d = 5 ∨ d = 7 := by
      intro d hm
      have hm' : d ∈ ds := by rw [decom]; simp [hm]
      rcases hd d hm' with h | h | h | h
      · exact False.elim (n3 (h ▸ hm'))
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (n9 (h ▸ hm'))
    have c5pos := List.count_pos_iff.mpr (show 5 ∈ ds from h5)
    have low : e < 3 := by by_contra! he; exact n3 (three_if he)
    have c5le : ds.count 5 ≤ 2 := by dsimp [e] at low; omega
    have pk : 7 ∣ k := ((List.dvd_prod has7).trans (dvd_mul_right ds.prod ds.sum)).trans hit
    have c5 : ds.count 5 = 2 := by
      by_contra! bad
      have h1 : ds.count 5 = 1 := by omega
      have h0 : 5 ∉ tail := List.count_eq_zero.mp (by simpa [decom] using h1)
      have v := all_sevens tail (fun d hm => (twos d hm).resolve_left (by rintro rfl; exact h0 hm))
      have eq : 9 * k + 25 = 7 * (10 * 10 ^ tail.length) := by omega
      omega
    have ct : tail.count 5 = 1 := by simpa [decom] using c5
    obtain ⟨i, hi, hv⟩ := single_five tail twos ct
    let j := i + 1
    have lens : L = tail.length + 1 := by simp [L, decom]
    have jl : j < L := by dsimp [j]; omega
    have eq : 9 * k + 25 + 18 * 10 ^ j = 7 * 10 ^ L := by
      simp only [lens, j, pow_succ]
      omega
    have h7 : 7 ∣ 9 * k + (25 + 18 * 10 ^ j) := by
      rw [← Nat.add_assoc, eq]; exact dvd_mul_right _ _
    have mj : j % 6 = 3 := seventh_residue ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right pk 9)).mpr h7)
    have c3 := List.count_eq_zero.mpr n3
    have c9 := List.count_eq_zero.mpr n9
    have c7 : ds.count 7 = L - 2 := by dsimp [L]; omega
    have sp : ds.prod = 25 * 7 ^ (L - 2) := by simp [hp, c3, c9, c7, c5]
    have ss : ds.sum = 7 * L - 4 := by change 11 < ds.length at long; dsimp [L]; omega
    have rep : (25 * 7 ^ (L - 2)) * (7 * L - 4) ∣ k := by
      change ds.prod * ds.sum ∣ k at hit
      rwa [sp, ss] at hit
    have d7 : 7 ^ (L - 2) ∣ k :=
      ((dvd_mul_left _ 25).trans (dvd_mul_right _ (7 * L - 4))).trans rep
    have large := two_letter_gap long jl mj d7 eq
    have edges (capL : L ≤ 10^20) : 1000 < j ∧ 1000 < L-j := by
      apply end_positions_window capL (by dsimp [j]; omega) jl
      have dk : 7^40 ∣ k := (pow_dvd_pow 7 (by omega : 40 ≤ L-2)).trans d7
      have z : 9*k ≡ 0 [MOD 7^40] := (dvd_mul_of_dvd_right dk 9).modEq_zero_nat
      rw [← eq, Nat.add_assoc]
      simpa only [zero_add] using z.add_right (25+18*10^j)
    apply two L j large odd jl mj edges
    have sub : 7 * 10 ^ L - 25 - 18 * 10 ^ j = 9 * k := by
      rw [← eq, Nat.add_right_comm (9 * k) 25, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have coeff : 225 * 7 ^ (L - 2) * (7 * L - 4) = 9 * (25 * 7 ^ (L - 2) * (7 * L - 4)) := by ring
    rw [sub, coeff]
    exact Nat.mul_dvd_mul_left 9 rep

end

end OMA.R_oeis_a398768_R1_H1_R1_H3_R1
