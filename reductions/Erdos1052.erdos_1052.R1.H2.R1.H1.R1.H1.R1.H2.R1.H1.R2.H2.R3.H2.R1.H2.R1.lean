import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H2_R1

-- Credit: @pmaster, with OpenAI Codex.
-- The prime-factor table of Fermat Search supplied the candidate roots.
-- The closure and uniqueness implications are from the merged kernel_balance_one
-- and facts lemmas. The seven root congruences and all primality claims are
-- proved below. Each forbidden Fermat level excludes every odd multiplier.

namespace E11NewLevels

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem iter_sq_mod (p k : ℕ) :
    (fun r => r ^ 2 % p)^[k] (2 % p) = 2 ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem root_lifts (p s : ℕ) {u : ℕ} (hu : Odd u)
    (h : (fun r => r ^ 2 % p)^[s] (2 % p) + 1 = p) : p ∣ 2^(2^s*u)+1 := by
  rw [iter_sq_mod] at h
  have hd : p ∣ 2^(2^s)+1 := by
    have split := Nat.div_add_mod (2 ^ (2 ^ s)) p
    refine ⟨2 ^ (2 ^ s) / p + 1, ?_⟩
    rw [mul_add, mul_one]
    omega
  apply hd.trans
  have hz := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ s)) 1 hu
  rwa [one_pow, ← pow_mul] at hz

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_11783 : Nat.Prime 11783 := by
  refine lucas_primality 11783 (5 : ZMod 11783) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 11783 - 1 = [2^1, 43^1, 137^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 137 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_158881973 : Nat.Prime 158881973 := by
  refine lucas_primality 158881973 (2 : ZMod 158881973) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 158881973 - 1 = [2^2, 3371^1, 11783^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3371 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 11783 := (Nat.prime_dvd_prime_iff_eq hq prime_11783).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_76459067246115642538831634131564386844673 : Nat.Prime 76459067246115642538831634131564386844673 := by
  refine lucas_primality 76459067246115642538831634131564386844673 (3 : ZMod 76459067246115642538831634131564386844673) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 76459067246115642538831634131564386844673 - 1 = [2^97, 3037^1, 158881973^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3037 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 158881973 := (Nat.prime_dvd_prime_iff_eq hq prime_158881973).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_36229 : Nat.Prime 36229 := by
  refine lucas_primality 36229 (2 : ZMod 36229) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 36229 - 1 = [2^2, 3^1, 3019^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3019 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_4057649 : Nat.Prime 4057649 := by
  refine lucas_primality 4057649 (3 : ZMod 4057649) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 4057649 - 1 = [2^4, 7^1, 36229^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 36229 := (Nat.prime_dvd_prime_iff_eq hq prime_36229).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_14433470273 : Nat.Prime 14433470273 := by
  refine lucas_primality 14433470273 (3 : ZMod 14433470273) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 14433470273 - 1 = [2^6, 13^1, 149^1, 173^1, 673^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 149 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 173 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 673 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_8453027931784477309850388309101819121893377 : Nat.Prime 8453027931784477309850388309101819121893377 := by
  refine lucas_primality 8453027931784477309850388309101819121893377 (5 : ZMod 8453027931784477309850388309101819121893377) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 8453027931784477309850388309101819121893377 - 1 = [2^101, 3^1, 7^1, 11^1, 14433470273^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 14433470273 := (Nat.prime_dvd_prime_iff_eq hq prime_14433470273).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_778777 : Nat.Prime 778777 := by
  refine lucas_primality 778777 (5 : ZMod 778777) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 778777 - 1 = [2^3, 3^1, 37^1, 877^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 877 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_943951 : Nat.Prime 943951 := by
  refine lucas_primality 943951 (6 : ZMod 943951) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 943951 - 1 = [2^1, 3^1, 5^2, 7^1, 29^1, 31^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_4563438810603420826872624280490561141381005313 : Nat.Prime 4563438810603420826872624280490561141381005313 := by
  refine lucas_primality 4563438810603420826872624280490561141381005313 (3 : ZMod 4563438810603420826872624280490561141381005313) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 4563438810603420826872624280490561141381005313 - 1 = [2^120, 3637^1, 943951^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3637 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 943951 := (Nat.prime_dvd_prime_iff_eq hq prime_943951).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_111331351706159727817280425663664652445286401 : Nat.Prime 111331351706159727817280425663664652445286401 := by
  refine lucas_primality 111331351706159727817280425663664652445286401 (31 : ZMod 111331351706159727817280425663664652445286401) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 111331351706159727817280425663664652445286401 - 1 = [2^124, 3^1, 5^2, 7^1, 13^2, 59^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_28837 : Nat.Prime 28837 := by
  refine lucas_primality 28837 (2 : ZMod 28837) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 28837 - 1 = [2^2, 3^4, 89^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 89 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_173023 : Nat.Prime 173023 := by
  refine lucas_primality 173023 (3 : ZMod 173023) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 173023 - 1 = [2^1, 3^1, 28837^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 28837 := (Nat.prime_dvd_prime_iff_eq hq prime_28837).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_24870017 : Nat.Prime 24870017 := by
  refine lucas_primality 24870017 (3 : ZMod 24870017) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 24870017 - 1 = [2^7, 331^1, 587^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 331 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 587 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_2472278649937 : Nat.Prime 2472278649937 := by
  refine lucas_primality 2472278649937 (5 : ZMod 2472278649937) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 2472278649937 - 1 = [2^4, 3^1, 19^1, 109^1, 24870017^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 109 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 24870017 := (Nat.prime_dvd_prime_iff_eq hq prime_24870017).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_46842071212744845599962218807393559947324348854918184961 : Nat.Prime 46842071212744845599962218807393559947324348854918184961 := by
  refine lucas_primality 46842071212744845599962218807393559947324348854918184961 (7 : ZMod 46842071212744845599962218807393559947324348854918184961) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 46842071212744845599962218807393559947324348854918184961 - 1 = [2^135, 3^1, 5^1, 29^1, 2472278649937^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 2472278649937 := (Nat.prime_dvd_prime_iff_eq hq prime_2472278649937).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_64063 : Nat.Prime 64063 := by
  refine lucas_primality 64063 (3 : ZMod 64063) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 64063 - 1 = [2^1, 3^2, 3559^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3559 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_13235038053749721162769301995307025251972223086886913 : Nat.Prime 13235038053749721162769301995307025251972223086886913 := by
  refine lucas_primality 13235038053749721162769301995307025251972223086886913 (7 : ZMod 13235038053749721162769301995307025251972223086886913) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 13235038053749721162769301995307025251972223086886913 - 1 = [2^148, 3^1, 193^1, 64063^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 193 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 64063 := (Nat.prime_dvd_prime_iff_eq hq prime_64063).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_249811 : Nat.Prime 249811 := by
  refine lucas_primality 249811 (2 : ZMod 249811) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 249811 - 1 = [2^1, 3^1, 5^1, 11^1, 757^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 757 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_287733134849521512021350451441018219494761719398401 : Nat.Prime 287733134849521512021350451441018219494761719398401 := by
  refine lucas_primality 287733134849521512021350451441018219494761719398401 (13 : ZMod 287733134849521512021350451441018219494761719398401) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 287733134849521512021350451441018219494761719398401 - 1 = [2^157, 3^2, 5^2, 7^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem prime_68749 : Nat.Prime 68749 := by
  refine lucas_primality 68749 (6 : ZMod 68749) (by reduce_mod_char) (fun q hq hd => ?_)
  have factor : 68749 - 1 = [2^2, 3^1, 17^1, 337^1].prod := by norm_num
  rw [factor] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have hh : _ = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide
  · have hh : _ = 337 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem exclude (P : Finset ℕ) {s u : ℕ} (hu : Odd u)
    (child : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (root : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2^(2^s*u)+1 → q ∈ P)
    (unique : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p+1 → q ∣ r+1 → p = r)
    (square : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ P, ¬ q*q ∣ p+1) : s ∉ ([94, 96, 116, 122, 132, 146, 150] : List ℕ) := by
  intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · subst s
    have m76459067246115642538831634131564386844673 : 76459067246115642538831634131564386844673 ∈ P := root _ prime_76459067246115642538831634131564386844673 (by decide) (by decide) (root_lifts 76459067246115642538831634131564386844673 94 hu (by decide +kernel))
    have m4057649 : 4057649 ∈ P := child _ prime_4057649 (by decide) (by decide) _ m76459067246115642538831634131564386844673 (by decide +kernel)
    exact square 5 (by norm_num) (by decide) (by decide) _ m4057649 (by decide +kernel)
  · subst s
    have m8453027931784477309850388309101819121893377 : 8453027931784477309850388309101819121893377 ∈ P := root _ prime_8453027931784477309850388309101819121893377 (by decide) (by decide) (root_lifts 8453027931784477309850388309101819121893377 96 hu (by decide +kernel))
    have m778777 : 778777 ∈ P := child _ prime_778777 (by decide) (by decide) _ m8453027931784477309850388309101819121893377 (by decide +kernel)
    have m13 : 13 ∈ P := child _ (by norm_num) (by decide) (by decide) _ m778777 (by decide +kernel)
    exact (by decide : 778777 ≠ 13) (unique 7 (by norm_num) (by decide) (by decide) _ m778777 _ m13 (by decide +kernel) (by decide +kernel))
  · subst s
    have m4563438810603420826872624280490561141381005313 : 4563438810603420826872624280490561141381005313 ∈ P := root _ prime_4563438810603420826872624280490561141381005313 (by decide) (by decide) (root_lifts 4563438810603420826872624280490561141381005313 116 hu (by decide +kernel))
    exact square 29 (by norm_num) (by decide) (by decide) _ m4563438810603420826872624280490561141381005313 (by decide +kernel)
  · subst s
    have m111331351706159727817280425663664652445286401 : 111331351706159727817280425663664652445286401 ∈ P := root _ prime_111331351706159727817280425663664652445286401 (by decide) (by decide) (root_lifts 111331351706159727817280425663664652445286401 122 hu (by decide +kernel))
    have m173023 : 173023 ∈ P := child _ prime_173023 (by decide) (by decide) _ m111331351706159727817280425663664652445286401 (by decide +kernel)
    have m5407 : 5407 ∈ P := child _ (by norm_num) (by decide) (by decide) _ m173023 (by decide +kernel)
    exact square 13 (by norm_num) (by decide) (by decide) _ m5407 (by decide +kernel)
  · subst s
    have m46842071212744845599962218807393559947324348854918184961 : 46842071212744845599962218807393559947324348854918184961 ∈ P := root _ prime_46842071212744845599962218807393559947324348854918184961 (by decide) (by decide) (root_lifts 46842071212744845599962218807393559947324348854918184961 132 hu (by decide +kernel))
    have m727 : 727 ∈ P := child _ (by norm_num) (by decide) (by decide) _ m46842071212744845599962218807393559947324348854918184961 (by decide +kernel)
    exact (by decide : 46842071212744845599962218807393559947324348854918184961 ≠ 727) (unique 7 (by norm_num) (by decide) (by decide) _ m46842071212744845599962218807393559947324348854918184961 _ m727 (by decide +kernel) (by decide +kernel))
  · subst s
    have m13235038053749721162769301995307025251972223086886913 : 13235038053749721162769301995307025251972223086886913 ∈ P := root _ prime_13235038053749721162769301995307025251972223086886913 (by decide) (by decide) (root_lifts 13235038053749721162769301995307025251972223086886913 146 hu (by decide +kernel))
    have m249811 : 249811 ∈ P := child _ prime_249811 (by decide) (by decide) _ m13235038053749721162769301995307025251972223086886913 (by decide +kernel)
    exact square 19 (by norm_num) (by decide) (by decide) _ m249811 (by decide +kernel)
  · subst s
    have m287733134849521512021350451441018219494761719398401 : 287733134849521512021350451441018219494761719398401 ∈ P := root _ prime_287733134849521512021350451441018219494761719398401 (by decide) (by decide) (root_lifts 287733134849521512021350451441018219494761719398401 150 hu (by decide +kernel))
    have m68749 : 68749 ∈ P := child _ prime_68749 (by decide) (by decide) _ m287733134849521512021350451441018219494761719398401 (by decide +kernel)
    exact square 5 (by norm_num) (by decide) (by decide) _ m68749 (by decide +kernel)

end E11NewLevels

namespace E11NewLevels
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

theorem exclude_original (n s u : ℕ) (hu : Odd u) (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (ha : n.factorization 2=2^s*u) :
    s ∉ ([94,96,116,122,132,146,150] : List ℕ) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3sq : 3^2 ∣ n := ((hiff 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (by decide : 3 ∣ 3^2).trans h3sq
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3pf (by decide) simple
  rw [ha] at E
  have kernel_three : ∀ c : ℕ, c.Prime → c ∣ 3^(n.factorization 3) → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨S1,S2,S3,-,-,S6,-,-⟩ := facts hP kernel_three E
  apply exclude _ hu
  · exact fun q hq h2 h3 => S1 q hq h2 (by simpa using h3)
  · exact fun q hq h2 h3 => S2 q hq h2 (by simpa using h3)
  · exact fun q hq h2 h3 => S3 q hq h2 (by simpa using h3)
  · exact fun q hq h2 h3 => S6 q hq h2 (by simpa using h3)

end E11NewLevels

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H2_R1_H2_R1

def H1 : Prop := ∃B : ℕ, ∀ n s : ℕ, 0<s → 1000^6 < 2^s → Erdos1052.IsUnitaryPerfect n →
  (∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 2=2^s →
  n.factorization 3=11 → 5∣n → (∀p : ℕ,p.Prime → ¬p*p∣2^(2^s)+1) →
  3≤(2^(2^s)+1).primeFactors.card →
  (∃z∈(2^(2^s)+1).primeFactors,z%3=2 ∧ orderOf (2:ZMod z)=2^(s+1)) →
  s ∉ ([94,96,116,122,132,146,150] : List ℕ) → 2^s≤B

def H2 : Prop := ∃B : ℕ,∀n s u : ℕ, 0<s → 1<u → Odd u → 1000^6<2^s*u → Erdos1052.IsUnitaryPerfect n →
  (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 2=2^s*u →
  n.factorization 3=11 → 5∣n →
  (∀p : ℕ,p.Prime → ¬p*p∣2^(2^s*u)+1) → 3≤(2^(2^s*u)+1).primeFactors.card →
  (∀d∈u.divisors,∃p∈(2^(2^s*u)+1).primeFactors,p.Prime ∧
    orderOf (2:ZMod p)=2^(s+1)*d ∧ 2^(s+1)*d∣p-1) →
  u.divisors.card≤(2^(2^s*u)+1).primeFactors.card →
  (∃z∈(2^(2^s*u)+1).primeFactors,z%3=2 ∧ z∣2^(2^s)+1 ∧ orderOf (2:ZMod z)=2^(s+1)) →
  (∀p∈(2^(2^s*u)+1).primeFactors,p%3=2 → p∣2^(2^s)+1) → s ∉ ([94,96,116,122,132,146,150] : List ℕ) → 2^s*u≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H2_R1.H2 := by
  rintro ⟨B1,h1⟩ ⟨B2,h2⟩
  refine ⟨max B1 B2,?_⟩
  intro n s u hs hu hlarge hn hiff ha he h5 hsquare hcard hor hdiv hz hbase
  have hlevels := E11NewLevels.exclude_original n s u hu hn hiff ha
  by_cases hone : u=1
  · subst u
    simp only [Nat.mul_one] at *
    obtain ⟨z,hz,hmod,_,horder⟩ := hz
    exact (h1 n s hs hlarge hn hiff ha he h5 hsquare hcard ⟨z,hz,hmod,horder⟩ hlevels).trans (le_max_left _ _)
  · have up : 1<u := by obtain ⟨k,hk⟩ := hu; omega
    exact (h2 n s u hs up hu hlarge hn hiff ha he h5 hsquare hcard hor hdiv hz hbase hlevels).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H2_R1_H2_R1
