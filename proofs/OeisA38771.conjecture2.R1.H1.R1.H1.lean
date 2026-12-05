import OMAReductions.R_OeisA38771_conjecture2_R1_H1_R1

/-!
# OeisA38771.conjecture2.R1.H1.R1.H1

For each `n ≤ 82` an explicit composite `c = d * e` (both factors primes `≥ p_n`, so `c < p_n ^ 3`)
makes `p_0 ⋯ p_(n-1) + c` prime. Each such prime, and every large prime used along the way, is
proved prime by Pocklington's criterion (proved below) with the modular powers evaluated by the
kernel; primes below `10 ^ 6` are proved by `norm_num`. `Nat.nth Nat.Prime j` for `j ≤ 82` is read
off a table of prime counts that the kernel checks against trial division. The certificates were
found with PARI/GP (`factor`) and are checked here from scratch.
-/

namespace PfA38771

/-- The first 83 primes. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431]

/-- `CT.getD m 0` is the number of primes below `m`, for `m ≤ 432`. -/
def CT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83]

end PfA38771

namespace PfA38771

open Finset

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PfA38771

namespace PfA38771

open Finset

-- Small primes by trial division (used only below 432)

def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range (Nat.sqrt n + 1)).all (fun m => Nat.blt m 2 || Nat.blt 0 (n % m))

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hle : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
    have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac (by omega) with h | h
    · exact absurd hm.two_le (by omega)
    · omega
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_cases h2 : m < 2
    · exact Or.inl h2
    · right
      by_contra h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd m hd with h | h
      · omega
      · have := Nat.sqrt_lt_self (show 1 < n by have := hp.two_le; omega)
        omega

-- Counting primes below 432 against the table CT

/-- Consecutive entries of a count table differ by the primality of their index. -/
def ctOK : List ℕ → ℕ → Bool
  | a :: b :: rest, m => Nat.beq b (a + cond (isPrimeB m) 1 0) && ctOK (b :: rest) (m + 1)
  | _, _ => true

theorem ctOK_spec : ∀ (l : List ℕ) (m i : ℕ), ctOK l m = true → i + 1 < l.length →
    l.getD (i + 1) 0 = l.getD i 0 + cond (isPrimeB (m + i)) 1 0
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, m, i, hc, hi => by
    simp only [ctOK, Bool.and_eq_true, Nat.beq_eq] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := ctOK_spec (b :: rest) (m + 1) i hc.2 (by simp at hi ⊢; omega)
      rw [show m + 1 + i = m + (i + 1) by omega] at this
      simpa using this

set_option maxHeartbeats 0 in
theorem ct_ok : ctOK CT 0 = true ∧ CT.length = 433 ∧ CT.getD 0 0 = 0 := by decide +kernel

theorem count_CT (m : ℕ) (hm : m ≤ 432) : Nat.count Nat.Prime m = CT.getD m 0 := by
  obtain ⟨hc, hl, h0⟩ := ct_ok
  induction m with
  | zero => rw [Nat.count_zero]; exact h0.symm
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), ctOK_spec CT 0 m hc (by omega), zero_add]
    congr 1
    cases hb : isPrimeB m
    · have : ¬ m.Prime := fun hp => by rw [(isPrimeB_iff m).mpr hp] at hb; exact absurd hb (by decide)
      simp [this]
    · simp [(isPrimeB_iff m).mp hb]

noncomputable def pB : Bool :=
  (List.range 83).all (fun j =>
    isPrimeB (P.getD j 0) && Nat.beq (CT.getD (P.getD j 0) 0) j && Nat.ble (P.getD j 0) 432)

set_option maxHeartbeats 0 in
theorem pB_ok : pB = true := by decide +kernel

theorem nth_P (j : ℕ) (hj : j < 83) : Nat.nth Nat.Prime j = P.getD j 0 := by
  have h := pB_ok
  simp only [pB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hc⟩, hle⟩ := h j hj
  have hc' : Nat.count Nat.Prime (P.getD j 0) = j := by rw [count_CT _ hle]; exact hc
  conv_lhs => rw [← hc']
  exact Nat.nth_count ((isPrimeB_iff _).mp hp)

/-- The primorial `p_0 ⋯ p_(n-1)`, computed from the table. -/
def Qf (n : ℕ) : ℕ := ∏ j ∈ range n, P.getD j 0

theorem prod_nth (n : ℕ) (hn : n ≤ 82) : ∏ j ∈ range n, Nat.nth Nat.Prime j = Qf n :=
  Finset.prod_congr rfl fun j hj => nth_P j (by simp at hj; omega)

/-- The same primorial as a running product over the list `P` (cheap for the kernel). -/
def Ql : List ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | [], _ + 1, acc => acc
  | p :: l, k + 1, acc => Ql l k (acc * p)

theorem Ql_eq (l : List ℕ) (k acc : ℕ) (hk : k ≤ l.length) :
    Ql l k acc = acc * ∏ j ∈ range k, l.getD j 0 := by
  induction l generalizing k acc with
  | nil =>
    cases k with
    | zero => simp [Ql]
    | succ k => simp at hk
  | cons p l ih =>
    cases k with
    | zero => simp [Ql]
    | succ k =>
      rw [Ql, ih k _ (by simp at hk; omega), Finset.prod_range_succ']
      simp [mul_comm, mul_left_comm, mul_assoc]

theorem Qf_eq (n : ℕ) (hn : n ≤ 83) : Qf n = Ql P n 1 := by
  rw [Ql_eq P n 1 (by rw [show P.length = 83 by rfl]; exact hn), one_mul, Qf]

end PfA38771

namespace PfA38771

-- Witnesses: c = Wc[n], with the factor Wd[n]

def Wc : List ℕ := [4, 9, 25, 49, 121, 221, 289, 551, 667, 899, 1147, 1591, 4469, 1849, 2773, 3551, 7729, 4819, 4757, 5041, 7519, 7663, 8549, 22339, 10379, 13231, 11227, 14659, 11881, 29041, 32639, 18209, 22331, 20989, 22499, 27331, 42547, 29503, 40247, 103973, 73211, 32761, 40301, 59251, 49447, 100097, 64777, 50621, 61517, 62059, 63143, 57599, 67721, 79567, 128243, 191201, 214393, 85907, 245699, 136847, 144047, 153239, 304237, 203083, 178723, 230459, 158549, 276677, 200219, 194393, 193091, 161191, 154507, 575539, 164107, 993119, 263353, 1069121, 954781, 957469, 455453, 542669, 277133]

def Wd : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431]

noncomputable def wB : Bool :=
  (List.range 83).all (fun n =>
    Nat.blt 1 (Wc.getD n 0) && Nat.ble 2 (Wd.getD n 0) && Nat.blt (Wd.getD n 0) (Wc.getD n 0) &&
      Nat.beq (Wc.getD n 0 % Wd.getD n 0) 0 && Nat.blt (Wc.getD n 0) (P.getD n 0 ^ 3))

set_option maxHeartbeats 0 in
theorem wB_ok : wB = true := by decide +kernel

-- Primality certificates

theorem s0 : Nat.Prime 5 := by norm_num

theorem s1 : Nat.Prime 11 := by norm_num

theorem s2 : Nat.Prime 31 := by norm_num

theorem s3 : Nat.Prime 79 := by norm_num

theorem s4 : Nat.Prime 331 := by norm_num

theorem s5 : Nat.Prime 2531 := by norm_num

theorem s6 : Nat.Prime 30319 := by norm_num

theorem s7 : Nat.Prime 511061 := by norm_num

theorem s8 : Nat.Prime 2 := by norm_num

theorem s9 : Nat.Prime 3 := by norm_num

theorem s10 : Nat.Prime 808363 := by norm_num

set_option maxHeartbeats 0 in
theorem c11 : Nat.Prime 9700357 :=
  pock_of 9700357 ((9700357 - 1) / fprod [(2, 2), (3, 1), (808363, 1)]) 11 24 [(2, 2), (3, 1), (808363, 1)] ⟨s8, s9, s10, trivial⟩ (by decide +kernel)

theorem s12 : Nat.Prime 281 := by norm_num

theorem s13 : Nat.Prime 99241 := by norm_num

set_option maxHeartbeats 0 in
theorem c14 : Nat.Prime 223093769 :=
  pock_of 223093769 ((223093769 - 1) / fprod [(2, 3), (281, 1), (99241, 1)]) 3 28 [(2, 3), (281, 1), (99241, 1)] ⟨s8, s12, s13, trivial⟩ (by decide +kernel)

theorem s15 : Nat.Prime 71 := by norm_num

theorem s16 : Nat.Prime 179 := by norm_num

set_option maxHeartbeats 0 in
theorem c17 : Nat.Prime 6469694377 :=
  pock_of 6469694377 ((6469694377 - 1) / fprod [(2, 3), (3, 1), (71, 1), (179, 1)]) 5 33 [(2, 3), (3, 1), (71, 1), (179, 1)] ⟨s8, s9, s15, s16, trivial⟩ (by decide +kernel)

theorem s18 : Nat.Prime 103 := by norm_num

theorem s19 : Nat.Prime 131 := by norm_num

set_option maxHeartbeats 0 in
theorem c20 : Nat.Prime 200560491721 :=
  pock_of 200560491721 ((200560491721 - 1) / fprod [(2, 3), (3, 3), (5, 1), (103, 1), (131, 1)]) 11 38 [(2, 3), (3, 3), (5, 1), (103, 1), (131, 1)] ⟨s8, s9, s0, s18, s19, trivial⟩ (by decide +kernel)

theorem s21 : Nat.Prime 7 := by norm_num

theorem s22 : Nat.Prime 29 := by norm_num

theorem s23 : Nat.Prime 257 := by norm_num

theorem s24 : Nat.Prime 19 := by norm_num

theorem s25 : Nat.Prime 4051 := by norm_num

set_option maxHeartbeats 0 in
theorem c26 : Nat.Prime 3232699 :=
  pock_of 3232699 ((3232699 - 1) / fprod [(2, 1), (3, 1), (7, 1), (19, 1), (4051, 1)]) 2 22 [(2, 1), (3, 1), (7, 1), (19, 1), (4051, 1)] ⟨s8, s9, s21, s24, s25, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c27 : Nat.Prime 3710369069639 :=
  pock_of 3710369069639 ((3710369069639 - 1) / fprod [(2, 1), (7, 1), (11, 1), (29, 1), (257, 1), (3232699, 1)]) 11 42 [(2, 1), (7, 1), (11, 1), (29, 1), (257, 1), (3232699, 1)] ⟨s8, s21, s1, s22, s23, c26, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c28 : Nat.Prime 7420738139279 :=
  pock_of 7420738139279 ((7420738139279 - 1) / fprod [(2, 1), (3710369069639, 1)]) 11 43 [(2, 1), (3710369069639, 1)] ⟨s8, c27, trivial⟩ (by decide +kernel)

theorem s29 : Nat.Prime 953 := by norm_num

theorem s30 : Nat.Prime 1811 := by norm_num

set_option maxHeartbeats 0 in
theorem c31 : Nat.Prime 304250263529059 :=
  pock_of 304250263529059 ((304250263529059 - 1) / fprod [(2, 1), (3, 3), (7, 1), (11, 1), (953, 1), (1811, 1)]) 2 49 [(2, 1), (3, 3), (7, 1), (11, 1), (953, 1), (1811, 1)] ⟨s8, s9, s21, s1, s29, s30, trivial⟩ (by decide +kernel)

theorem s32 : Nat.Prime 101 := by norm_num

theorem s33 : Nat.Prime 43 := by norm_num

set_option maxHeartbeats 0 in
theorem c34 : Nat.Prime 3194041 :=
  pock_of 3194041 ((3194041 - 1) / fprod [(2, 3), (3, 1), (5, 1), (43, 1)]) 29 22 [(2, 3), (3, 1), (5, 1), (43, 1)] ⟨s8, s9, s0, s33, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c35 : Nat.Prime 70268903 :=
  pock_of 70268903 ((70268903 - 1) / fprod [(2, 1), (11, 1), (3194041, 1)]) 5 27 [(2, 1), (11, 1), (3194041, 1)] ⟨s8, s1, c34, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c36 : Nat.Prime 280372922971 :=
  pock_of 280372922971 ((280372922971 - 1) / fprod [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (70268903, 1)]) 7 39 [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (70268903, 1)] ⟨s8, s9, s0, s21, s24, c35, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c37 : Nat.Prime 13082761331672803 :=
  pock_of 13082761331672803 ((13082761331672803 - 1) / fprod [(2, 1), (3, 1), (7, 1), (11, 1), (101, 1), (280372922971, 1)]) 2 54 [(2, 1), (3, 1), (7, 1), (11, 1), (101, 1), (280372922971, 1)] ⟨s8, s9, s21, s1, s32, c36, trivial⟩ (by decide +kernel)

theorem s38 : Nat.Prime 79193 := by norm_num

theorem s39 : Nat.Prime 143831 := by norm_num

set_option maxHeartbeats 0 in
theorem c40 : Nat.Prime 614889782588494961 :=
  pock_of 614889782588494961 ((614889782588494961 - 1) / fprod [(2, 4), (5, 1), (79193, 1), (143831, 1)]) 3 60 [(2, 4), (5, 1), (79193, 1), (143831, 1)] ⟨s8, s0, s38, s39, trivial⟩ (by decide +kernel)

theorem s41 : Nat.Prime 23 := by norm_num

theorem s42 : Nat.Prime 575647 := by norm_num

set_option maxHeartbeats 0 in
theorem c43 : Nat.Prime 32589158477190052459 :=
  pock_of 32589158477190052459 ((32589158477190052459 - 1) / fprod [(2, 1), (3, 1), (7, 2), (23, 3), (575647, 1)]) 2 65 [(2, 1), (3, 1), (7, 2), (23, 3), (575647, 1)] ⟨s8, s9, s21, s41, s42, trivial⟩ (by decide +kernel)

theorem s44 : Nat.Prime 13 := by norm_num

theorem s45 : Nat.Prime 523 := by norm_num

theorem s46 : Nat.Prime 1667 := by norm_num

theorem s47 : Nat.Prime 55921 := by norm_num

set_option maxHeartbeats 0 in
theorem c48 : Nat.Prime 1565789 :=
  pock_of 1565789 ((1565789 - 1) / fprod [(2, 2), (7, 1), (55921, 1)]) 2 21 [(2, 2), (7, 1), (55921, 1)] ⟨s8, s21, s47, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c49 : Nat.Prime 3569998921 :=
  pock_of 3569998921 ((3569998921 - 1) / fprod [(2, 3), (3, 1), (5, 1), (19, 1), (1565789, 1)]) 7 32 [(2, 3), (3, 1), (5, 1), (19, 1), (1565789, 1)] ⟨s8, s9, s0, s24, c48, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c50 : Nat.Prime 3641591572261766371 :=
  pock_of 3641591572261766371 ((3641591572261766371 - 1) / fprod [(2, 1), (3, 2), (5, 1), (13, 1), (523, 1), (1667, 1), (3569998921, 1)]) 2 62 [(2, 1), (3, 2), (5, 1), (13, 1), (523, 1), (1667, 1), (3569998921, 1)] ⟨s8, s9, s0, s44, s45, s46, c49, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c51 : Nat.Prime 1922760350154212643889 :=
  pock_of 1922760350154212643889 ((1922760350154212643889 - 1) / fprod [(2, 4), (3, 1), (11, 1), (3641591572261766371, 1)]) 14 71 [(2, 4), (3, 1), (11, 1), (3641591572261766371, 1)] ⟨s8, s9, s1, c50, trivial⟩ (by decide +kernel)

theorem s52 : Nat.Prime 41 := by norm_num

theorem s53 : Nat.Prime 157 := by norm_num

theorem s54 : Nat.Prime 139 := by norm_num

theorem s55 : Nat.Prime 83207 := by norm_num

set_option maxHeartbeats 0 in
theorem c56 : Nat.Prime 23131547 :=
  pock_of 23131547 ((23131547 - 1) / fprod [(2, 1), (139, 1), (83207, 1)]) 2 25 [(2, 1), (139, 1), (83207, 1)] ⟨s8, s54, s55, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c57 : Nat.Prime 462630941 :=
  pock_of 462630941 ((462630941 - 1) / fprod [(2, 2), (5, 1), (23131547, 1)]) 2 29 [(2, 2), (5, 1), (23131547, 1)] ⟨s8, s0, c56, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c58 : Nat.Prime 117288381359406970988027 :=
  pock_of 117288381359406970988027 ((117288381359406970988027 - 1) / fprod [(2, 1), (29, 1), (41, 1), (157, 1), (462630941, 1)]) 2 77 [(2, 1), (29, 1), (41, 1), (157, 1), (462630941, 1)] ⟨s8, s22, s52, s53, c57, trivial⟩ (by decide +kernel)

theorem s59 : Nat.Prime 647 := by norm_num

theorem s60 : Nat.Prime 674957 := by norm_num

theorem s61 : Nat.Prime 4259 := by norm_num

set_option maxHeartbeats 0 in
theorem c62 : Nat.Prime 12241427768701 :=
  pock_of 12241427768701 ((12241427768701 - 1) / fprod [(2, 2), (3, 1), (5, 2), (13, 1), (4259, 1)]) 2 44 [(2, 2), (3, 1), (5, 2), (13, 1), (4259, 1)] ⟨s8, s9, s0, s44, s61, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c63 : Nat.Prime 7858321551080267055884131 :=
  pock_of 7858321551080267055884131 ((7858321551080267055884131 - 1) / fprod [(2, 1), (3, 1), (5, 1), (7, 2), (647, 1), (674957, 1), (12241427768701, 1)]) 15 83 [(2, 1), (3, 1), (5, 1), (7, 2), (647, 1), (674957, 1), (12241427768701, 1)] ⟨s8, s9, s0, s21, s59, s60, c62, trivial⟩ (by decide +kernel)

theorem s64 : Nat.Prime 43441 := by norm_num

theorem s65 : Nat.Prime 829 := by norm_num

set_option maxHeartbeats 0 in
theorem c66 : Nat.Prime 34479769 :=
  pock_of 34479769 ((34479769 - 1) / fprod [(2, 3), (3, 1), (829, 1)]) 17 26 [(2, 3), (3, 1), (829, 1)] ⟨s8, s9, s65, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c67 : Nat.Prime 557940830126698960967422909 :=
  pock_of 557940830126698960967422909 ((557940830126698960967422909 - 1) / fprod [(2, 2), (3, 2), (7, 1), (43441, 1), (34479769, 1)]) 13 89 [(2, 2), (3, 2), (7, 1), (43441, 1), (34479769, 1)] ⟨s8, s9, s21, s64, c66, trivial⟩ (by decide +kernel)

theorem s68 : Nat.Prime 1499 := by norm_num

theorem s69 : Nat.Prime 362333 := by norm_num

set_option maxHeartbeats 0 in
theorem c70 : Nat.Prime 9776469007 :=
  pock_of 9776469007 ((9776469007 - 1) / fprod [(2, 1), (3, 2), (1499, 1), (362333, 1)]) 3 34 [(2, 1), (3, 2), (1499, 1), (362333, 1)] ⟨s8, s9, s68, s69, trivial⟩ (by decide +kernel)

theorem s71 : Nat.Prime 5807 := by norm_num

theorem s72 : Nat.Prime 127 := by norm_num

theorem s73 : Nat.Prime 467 := by norm_num

theorem s74 : Nat.Prime 1579 := by norm_num

set_option maxHeartbeats 0 in
theorem c75 : Nat.Prime 1474787 :=
  pock_of 1474787 ((1474787 - 1) / fprod [(2, 1), (467, 1), (1579, 1)]) 2 21 [(2, 1), (467, 1), (1579, 1)] ⟨s8, s73, s74, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c76 : Nat.Prime 3745958981 :=
  pock_of 3745958981 ((3745958981 - 1) / fprod [(2, 2), (5, 1), (127, 1), (1474787, 1)]) 3 32 [(2, 2), (5, 1), (127, 1), (1474787, 1)] ⟨s8, s0, s72, c75, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c77 : Nat.Prime 115724809830188441 :=
  pock_of 115724809830188441 ((115724809830188441 - 1) / fprod [(2, 3), (5, 1), (7, 1), (19, 1), (5807, 1), (3745958981, 1)]) 3 57 [(2, 3), (5, 1), (7, 1), (19, 1), (5807, 1), (3745958981, 1)] ⟨s8, s0, s21, s24, s71, c76, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c78 : Nat.Prime 40729680599249024150621331133 :=
  pock_of 40729680599249024150621331133 ((40729680599249024150621331133 - 1) / fprod [(2, 2), (3, 2), (9776469007, 1), (115724809830188441, 1)]) 5 96 [(2, 2), (3, 2), (9776469007, 1), (115724809830188441, 1)] ⟨s8, s9, c70, c77, trivial⟩ (by decide +kernel)

theorem s79 : Nat.Prime 47 := by norm_num

theorem s80 : Nat.Prime 193 := by norm_num

set_option maxHeartbeats 0 in
theorem c81 : Nat.Prime 331291063 :=
  pock_of 331291063 ((331291063 - 1) / fprod [(2, 1), (3, 2), (47, 1), (193, 1)]) 3 29 [(2, 1), (3, 2), (47, 1), (193, 1)] ⟨s8, s9, s79, s80, trivial⟩ (by decide +kernel)

theorem s82 : Nat.Prime 37 := by norm_num

theorem s83 : Nat.Prime 53 := by norm_num

set_option maxHeartbeats 0 in
theorem c84 : Nat.Prime 2078789851 :=
  pock_of 2078789851 ((2078789851 - 1) / fprod [(2, 1), (3, 2), (5, 2), (43, 1), (53, 1)]) 2 31 [(2, 1), (3, 2), (5, 2), (43, 1), (53, 1)] ⟨s8, s9, s0, s33, s83, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c85 : Nat.Prime 4856220294932424585053 :=
  pock_of 4856220294932424585053 ((4856220294932424585053 - 1) / fprod [(2, 2), (37, 1), (2078789851, 1)]) 2 73 [(2, 2), (37, 1), (2078789851, 1)] ⟨s8, s82, c84, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c86 : Nat.Prime 3217644767340672907899084562679 :=
  pock_of 3217644767340672907899084562679 ((3217644767340672907899084562679 - 1) / fprod [(2, 1), (331291063, 1), (4856220294932424585053, 1)]) 7 102 [(2, 1), (331291063, 1), (4856220294932424585053, 1)] ⟨s8, c81, c85, trivial⟩ (by decide +kernel)

theorem s87 : Nat.Prime 17 := by norm_num

theorem s88 : Nat.Prime 73 := by norm_num

theorem s89 : Nat.Prime 106411 := by norm_num

theorem s90 : Nat.Prime 173 := by norm_num

set_option maxHeartbeats 0 in
theorem c91 : Nat.Prime 4097333 :=
  pock_of 4097333 ((4097333 - 1) / fprod [(2, 2), (31, 1), (173, 1)]) 2 22 [(2, 2), (31, 1), (173, 1)] ⟨s8, s2, s90, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c92 : Nat.Prime 1089890579 :=
  pock_of 1089890579 ((1089890579 - 1) / fprod [(2, 1), (7, 1), (19, 1), (4097333, 1)]) 2 31 [(2, 1), (7, 1), (19, 1), (4097333, 1)] ⟨s8, s21, s24, c91, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c93 : Nat.Prime 41415842003 :=
  pock_of 41415842003 ((41415842003 - 1) / fprod [(2, 1), (19, 1), (1089890579, 1)]) 2 36 [(2, 1), (19, 1), (1089890579, 1)] ⟨s8, s24, c92, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c94 : Nat.Prime 267064515689275851355624018015129 :=
  pock_of 267064515689275851355624018015129 ((267064515689275851355624018015129 - 1) / fprod [(2, 3), (3, 1), (17, 1), (73, 1), (106411, 1), (41415842003, 1)]) 13 108 [(2, 3), (3, 1), (17, 1), (73, 1), (106411, 1), (41415842003, 1)] ⟨s8, s9, s87, s88, s89, c93, trivial⟩ (by decide +kernel)

theorem s95 : Nat.Prime 2243 := by norm_num

theorem s96 : Nat.Prime 83093 := by norm_num

theorem s97 : Nat.Prime 4597 := by norm_num

set_option maxHeartbeats 0 in
theorem c98 : Nat.Prime 7970627245399791437197657 :=
  pock_of 7970627245399791437197657 ((7970627245399791437197657 - 1) / fprod [(2, 3), (3, 2), (7, 4), (11, 1), (37, 1), (131, 1), (4597, 1)]) 13 83 [(2, 3), (3, 2), (7, 4), (11, 1), (37, 1), (131, 1), (4597, 1)] ⟨s8, s9, s21, s1, s82, s19, s97, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c99 : Nat.Prime 23768741896345550770650537601368689 :=
  pock_of 23768741896345550770650537601368689 ((23768741896345550770650537601368689 - 1) / fprod [(2, 4), (2243, 1), (83093, 1), (7970627245399791437197657, 1)]) 3 115 [(2, 4), (2243, 1), (83093, 1), (7970627245399791437197657, 1)] ⟨s8, s95, s96, c98, trivial⟩ (by decide +kernel)

theorem s100 : Nat.Prime 167 := by norm_num

theorem s101 : Nat.Prime 373 := by norm_num

set_option maxHeartbeats 0 in
theorem c102 : Nat.Prime 1229851237 :=
  pock_of 1229851237 ((1229851237 - 1) / fprod [(2, 2), (3, 1), (127, 1), (523, 1)]) 2 31 [(2, 2), (3, 1), (127, 1), (523, 1)] ⟨s8, s9, s72, s45, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c103 : Nat.Prime 12298512371 :=
  pock_of 12298512371 ((12298512371 - 1) / fprod [(2, 1), (5, 1), (1229851237, 1)]) 2 34 [(2, 1), (5, 1), (1229851237, 1)] ⟨s8, s0, c102, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c104 : Nat.Prime 2305567963945518424753102147331769301 :=
  pock_of 2305567963945518424753102147331769301 ((2305567963945518424753102147331769301 - 1) / fprod [(2, 2), (3, 1), (5, 2), (7, 1), (167, 1), (373, 1), (12298512371, 1)]) 10 121 [(2, 2), (3, 1), (5, 2), (7, 1), (167, 1), (373, 1), (12298512371, 1)] ⟨s8, s9, s0, s21, s100, s101, c103, trivial⟩ (by decide +kernel)

theorem s105 : Nat.Prime 631 := by norm_num

theorem s106 : Nat.Prime 277 := by norm_num

set_option maxHeartbeats 0 in
theorem c107 : Nat.Prime 4716793 :=
  pock_of 4716793 ((4716793 - 1) / fprod [(2, 3), (3, 4), (29, 1)]) 15 23 [(2, 3), (3, 4), (29, 1)] ⟨s8, s9, s22, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c108 : Nat.Prime 471679301 :=
  pock_of 471679301 ((471679301 - 1) / fprod [(2, 2), (5, 2), (4716793, 1)]) 3 29 [(2, 2), (5, 2), (4716793, 1)] ⟨s8, s0, c107, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c109 : Nat.Prime 23583965051 :=
  pock_of 23583965051 ((23583965051 - 1) / fprod [(2, 1), (5, 2), (471679301, 1)]) 2 35 [(2, 1), (5, 2), (471679301, 1)] ⟨s8, s0, c108, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c110 : Nat.Prime 130655166382541 :=
  pock_of 130655166382541 ((130655166382541 - 1) / fprod [(2, 2), (5, 1), (277, 1), (23583965051, 1)]) 2 47 [(2, 2), (5, 1), (277, 1), (23583965051, 1)] ⟨s8, s0, s106, c109, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c111 : Nat.Prime 659547279899066969 :=
  pock_of 659547279899066969 ((659547279899066969 - 1) / fprod [(2, 3), (631, 1), (130655166382541, 1)]) 3 60 [(2, 3), (631, 1), (130655166382541, 1)] ⟨s8, s105, c110, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c112 : Nat.Prime 232862364358497360900063316880507374297 :=
  pock_of 232862364358497360900063316880507374297 ((232862364358497360900063316880507374297 - 1) / fprod [(2, 3), (3, 1), (659547279899066969, 1)]) 5 128 [(2, 3), (3, 1), (659547279899066969, 1)] ⟨s8, s9, c111, trivial⟩ (by decide +kernel)

theorem s113 : Nat.Prime 11321 := by norm_num

theorem s114 : Nat.Prime 47137 := by norm_num

set_option maxHeartbeats 0 in
theorem c115 : Nat.Prime 1912129 :=
  pock_of 1912129 ((1912129 - 1) / fprod [(2, 6), (3, 1), (23, 1)]) 13 21 [(2, 6), (3, 1), (23, 1)] ⟨s8, s9, s41, trivial⟩ (by decide +kernel)

theorem s116 : Nat.Prime 60703 := by norm_num

set_option maxHeartbeats 0 in
theorem c117 : Nat.Prime 61917061 :=
  pock_of 61917061 ((61917061 - 1) / fprod [(2, 2), (3, 1), (5, 1), (17, 1), (60703, 1)]) 13 26 [(2, 2), (3, 1), (5, 1), (17, 1), (60703, 1)] ⟨s8, s9, s0, s87, s116, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c118 : Nat.Prime 41608264993 :=
  pock_of 41608264993 ((41608264993 - 1) / fprod [(2, 5), (3, 1), (7, 1), (61917061, 1)]) 5 36 [(2, 5), (3, 1), (7, 1), (61917061, 1)] ⟨s8, s9, s21, c117, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c119 : Nat.Prime 23984823528925228172706521638692258410869 :=
  pock_of 23984823528925228172706521638692258410869 ((23984823528925228172706521638692258410869 - 1) / fprod [(2, 2), (3, 3), (7, 1), (11321, 1), (47137, 1), (1912129, 1), (41608264993, 1)]) 2 135 [(2, 2), (3, 3), (7, 1), (11321, 1), (47137, 1), (1912129, 1), (41608264993, 1)] ⟨s8, s9, s21, s113, s114, c115, c118, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c120 : Nat.Prime 1166713 :=
  pock_of 1166713 ((1166713 - 1) / fprod [(2, 3), (3, 1), (173, 1)]) 5 21 [(2, 3), (3, 1), (173, 1)] ⟨s8, s9, s90, trivial⟩ (by decide +kernel)

theorem s121 : Nat.Prime 149 := by norm_num

theorem s122 : Nat.Prime 137 := by norm_num

theorem s123 : Nat.Prime 809 := by norm_num

set_option maxHeartbeats 0 in
theorem c124 : Nat.Prime 316317383 :=
  pock_of 316317383 ((316317383 - 1) / fprod [(2, 1), (137, 1), (809, 1)]) 5 29 [(2, 1), (137, 1), (809, 1)] ⟨s8, s122, s123, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c125 : Nat.Prime 238955640639691 :=
  pock_of 238955640639691 ((238955640639691 - 1) / fprod [(2, 1), (3, 1), (5, 1), (13, 2), (149, 1), (316317383, 1)]) 2 48 [(2, 1), (3, 1), (5, 1), (13, 2), (149, 1), (316317383, 1)] ⟨s8, s9, s0, s44, s121, c124, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c126 : Nat.Prime 2566376117594999414479597815340071648406351 :=
  pock_of 2566376117594999414479597815340071648406351 ((2566376117594999414479597815340071648406351 - 1) / fprod [(2, 1), (3, 1), (5, 2), (11, 1), (1166713, 1), (238955640639691, 1)]) 6 141 [(2, 1), (3, 1), (5, 2), (11, 1), (1166713, 1), (238955640639691, 1)] ⟨s8, s9, s0, s1, c120, c125, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c127 : Nat.Prime 50141191 :=
  pock_of 50141191 ((50141191 - 1) / fprod [(2, 1), (3, 1), (5, 1), (11, 2), (19, 1)]) 6 26 [(2, 1), (3, 1), (5, 1), (11, 2), (19, 1)] ⟨s8, s9, s0, s1, s24, trivial⟩ (by decide +kernel)

theorem s128 : Nat.Prime 599 := by norm_num

theorem s129 : Nat.Prime 2003 := by norm_num

set_option maxHeartbeats 0 in
theorem c130 : Nat.Prime 412785358663 :=
  pock_of 412785358663 ((412785358663 - 1) / fprod [(2, 1), (3, 1), (17, 1), (599, 1), (2003, 1)]) 3 39 [(2, 1), (3, 1), (17, 1), (599, 1), (2003, 1)] ⟨s8, s9, s87, s128, s129, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c131 : Nat.Prime 279734996817854936178276161872067809675026271 :=
  pock_of 279734996817854936178276161872067809675026271 ((279734996817854936178276161872067809675026271 - 1) / fprod [(2, 1), (3, 1), (5, 1), (11, 1), (331, 1), (50141191, 1), (412785358663, 1)]) 3 148 [(2, 1), (3, 1), (5, 1), (11, 1), (331, 1), (50141191, 1), (412785358663, 1)] ⟨s8, s9, s0, s1, s4, c127, c130, trivial⟩ (by decide +kernel)

theorem s132 : Nat.Prime 659 := by norm_num

theorem s133 : Nat.Prime 983 := by norm_num

theorem s134 : Nat.Prime 107 := by norm_num

set_option maxHeartbeats 0 in
theorem c135 : Nat.Prime 68052643 :=
  pock_of 68052643 ((68052643 - 1) / fprod [(2, 1), (3, 1), (7, 1), (19, 1), (107, 1)]) 3 27 [(2, 1), (3, 1), (7, 1), (19, 1), (107, 1)] ⟨s8, s9, s21, s24, s134, trivial⟩ (by decide +kernel)

theorem s136 : Nat.Prime 571 := by norm_num

theorem s137 : Nat.Prime 59419 := by norm_num

set_option maxHeartbeats 0 in
theorem c138 : Nat.Prime 3053542411 :=
  pock_of 3053542411 ((3053542411 - 1) / fprod [(2, 1), (3, 2), (5, 1), (571, 1), (59419, 1)]) 2 32 [(2, 1), (3, 2), (5, 1), (571, 1), (59419, 1)] ⟨s8, s9, s0, s136, s137, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c139 : Nat.Prime 31610054640417607788145206291543662493274719629 :=
  pock_of 31610054640417607788145206291543662493274719629 ((31610054640417607788145206291543662493274719629 - 1) / fprod [(2, 2), (659, 1), (983, 1), (68052643, 1), (3053542411, 1)]) 2 155 [(2, 2), (659, 1), (983, 1), (68052643, 1), (3053542411, 1)] ⟨s8, s132, s133, c135, c138, trivial⟩ (by decide +kernel)

theorem s140 : Nat.Prime 97 := by norm_num

theorem s141 : Nat.Prime 389 := by norm_num

theorem s142 : Nat.Prime 41879 := by norm_num

set_option maxHeartbeats 0 in
theorem c143 : Nat.Prime 1902383534505811451 :=
  pock_of 1902383534505811451 ((1902383534505811451 - 1) / fprod [(2, 1), (5, 2), (97, 1), (389, 1), (41879, 1)]) 2 61 [(2, 1), (5, 2), (97, 1), (389, 1), (41879, 1)] ⟨s8, s0, s140, s141, s142, trivial⟩ (by decide +kernel)

theorem s144 : Nat.Prime 211 := by norm_num

theorem s145 : Nat.Prime 383 := by norm_num

theorem s146 : Nat.Prime 27017 := by norm_num

theorem s147 : Nat.Prime 59 := by norm_num

theorem s148 : Nat.Prime 1709 := by norm_num

theorem s149 : Nat.Prime 9151 := by norm_num

set_option maxHeartbeats 0 in
theorem c150 : Nat.Prime 4239139321038134297 :=
  pock_of 4239139321038134297 ((4239139321038134297 - 1) / fprod [(2, 3), (7, 1), (59, 1), (1709, 1), (9151, 1)]) 3 62 [(2, 3), (7, 1), (59, 1), (1709, 1), (9151, 1)] ⟨s8, s21, s147, s148, s149, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c151 : Nat.Prime 1055117663320159655191549385419 :=
  pock_of 1055117663320159655191549385419 ((1055117663320159655191549385419 - 1) / fprod [(2, 1), (3, 1), (19, 1), (211, 1), (383, 1), (27017, 1), (4239139321038134297, 1)]) 2 100 [(2, 1), (3, 1), (19, 1), (211, 1), (383, 1), (27017, 1), (4239139321038134297, 1)] ⟨s8, s9, s24, s144, s145, s146, c150, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c152 : Nat.Prime 4014476939333036189094441199026045136645885265939 :=
  pock_of 4014476939333036189094441199026045136645885265939 ((4014476939333036189094441199026045136645885265939 - 1) / fprod [(2, 1), (1902383534505811451, 1), (1055117663320159655191549385419, 1)]) 2 162 [(2, 1), (1902383534505811451, 1), (1055117663320159655191549385419, 1)] ⟨s8, c143, c151, trivial⟩ (by decide +kernel)

theorem s153 : Nat.Prime 445463 := by norm_num

theorem s154 : Nat.Prime 311 := by norm_num

theorem s155 : Nat.Prime 601 := by norm_num

set_option maxHeartbeats 0 in
theorem c156 : Nat.Prime 2617614164423 :=
  pock_of 2617614164423 ((2617614164423 - 1) / fprod [(2, 1), (179, 1), (311, 1), (601, 1)]) 5 42 [(2, 1), (179, 1), (311, 1), (601, 1)] ⟨s8, s16, s154, s155, trivial⟩ (by decide +kernel)

theorem s157 : Nat.Prime 15259 := by norm_num

theorem s158 : Nat.Prime 87179 := by norm_num

theorem s159 : Nat.Prime 2089 := by norm_num

set_option maxHeartbeats 0 in
theorem c160 : Nat.Prime 17361415787 :=
  pock_of 17361415787 ((17361415787 - 1) / fprod [(2, 1), (11, 1), (13, 1), (2089, 1)]) 2 35 [(2, 1), (11, 1), (13, 1), (2089, 1)] ⟨s8, s1, s44, s159, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c161 : Nat.Prime 6054203467579493 :=
  pock_of 6054203467579493 ((6054203467579493 - 1) / fprod [(2, 2), (87179, 1), (17361415787, 1)]) 2 53 [(2, 2), (87179, 1), (17361415787, 1)] ⟨s8, s158, c160, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c162 : Nat.Prime 12108406935158987 :=
  pock_of 12108406935158987 ((12108406935158987 - 1) / fprod [(2, 1), (6054203467579493, 1)]) 2 54 [(2, 1), (6054203467579493, 1)] ⟨s8, c161, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c163 : Nat.Prime 2524668047088145094910017861 :=
  pock_of 2524668047088145094910017861 ((2524668047088145094910017861 - 1) / fprod [(2, 2), (5, 1), (7, 1), (11, 1), (19, 1), (467, 1), (15259, 1), (12108406935158987, 1)]) 3 92 [(2, 2), (5, 1), (7, 1), (11, 1), (19, 1), (467, 1), (15259, 1), (12108406935158987, 1)] ⟨s8, s0, s21, s1, s24, s73, s157, c162, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c164 : Nat.Prime 525896479052627740771371797072411912900610967474961 :=
  pock_of 525896479052627740771371797072411912900610967474961 ((525896479052627740771371797072411912900610967474961 - 1) / fprod [(2, 4), (5, 1), (7, 1), (11, 1), (29, 1), (445463, 1), (2617614164423, 1), (2524668047088145094910017861, 1)]) 3 169 [(2, 4), (5, 1), (7, 1), (11, 1), (29, 1), (445463, 1), (2617614164423, 1), (2524668047088145094910017861, 1)] ⟨s8, s0, s21, s1, s22, s153, c156, c163, trivial⟩ (by decide +kernel)

theorem s165 : Nat.Prime 1901 := by norm_num

theorem s166 : Nat.Prime 115123 := by norm_num

theorem s167 : Nat.Prime 509 := by norm_num

set_option maxHeartbeats 0 in
theorem c168 : Nat.Prime 36658673731 :=
  pock_of 36658673731 ((36658673731 - 1) / fprod [(2, 1), (3, 2), (5, 1), (7, 1), (509, 1)]) 3 36 [(2, 1), (3, 2), (5, 1), (7, 1), (509, 1)] ⟨s8, s9, s0, s21, s167, trivial⟩ (by decide +kernel)

theorem s169 : Nat.Prime 2833 := by norm_num

set_option maxHeartbeats 0 in
theorem c170 : Nat.Prime 1813121 :=
  pock_of 1813121 ((1813121 - 1) / fprod [(2, 7), (5, 1), (2833, 1)]) 3 21 [(2, 7), (5, 1), (2833, 1)] ⟨s8, s0, s169, trivial⟩ (by decide +kernel)

theorem s171 : Nat.Prime 151 := by norm_num

theorem s172 : Nat.Prime 57697 := by norm_num

set_option maxHeartbeats 0 in
theorem c173 : Nat.Prime 509599771 :=
  pock_of 509599771 ((509599771 - 1) / fprod [(2, 1), (3, 1), (5, 1), (53, 1), (79, 1)]) 7 29 [(2, 1), (3, 1), (5, 1), (53, 1), (79, 1)] ⟨s8, s9, s0, s83, s3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c174 : Nat.Prime 145745534507 :=
  pock_of 145745534507 ((145745534507 - 1) / fprod [(2, 1), (11, 1), (13, 1), (509599771, 1)]) 2 38 [(2, 1), (11, 1), (13, 1), (509599771, 1)] ⟨s8, s1, s44, c173, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c175 : Nat.Prime 32559958164431867489 :=
  pock_of 32559958164431867489 ((32559958164431867489 - 1) / fprod [(2, 5), (11, 2), (57697, 1), (145745534507, 1)]) 3 65 [(2, 5), (11, 2), (57697, 1), (145745534507, 1)] ⟨s8, s1, s172, c174, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c176 : Nat.Prime 58998644193950543890069 :=
  pock_of 58998644193950543890069 ((58998644193950543890069 - 1) / fprod [(2, 2), (3, 1), (151, 1), (32559958164431867489, 1)]) 6 76 [(2, 2), (3, 1), (151, 1), (32559958164431867489, 1)] ⟨s8, s9, s171, c175, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c177 : Nat.Prime 2567320338229915298124139088377 :=
  pock_of 2567320338229915298124139088377 ((2567320338229915298124139088377 - 1) / fprod [(2, 3), (3, 1), (1813121, 1), (58998644193950543890069, 1)]) 7 102 [(2, 3), (3, 1), (1813121, 1), (58998644193950543890069, 1)] ⟨s8, s9, c170, c176, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c178 : Nat.Prime 72047817630210000485677936198920432067383702541031299 :=
  pock_of 72047817630210000485677936198920432067383702541031299 ((72047817630210000485677936198920432067383702541031299 - 1) / fprod [(2, 1), (3, 1), (11, 1), (53, 1), (1901, 1), (115123, 1), (36658673731, 1), (2567320338229915298124139088377, 1)]) 2 176 [(2, 1), (3, 1), (11, 1), (53, 1), (1901, 1), (115123, 1), (36658673731, 1), (2567320338229915298124139088377, 1)] ⟨s8, s9, s1, s83, s165, s166, c168, c177, trivial⟩ (by decide +kernel)

theorem s179 : Nat.Prime 3307 := by norm_num

theorem s180 : Nat.Prime 1237 := by norm_num

set_option maxHeartbeats 0 in
theorem c181 : Nat.Prime 1081139 :=
  pock_of 1081139 ((1081139 - 1) / fprod [(2, 1), (19, 1), (23, 1), (1237, 1)]) 2 21 [(2, 1), (19, 1), (23, 1), (1237, 1)] ⟨s8, s24, s41, s180, trivial⟩ (by decide +kernel)

theorem s182 : Nat.Prime 89 := by norm_num

set_option maxHeartbeats 0 in
theorem c183 : Nat.Prime 8698861 :=
  pock_of 8698861 ((8698861 - 1) / fprod [(2, 2), (3, 3), (5, 1), (89, 1)]) 6 24 [(2, 2), (3, 3), (5, 1), (89, 1)] ⟨s8, s9, s0, s182, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c184 : Nat.Prime 21590573003 :=
  pock_of 21590573003 ((21590573003 - 1) / fprod [(2, 1), (17, 1), (73, 1), (8698861, 1)]) 2 35 [(2, 1), (17, 1), (73, 1), (8698861, 1)] ⟨s8, s87, s88, c183, trivial⟩ (by decide +kernel)

theorem s185 : Nat.Prime 163 := by norm_num

set_option maxHeartbeats 0 in
theorem c186 : Nat.Prime 21769197029 :=
  pock_of 21769197029 ((21769197029 - 1) / fprod [(2, 2), (19, 1), (43, 1), (163, 1)]) 2 35 [(2, 2), (19, 1), (43, 1), (163, 1)] ⟨s8, s24, s33, s185, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c187 : Nat.Prime 10014646650599190067509233131649940057366334653200455589 :=
  pock_of 10014646650599190067509233131649940057366334653200455589 ((10014646650599190067509233131649940057366334653200455589 - 1) / fprod [(2, 2), (7, 1), (3307, 1), (1081139, 1), (21590573003, 1), (21769197029, 1)]) 2 183 [(2, 2), (7, 1), (3307, 1), (1081139, 1), (21590573003, 1), (21769197029, 1)] ⟨s8, s21, s179, c181, c184, c186, trivial⟩ (by decide +kernel)

theorem s188 : Nat.Prime 367 := by norm_num

theorem s189 : Nat.Prime 97397 := by norm_num

set_option maxHeartbeats 0 in
theorem c190 : Nat.Prime 6862982209 :=
  pock_of 6862982209 ((6862982209 - 1) / fprod [(2, 6), (3, 1), (367, 1), (97397, 1)]) 7 33 [(2, 6), (3, 1), (367, 1), (97397, 1)] ⟨s8, s9, s188, s189, trivial⟩ (by decide +kernel)

theorem s191 : Nat.Prime 859 := by norm_num

set_option maxHeartbeats 0 in
theorem c192 : Nat.Prime 21191531 :=
  pock_of 21191531 ((21191531 - 1) / fprod [(2, 1), (5, 1), (859, 1)]) 2 25 [(2, 1), (5, 1), (859, 1)] ⟨s8, s0, s191, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c193 : Nat.Prime 42128763629 :=
  pock_of 42128763629 ((42128763629 - 1) / fprod [(2, 2), (7, 1), (71, 1), (21191531, 1)]) 2 36 [(2, 2), (7, 1), (71, 1), (21191531, 1)] ⟨s8, s21, s15, c192, trivial⟩ (by decide +kernel)

theorem s194 : Nat.Prime 503 := by norm_num

set_option maxHeartbeats 0 in
theorem c195 : Nat.Prime 109657709960924527 :=
  pock_of 109657709960924527 ((109657709960924527 - 1) / fprod [(2, 1), (3, 1), (37, 1), (53, 1), (211, 1), (503, 1)]) 29 57 [(2, 1), (3, 1), (37, 1), (53, 1), (211, 1), (503, 1)] ⟨s8, s9, s82, s83, s144, s194, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c196 : Nat.Prime 1492182350939279320058875736615841068547583863326864557741 :=
  pock_of 1492182350939279320058875736615841068547583863326864557741 ((1492182350939279320058875736615841068547583863326864557741 - 1) / fprod [(2, 2), (3, 1), (5, 1), (6862982209, 1), (42128763629, 1), (109657709960924527, 1)]) 7 190 [(2, 2), (3, 1), (5, 1), (6862982209, 1), (42128763629, 1), (109657709960924527, 1)] ⟨s8, s9, s0, c190, c193, c195, trivial⟩ (by decide +kernel)

theorem s197 : Nat.Prime 107839 := by norm_num

set_option maxHeartbeats 0 in
theorem c198 : Nat.Prime 60814909 :=
  pock_of 60814909 ((60814909 - 1) / fprod [(2, 2), (3, 3), (7, 1), (11, 1)]) 2 26 [(2, 2), (3, 3), (7, 1), (11, 1)] ⟨s8, s9, s21, s1, trivial⟩ (by decide +kernel)

theorem s199 : Nat.Prime 271 := by norm_num

theorem s200 : Nat.Prime 47917 := by norm_num

set_option maxHeartbeats 0 in
theorem c201 : Nat.Prime 412558231 :=
  pock_of 412558231 ((412558231 - 1) / fprod [(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (127, 1)]) 3 29 [(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (127, 1)] ⟨s8, s9, s0, s21, s2, s72, trivial⟩ (by decide +kernel)

theorem s202 : Nat.Prime 241 := by norm_num

set_option maxHeartbeats 0 in
theorem c203 : Nat.Prime 133853809519 :=
  pock_of 133853809519 ((133853809519 - 1) / fprod [(2, 1), (3, 2), (11, 1), (13, 1), (47, 1), (241, 1)]) 3 37 [(2, 1), (3, 2), (11, 1), (13, 1), (47, 1), (241, 1)] ⟨s8, s9, s1, s44, s79, s202, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c204 : Nat.Prime 22722763164854121819531379504650479678237713 :=
  pock_of 22722763164854121819531379504650479678237713 ((22722763164854121819531379504650479678237713 - 1) / fprod [(2, 4), (3, 1), (13, 1), (271, 1), (47917, 1), (412558231, 1), (133853809519, 1)]) 5 145 [(2, 4), (3, 1), (13, 1), (271, 1), (47917, 1), (412558231, 1), (133853809519, 1)] ⟨s8, s9, s44, s199, s200, c201, c203, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c205 : Nat.Prime 225319534991831177328890236228992001350685163362356544134457 :=
  pock_of 225319534991831177328890236228992001350685163362356544134457 ((225319534991831177328890236228992001350685163362356544134457 - 1) / fprod [(2, 3), (3, 3), (7, 1), (107839, 1), (60814909, 1), (22722763164854121819531379504650479678237713, 1)]) 10 198 [(2, 3), (3, 3), (7, 1), (107839, 1), (60814909, 1), (22722763164854121819531379504650479678237713, 1)] ⟨s8, s9, s21, s197, c198, c204, trivial⟩ (by decide +kernel)

theorem s206 : Nat.Prime 7433 := by norm_num

set_option maxHeartbeats 0 in
theorem c207 : Nat.Prime 1531199 :=
  pock_of 1531199 ((1531199 - 1) / fprod [(2, 1), (103, 1), (7433, 1)]) 13 21 [(2, 1), (103, 1), (7433, 1)] ⟨s8, s18, s206, trivial⟩ (by decide +kernel)

theorem s208 : Nat.Prime 2281 := by norm_num

theorem s209 : Nat.Prime 3571 := by norm_num

set_option maxHeartbeats 0 in
theorem c210 : Nat.Prime 19149058765741 :=
  pock_of 19149058765741 ((19149058765741 - 1) / fprod [(2, 2), (3, 1), (5, 1), (53, 1), (89, 1), (3571, 1)]) 2 45 [(2, 2), (3, 1), (5, 1), (53, 1), (89, 1), (3571, 1)] ⟨s8, s9, s0, s83, s182, s209, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c211 : Nat.Prime 18257823272665882379 :=
  pock_of 18257823272665882379 ((18257823272665882379 - 1) / fprod [(2, 1), (11, 1), (19, 1), (2281, 1), (19149058765741, 1)]) 2 64 [(2, 1), (11, 1), (19, 1), (2281, 1), (19149058765741, 1)] ⟨s8, s1, s24, s208, c210, trivial⟩ (by decide +kernel)

theorem s212 : Nat.Prime 1949 := by norm_num

set_option maxHeartbeats 0 in
theorem c213 : Nat.Prime 7881281 :=
  pock_of 7881281 ((7881281 - 1) / fprod [(2, 6), (5, 1), (11, 1)]) 6 23 [(2, 6), (5, 1), (11, 1)] ⟨s8, s0, s1, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c214 : Nat.Prime 151935335119 :=
  pock_of 151935335119 ((151935335119 - 1) / fprod [(2, 1), (3, 4), (7, 1), (17, 1), (7881281, 1)]) 6 38 [(2, 1), (3, 4), (7, 1), (17, 1), (7881281, 1)] ⟨s8, s9, s21, s87, c213, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c215 : Nat.Prime 649077223736127402011496629 :=
  pock_of 649077223736127402011496629 ((649077223736127402011496629 - 1) / fprod [(2, 2), (1949, 1), (151935335119, 1)]) 2 90 [(2, 2), (1949, 1), (151935335119, 1)] ⟨s8, s212, c214, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c216 : Nat.Prime 1174645075356350267806774347838885740600071318755921 :=
  pock_of 1174645075356350267806774347838885740600071318755921 ((1174645075356350267806774347838885740600071318755921 - 1) / fprod [(2, 4), (3, 1), (5, 1), (7, 1), (59, 1), (18257823272665882379, 1), (649077223736127402011496629, 1)]) 11 170 [(2, 4), (3, 1), (5, 1), (7, 1), (59, 1), (18257823272665882379, 1), (649077223736127402011496629, 1)] ⟨s8, s9, s0, s21, s147, c211, c215, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c217 : Nat.Prime 35375166993717494840635767087951744212057570647889977422459373 :=
  pock_of 35375166993717494840635767087951744212057570647889977422459373 ((35375166993717494840635767087951744212057570647889977422459373 - 1) / fprod [(2, 2), (3, 1), (11, 1), (149, 1), (1531199, 1), (1174645075356350267806774347838885740600071318755921, 1)]) 7 205 [(2, 2), (3, 1), (11, 1), (149, 1), (1531199, 1), (1174645075356350267806774347838885740600071318755921, 1)] ⟨s8, s9, s1, s121, c207, c216, trivial⟩ (by decide +kernel)

theorem s218 : Nat.Prime 55813 := by norm_num

theorem s219 : Nat.Prime 586577 := by norm_num

theorem s220 : Nat.Prime 5113 := by norm_num

set_option maxHeartbeats 0 in
theorem c221 : Nat.Prime 4294921 :=
  pock_of 4294921 ((4294921 - 1) / fprod [(2, 3), (3, 1), (5, 1), (7, 1), (5113, 1)]) 13 23 [(2, 3), (3, 1), (5, 1), (7, 1), (5113, 1)] ⟨s8, s9, s0, s21, s220, trivial⟩ (by decide +kernel)

theorem s222 : Nat.Prime 56101 := by norm_num

set_option maxHeartbeats 0 in
theorem c223 : Nat.Prime 380990423297864161 :=
  pock_of 380990423297864161 ((380990423297864161 - 1) / fprod [(2, 5), (3, 2), (5, 1), (11, 1), (56101, 1)]) 7 59 [(2, 5), (3, 2), (5, 1), (11, 1), (56101, 1)] ⟨s8, s9, s0, s1, s222, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c224 : Nat.Prime 343997863437769200451254123255072277286081730916663 :=
  pock_of 343997863437769200451254123255072277286081730916663 ((343997863437769200451254123255072277286081730916663 - 1) / fprod [(2, 1), (3, 1), (7, 1), (4294921, 1), (380990423297864161, 1)]) 5 168 [(2, 1), (3, 1), (7, 1), (4294921, 1), (380990423297864161, 1)] ⟨s8, s9, s21, c221, c223, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c225 : Nat.Prime 5766152219975951659023630035336134306565384015606066319856109057 :=
  pock_of 5766152219975951659023630035336134306565384015606066319856109057 ((5766152219975951659023630035336134306565384015606066319856109057 - 1) / fprod [(2, 9), (55813, 1), (586577, 1), (343997863437769200451254123255072277286081730916663, 1)]) 3 212 [(2, 9), (55813, 1), (586577, 1), (343997863437769200451254123255072277286081730916663, 1)] ⟨s8, s218, s219, c224, trivial⟩ (by decide +kernel)

theorem s226 : Nat.Prime 3023 := by norm_num

theorem s227 : Nat.Prime 191 := by norm_num

set_option maxHeartbeats 0 in
theorem c228 : Nat.Prime 1330668733 :=
  pock_of 1330668733 ((1330668733 - 1) / fprod [(2, 2), (3, 1), (79, 1), (191, 1)]) 2 31 [(2, 2), (3, 1), (79, 1), (191, 1)] ⟨s8, s9, s3, s227, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c229 : Nat.Prime 5322674933 :=
  pock_of 5322674933 ((5322674933 - 1) / fprod [(2, 2), (1330668733, 1)]) 2 33 [(2, 2), (1330668733, 1)] ⟨s8, c228, trivial⟩ (by decide +kernel)

theorem s230 : Nat.Prime 227 := by norm_num

theorem s231 : Nat.Prime 347 := by norm_num

theorem s232 : Nat.Prime 1439 := by norm_num

theorem s233 : Nat.Prime 2143 := by norm_num

theorem s234 : Nat.Prime 61 := by norm_num

theorem s235 : Nat.Prime 139459 := by norm_num

set_option maxHeartbeats 0 in
theorem c236 : Nat.Prime 85069991 :=
  pock_of 85069991 ((85069991 - 1) / fprod [(2, 1), (5, 1), (61, 1), (139459, 1)]) 23 27 [(2, 1), (5, 1), (61, 1), (139459, 1)] ⟨s8, s0, s234, s235, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c237 : Nat.Prime 27732817067 :=
  pock_of 27732817067 ((27732817067 - 1) / fprod [(2, 1), (163, 1), (85069991, 1)]) 2 35 [(2, 1), (163, 1), (85069991, 1)] ⟨s8, s185, c236, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c238 : Nat.Prime 1151192842976495140733648498967210182809654068983 :=
  pock_of 1151192842976495140733648498967210182809654068983 ((1151192842976495140733648498967210182809654068983 - 1) / fprod [(2, 1), (13, 1), (89, 1), (227, 1), (347, 1), (1439, 1), (2143, 1), (27732817067, 1)]) 5 160 [(2, 1), (13, 1), (89, 1), (227, 1), (347, 1), (1439, 1), (2143, 1), (27732817067, 1)] ⟨s8, s44, s182, s230, s231, s232, s233, c237, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c239 : Nat.Prime 962947420735983927056946215901134429196419130606213075415963595243 :=
  pock_of 962947420735983927056946215901134429196419130606213075415963595243 ((962947420735983927056946215901134429196419130606213075415963595243 - 1) / fprod [(2, 1), (11, 1), (17, 1), (139, 1), (3023, 1), (5322674933, 1), (1151192842976495140733648498967210182809654068983, 1)]) 2 220 [(2, 1), (11, 1), (17, 1), (139, 1), (3023, 1), (5322674933, 1), (1151192842976495140733648498967210182809654068983, 1)] ⟨s8, s1, s87, s54, s226, c229, c238, trivial⟩ (by decide +kernel)

theorem s240 : Nat.Prime 401 := by norm_num

theorem s241 : Nat.Prime 1559 := by norm_num

theorem s242 : Nat.Prime 27211 := by norm_num

theorem s243 : Nat.Prime 79907 := by norm_num

set_option maxHeartbeats 0 in
theorem c244 : Nat.Prime 17975759873567247724774160011 :=
  pock_of 17975759873567247724774160011 ((17975759873567247724774160011 - 1) / fprod [(2, 1), (3, 1), (5, 1), (37, 1), (401, 1), (1559, 1), (27211, 1), (79907, 1)]) 2 94 [(2, 1), (3, 1), (5, 1), (37, 1), (401, 1), (1559, 1), (27211, 1), (79907, 1)] ⟨s8, s9, s0, s82, s240, s241, s242, s243, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c245 : Nat.Prime 287612157977075963596386560177 :=
  pock_of 287612157977075963596386560177 ((287612157977075963596386560177 - 1) / fprod [(2, 4), (17975759873567247724774160011, 1)]) 3 98 [(2, 4), (17975759873567247724774160011, 1)] ⟨s8, c244, trivial⟩ (by decide +kernel)

theorem s246 : Nat.Prime 793981 := by norm_num

theorem s247 : Nat.Prime 177893 := by norm_num

set_option maxHeartbeats 0 in
theorem c248 : Nat.Prime 1067359 :=
  pock_of 1067359 ((1067359 - 1) / fprod [(2, 1), (3, 1), (177893, 1)]) 3 21 [(2, 1), (3, 1), (177893, 1)] ⟨s8, s9, s247, trivial⟩ (by decide +kernel)

theorem s249 : Nat.Prime 26627 := by norm_num

theorem s250 : Nat.Prime 10039 := by norm_num

set_option maxHeartbeats 0 in
theorem c251 : Nat.Prime 23616251 :=
  pock_of 23616251 ((23616251 - 1) / fprod [(2, 1), (5, 4), (7, 1)]) 6 25 [(2, 1), (5, 4), (7, 1)] ⟨s8, s0, s21, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c252 : Nat.Prime 23234187291323 :=
  pock_of 23234187291323 ((23234187291323 - 1) / fprod [(2, 1), (7, 2), (10039, 1), (23616251, 1)]) 5 45 [(2, 1), (7, 2), (10039, 1), (23616251, 1)] ⟨s8, s21, s250, c251, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c253 : Nat.Prime 3711940230036345127 :=
  pock_of 3711940230036345127 ((3711940230036345127 - 1) / fprod [(2, 1), (3, 1), (26627, 1), (23234187291323, 1)]) 3 62 [(2, 1), (3, 1), (26627, 1), (23234187291323, 1)] ⟨s8, s9, s249, c252, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c254 : Nat.Prime 10855805504856335437642284821 :=
  pock_of 10855805504856335437642284821 ((10855805504856335437642284821 - 1) / fprod [(2, 2), (5, 1), (137, 1), (1067359, 1), (3711940230036345127, 1)]) 2 94 [(2, 2), (5, 1), (137, 1), (1067359, 1), (3711940230036345127, 1)] ⟨s8, s0, s122, c248, c253, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c255 : Nat.Prime 21711611009712670875284569643 :=
  pock_of 21711611009712670875284569643 ((21711611009712670875284569643 - 1) / fprod [(2, 1), (10855805504856335437642284821, 1)]) 2 95 [(2, 1), (10855805504856335437642284821, 1)] ⟨s8, c254, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c256 : Nat.Prime 517158198633080284026879536691563491 :=
  pock_of 517158198633080284026879536691563491 ((517158198633080284026879536691563491 - 1) / fprod [(2, 1), (3, 1), (5, 1), (793981, 1), (21711611009712670875284569643, 1)]) 2 119 [(2, 1), (3, 1), (5, 1), (793981, 1), (21711611009712670875284569643, 1)] ⟨s8, s9, s0, s246, c255, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c257 : Nat.Prime 14480429561726247952752627027363777749 :=
  pock_of 14480429561726247952752627027363777749 ((14480429561726247952752627027363777749 - 1) / fprod [(2, 2), (7, 1), (517158198633080284026879536691563491, 1)]) 2 124 [(2, 2), (7, 1), (517158198633080284026879536691563491, 1)] ⟨s8, s21, c256, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c258 : Nat.Prime 166589903787325219380851695350896256250980509594874862046961684062921 :=
  pock_of 166589903787325219380851695350896256250980509594874862046961684062921 ((166589903787325219380851695350896256250980509594874862046961684062921 - 1) / fprod [(2, 3), (5, 1), (287612157977075963596386560177, 1), (14480429561726247952752627027363777749, 1)]) 6 227 [(2, 3), (5, 1), (287612157977075963596386560177, 1), (14480429561726247952752627027363777749, 1)] ⟨s8, s0, c245, c257, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c259 : Nat.Prime 1268681 :=
  pock_of 1268681 ((1268681 - 1) / fprod [(2, 3), (5, 1), (7, 1), (23, 1)]) 6 21 [(2, 3), (5, 1), (7, 1), (23, 1)] ⟨s8, s0, s21, s41, trivial⟩ (by decide +kernel)

theorem s260 : Nat.Prime 222511 := by norm_num

set_option maxHeartbeats 0 in
theorem c261 : Nat.Prime 4895243 :=
  pock_of 4895243 ((4895243 - 1) / fprod [(2, 1), (11, 1), (222511, 1)]) 2 23 [(2, 1), (11, 1), (222511, 1)] ⟨s8, s1, s260, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c262 : Nat.Prime 28564424843813 :=
  pock_of 28564424843813 ((28564424843813 - 1) / fprod [(2, 2), (11, 1), (13, 2), (29, 1), (139, 1)]) 2 45 [(2, 2), (11, 1), (13, 2), (29, 1), (139, 1)] ⟨s8, s1, s44, s22, s54, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c263 : Nat.Prime 1885252039691659 :=
  pock_of 1885252039691659 ((1885252039691659 - 1) / fprod [(2, 1), (3, 1), (11, 1), (28564424843813, 1)]) 2 51 [(2, 1), (3, 1), (11, 1), (28564424843813, 1)] ⟨s8, s9, s1, c262, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c264 : Nat.Prime 64098569349516407 :=
  pock_of 64098569349516407 ((64098569349516407 - 1) / fprod [(2, 1), (17, 1), (1885252039691659, 1)]) 5 56 [(2, 1), (17, 1), (1885252039691659, 1)] ⟨s8, s87, c263, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c265 : Nat.Prime 1666562803087426583 :=
  pock_of 1666562803087426583 ((1666562803087426583 - 1) / fprod [(2, 1), (13, 1), (64098569349516407, 1)]) 5 61 [(2, 1), (13, 1), (64098569349516407, 1)] ⟨s8, s44, c264, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c266 : Nat.Prime 207003825250549066711635022231781 :=
  pock_of 207003825250549066711635022231781 ((207003825250549066711635022231781 - 1) / fprod [(2, 2), (5, 1), (1268681, 1), (4895243, 1), (1666562803087426583, 1)]) 2 108 [(2, 2), (5, 1), (1268681, 1), (4895243, 1), (1666562803087426583, 1)] ⟨s8, s0, c259, c261, c265, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c267 : Nat.Prime 29819592777931214269172453467810429868925511217482600306406141434190851 :=
  pock_of 29819592777931214269172453467810429868925511217482600306406141434190851 ((29819592777931214269172453467810429868925511217482600306406141434190851 - 1) / fprod [(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (207003825250549066711635022231781, 1)]) 2 235 [(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (207003825250549066711635022231781, 1)] ⟨s8, s9, s0, s21, s44, c266, trivial⟩ (by decide +kernel)

theorem s268 : Nat.Prime 98143 := by norm_num

theorem s269 : Nat.Prime 100379 := by norm_num

theorem s270 : Nat.Prime 1783 := by norm_num

theorem s271 : Nat.Prime 373157 := by norm_num

set_option maxHeartbeats 0 in
theorem c272 : Nat.Prime 2322529169 :=
  pock_of 2322529169 ((2322529169 - 1) / fprod [(2, 4), (389, 1), (373157, 1)]) 3 32 [(2, 4), (389, 1), (373157, 1)] ⟨s8, s141, s271, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c273 : Nat.Prime 212436865777175101 :=
  pock_of 212436865777175101 ((212436865777175101 - 1) / fprod [(2, 2), (3, 3), (5, 2), (19, 1), (1783, 1), (2322529169, 1)]) 2 58 [(2, 2), (3, 3), (5, 2), (19, 1), (1783, 1), (2322529169, 1)] ⟨s8, s9, s0, s24, s270, c272, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c274 : Nat.Prime 255890401798164713559349 :=
  pock_of 255890401798164713559349 ((255890401798164713559349 - 1) / fprod [(2, 2), (3, 1), (100379, 1), (212436865777175101, 1)]) 2 78 [(2, 2), (3, 1), (100379, 1), (212436865777175101, 1)] ⟨s8, s9, s269, c273, trivial⟩ (by decide +kernel)

theorem s275 : Nat.Prime 887 := by norm_num

theorem s276 : Nat.Prime 6271 := by norm_num

theorem s277 : Nat.Prime 111623 := by norm_num

set_option maxHeartbeats 0 in
theorem c278 : Nat.Prime 34826377 :=
  pock_of 34826377 ((34826377 - 1) / fprod [(2, 3), (3, 1), (13, 1), (111623, 1)]) 5 26 [(2, 3), (3, 1), (13, 1), (111623, 1)] ⟨s8, s9, s44, s277, trivial⟩ (by decide +kernel)

theorem s279 : Nat.Prime 1193 := by norm_num

theorem s280 : Nat.Prime 40343 := by norm_num

set_option maxHeartbeats 0 in
theorem c281 : Nat.Prime 1283150836119946069 :=
  pock_of 1283150836119946069 ((1283150836119946069 - 1) / fprod [(2, 2), (3, 4), (11, 1), (1193, 1), (40343, 1)]) 2 61 [(2, 2), (3, 4), (11, 1), (1193, 1), (40343, 1)] ⟨s8, s9, s1, s279, s280, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c282 : Nat.Prime 983124884864726098410564287 :=
  pock_of 983124884864726098410564287 ((983124884864726098410564287 - 1) / fprod [(2, 1), (11, 1), (34826377, 1), (1283150836119946069, 1)]) 7 90 [(2, 1), (11, 1), (34826377, 1), (1283150836119946069, 1)] ⟨s8, s1, c278, c281, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c283 : Nat.Prime 253946725320655475656299542757388381163 :=
  pock_of 253946725320655475656299542757388381163 ((253946725320655475656299542757388381163 - 1) / fprod [(2, 1), (7, 1), (31, 1), (107, 1), (887, 1), (6271, 1), (983124884864726098410564287, 1)]) 2 128 [(2, 1), (7, 1), (31, 1), (107, 1), (887, 1), (6271, 1), (983124884864726098410564287, 1)] ⟨s8, s21, s2, s134, s275, s276, c282, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c284 : Nat.Prime 13646331211302446689920696003883146775763692388913616315170006271 :=
  pock_of 13646331211302446689920696003883146775763692388913616315170006271 ((13646331211302446689920696003883146775763692388913616315170006271 - 1) / fprod [(2, 1), (3, 1), (5, 1), (7, 1), (255890401798164713559349, 1), (253946725320655475656299542757388381163, 1)]) 6 214 [(2, 1), (3, 1), (5, 1), (7, 1), (255890401798164713559349, 1), (253946725320655475656299542757388381163, 1)] ⟨s8, s9, s0, s21, c274, c283, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c285 : Nat.Prime 5397346292805549782720214077673687806275517530364350655459511599582654591 :=
  pock_of 5397346292805549782720214077673687806275517530364350655459511599582654591 ((5397346292805549782720214077673687806275517530364350655459511599582654591 - 1) / fprod [(2, 1), (5, 1), (13, 1), (31, 1), (98143, 1), (13646331211302446689920696003883146775763692388913616315170006271, 1)]) 14 242 [(2, 1), (5, 1), (13, 1), (31, 1), (98143, 1), (13646331211302446689920696003883146775763692388913616315170006271, 1)] ⟨s8, s0, s44, s2, s268, c284, trivial⟩ (by decide +kernel)

theorem s286 : Nat.Prime 3313 := by norm_num

theorem s287 : Nat.Prime 21179 := by norm_num

theorem s288 : Nat.Prime 2857 := by norm_num

theorem s289 : Nat.Prime 293 := by norm_num

theorem s290 : Nat.Prime 144539 := by norm_num

set_option maxHeartbeats 0 in
theorem c291 : Nat.Prime 254099563 :=
  pock_of 254099563 ((254099563 - 1) / fprod [(2, 1), (3, 1), (293, 1), (144539, 1)]) 2 28 [(2, 1), (3, 1), (293, 1), (144539, 1)] ⟨s8, s9, s289, s290, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c292 : Nat.Prime 4355774708947 :=
  pock_of 4355774708947 ((4355774708947 - 1) / fprod [(2, 1), (3, 1), (2857, 1), (254099563, 1)]) 2 42 [(2, 1), (3, 1), (2857, 1), (254099563, 1)] ⟨s8, s9, s288, c291, trivial⟩ (by decide +kernel)

theorem s293 : Nat.Prime 569 := by norm_num

theorem s294 : Nat.Prime 283 := by norm_num

theorem s295 : Nat.Prime 443 := by norm_num

theorem s296 : Nat.Prime 1213 := by norm_num

set_option maxHeartbeats 0 in
theorem c297 : Nat.Prime 423853739 :=
  pock_of 423853739 ((423853739 - 1) / fprod [(2, 1), (7, 1), (11, 1), (1213, 1)]) 2 29 [(2, 1), (7, 1), (11, 1), (1213, 1)] ⟨s8, s21, s1, s296, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c298 : Nat.Prime 95385740839517 :=
  pock_of 95385740839517 ((95385740839517 - 1) / fprod [(2, 2), (127, 1), (443, 1), (423853739, 1)]) 2 47 [(2, 2), (127, 1), (443, 1), (423853739, 1)] ⟨s8, s72, s295, c297, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c299 : Nat.Prime 9124027654263159119 :=
  pock_of 9124027654263159119 ((9124027654263159119 - 1) / fprod [(2, 1), (13, 2), (283, 1), (95385740839517, 1)]) 11 63 [(2, 1), (13, 2), (283, 1), (95385740839517, 1)] ⟨s8, s44, s294, c298, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c300 : Nat.Prime 31149430411654425232267 :=
  pock_of 31149430411654425232267 ((31149430411654425232267 - 1) / fprod [(2, 1), (3, 1), (569, 1), (9124027654263159119, 1)]) 2 75 [(2, 1), (3, 1), (569, 1), (9124027654263159119, 1)] ⟨s8, s9, s293, c299, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c301 : Nat.Prime 1030893141925860008499560888835674370998623848299590975192766715520279388641 :=
  pock_of 1030893141925860008499560888835674370998623848299590975192766715520279388641 ((1030893141925860008499560888835674370998623848299590975192766715520279388641 - 1) / fprod [(2, 5), (3, 2), (5, 1), (79, 1), (3313, 1), (21179, 1), (4355774708947, 1), (31149430411654425232267, 1)]) 7 250 [(2, 5), (3, 2), (5, 1), (79, 1), (3313, 1), (21179, 1), (4355774708947, 1), (31149430411654425232267, 1)] ⟨s8, s9, s0, s3, s286, s287, c292, c300, trivial⟩ (by decide +kernel)

theorem s302 : Nat.Prime 67 := by norm_num

theorem s303 : Nat.Prime 1583 := by norm_num

theorem s304 : Nat.Prime 10303 := by norm_num

theorem s305 : Nat.Prime 535861 := by norm_num

theorem s306 : Nat.Prime 7333 := by norm_num

set_option maxHeartbeats 0 in
theorem c307 : Nat.Prime 1583929 :=
  pock_of 1583929 ((1583929 - 1) / fprod [(2, 3), (3, 3), (7333, 1)]) 11 21 [(2, 3), (3, 3), (7333, 1)] ⟨s8, s9, s306, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c308 : Nat.Prime 142553611 :=
  pock_of 142553611 ((142553611 - 1) / fprod [(2, 1), (3, 2), (5, 1), (1583929, 1)]) 2 28 [(2, 1), (3, 2), (5, 1), (1583929, 1)] ⟨s8, s9, s0, c307, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c309 : Nat.Prime 4511057 :=
  pock_of 4511057 ((4511057 - 1) / fprod [(2, 4), (11, 1), (19, 2)]) 3 23 [(2, 4), (11, 1), (19, 2)] ⟨s8, s1, s24, trivial⟩ (by decide +kernel)

theorem s310 : Nat.Prime 577 := by norm_num

set_option maxHeartbeats 0 in
theorem c311 : Nat.Prime 294743407729 :=
  pock_of 294743407729 ((294743407729 - 1) / fprod [(2, 4), (3, 1), (7, 1), (11, 1), (577, 1)]) 23 39 [(2, 4), (3, 1), (7, 1), (11, 1), (577, 1)] ⟨s8, s9, s21, s1, s310, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c312 : Nat.Prime 4978038546523259766433 :=
  pock_of 4978038546523259766433 ((4978038546523259766433 - 1) / fprod [(2, 5), (3, 2), (13, 1), (4511057, 1), (294743407729, 1)]) 19 73 [(2, 5), (3, 2), (13, 1), (4511057, 1), (294743407729, 1)] ⟨s8, s9, s44, c309, c311, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c313 : Nat.Prime 198962376391690981640415251545285153602734402721821058212203976095413910621717 :=
  pock_of 198962376391690981640415251545285153602734402721821058212203976095413910621717 ((198962376391690981640415251545285153602734402721821058212203976095413910621717 - 1) / fprod [(2, 2), (3, 1), (41, 1), (67, 1), (1583, 1), (10303, 1), (535861, 1), (142553611, 1), (4978038546523259766433, 1)]) 2 257 [(2, 2), (3, 1), (41, 1), (67, 1), (1583, 1), (10303, 1), (535861, 1), (142553611, 1), (4978038546523259766433, 1)] ⟨s8, s9, s52, s302, s303, s304, s305, c308, c312, trivial⟩ (by decide +kernel)

theorem s314 : Nat.Prime 143257 := by norm_num

theorem s315 : Nat.Prime 311659 := by norm_num

set_option maxHeartbeats 0 in
theorem c316 : Nat.Prime 3739909 :=
  pock_of 3739909 ((3739909 - 1) / fprod [(2, 2), (3, 1), (311659, 1)]) 2 22 [(2, 2), (3, 1), (311659, 1)] ⟨s8, s9, s315, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c317 : Nat.Prime 1977768596653 :=
  pock_of 1977768596653 ((1977768596653 - 1) / fprod [(2, 2), (3, 1), (127, 1), (347, 1), (3739909, 1)]) 2 41 [(2, 2), (3, 1), (127, 1), (347, 1), (3739909, 1)] ⟨s8, s9, s72, s231, c316, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c318 : Nat.Prime 581463967415983 :=
  pock_of 581463967415983 ((581463967415983 - 1) / fprod [(2, 1), (3, 1), (7, 2), (1977768596653, 1)]) 7 50 [(2, 1), (3, 1), (7, 2), (1977768596653, 1)] ⟨s8, s9, s21, c317, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c319 : Nat.Prime 5086472227 :=
  pock_of 5086472227 ((5086472227 - 1) / fprod [(2, 1), (3, 1), (11, 1), (29, 1), (97, 1)]) 2 33 [(2, 1), (3, 1), (11, 1), (29, 1), (97, 1)] ⟨s8, s9, s1, s22, s140, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c320 : Nat.Prime 20345888909 :=
  pock_of 20345888909 ((20345888909 - 1) / fprod [(2, 2), (5086472227, 1)]) 2 35 [(2, 2), (5086472227, 1)] ⟨s8, c319, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c321 : Nat.Prime 2926145742892381 :=
  pock_of 2926145742892381 ((2926145742892381 - 1) / fprod [(2, 2), (3, 2), (5, 1), (17, 1), (47, 1), (20345888909, 1)]) 6 52 [(2, 2), (3, 2), (5, 1), (17, 1), (47, 1), (20345888909, 1)] ⟨s8, s9, s0, s87, s79, c320, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c322 : Nat.Prime 491592484805920009 :=
  pock_of 491592484805920009 ((491592484805920009 - 1) / fprod [(2, 3), (3, 1), (7, 1), (2926145742892381, 1)]) 11 59 [(2, 3), (3, 1), (7, 1), (2926145742892381, 1)] ⟨s8, s9, s21, c321, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c323 : Nat.Prime 24010838591639053570486284992723149 :=
  pock_of 24010838591639053570486284992723149 ((24010838591639053570486284992723149 - 1) / fprod [(2, 2), (3, 1), (7, 1), (581463967415983, 1), (491592484805920009, 1)]) 6 115 [(2, 2), (3, 1), (7, 1), (581463967415983, 1), (491592484805920009, 1)] ⟨s8, s9, s21, c318, c322, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c324 : Nat.Prime 39195588149163123383161804554421175259738677336198748467804183290796540382837287 :=
  pock_of 39195588149163123383161804554421175259738677336198748467804183290796540382837287 ((39195588149163123383161804554421175259738677336198748467804183290796540382837287 - 1) / fprod [(2, 1), (17, 1), (23, 1), (601, 1), (143257, 1), (24010838591639053570486284992723149, 1)]) 5 265 [(2, 1), (17, 1), (23, 1), (601, 1), (143257, 1), (24010838591639053570486284992723149, 1)] ⟨s8, s87, s41, s155, s314, c323, trivial⟩ (by decide +kernel)

theorem s325 : Nat.Prime 1103 := by norm_num

theorem s326 : Nat.Prime 1801 := by norm_num

theorem s327 : Nat.Prime 16903 := by norm_num

set_option maxHeartbeats 0 in
theorem c328 : Nat.Prime 1198751 :=
  pock_of 1198751 ((1198751 - 1) / fprod [(2, 1), (5, 4)]) 7 21 [(2, 1), (5, 4)] ⟨s8, s0, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c329 : Nat.Prime 1013124407651 :=
  pock_of 1013124407651 ((1013124407651 - 1) / fprod [(2, 1), (5, 2), (16903, 1), (1198751, 1)]) 2 40 [(2, 1), (5, 2), (16903, 1), (1198751, 1)] ⟨s8, s0, s327, c328, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c330 : Nat.Prime 2157954988296631 :=
  pock_of 2157954988296631 ((2157954988296631 - 1) / fprod [(2, 1), (3, 1), (5, 1), (71, 1), (1013124407651, 1)]) 15 51 [(2, 1), (3, 1), (5, 1), (71, 1), (1013124407651, 1)] ⟨s8, s9, s0, s15, c329, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c331 : Nat.Prime 2767171576952629490873 :=
  pock_of 2767171576952629490873 ((2767171576952629490873 - 1) / fprod [(2, 3), (89, 1), (1801, 1), (2157954988296631, 1)]) 3 72 [(2, 3), (89, 1), (1801, 1), (2157954988296631, 1)] ⟨s8, s182, s326, c330, trivial⟩ (by decide +kernel)

theorem s332 : Nat.Prime 6389 := by norm_num

theorem s333 : Nat.Prime 111637 := by norm_num

theorem s334 : Nat.Prime 752819 := by norm_num

set_option maxHeartbeats 0 in
theorem c335 : Nat.Prime 85821367 :=
  pock_of 85821367 ((85821367 - 1) / fprod [(2, 1), (3, 1), (19, 1), (752819, 1)]) 3 27 [(2, 1), (3, 1), (19, 1), (752819, 1)] ⟨s8, s9, s24, s334, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c336 : Nat.Prime 248023750631 :=
  pock_of 248023750631 ((248023750631 - 1) / fprod [(2, 1), (5, 1), (17, 2), (85821367, 1)]) 26 38 [(2, 1), (5, 1), (17, 2), (85821367, 1)] ⟨s8, s0, s87, c335, trivial⟩ (by decide +kernel)

theorem s337 : Nat.Prime 607 := by norm_num

theorem s338 : Nat.Prime 2579 := by norm_num

theorem s339 : Nat.Prime 82633 := by norm_num

theorem s340 : Nat.Prime 131771 := by norm_num

set_option maxHeartbeats 0 in
theorem c341 : Nat.Prime 1054169 :=
  pock_of 1054169 ((1054169 - 1) / fprod [(2, 3), (131771, 1)]) 3 21 [(2, 3), (131771, 1)] ⟨s8, s340, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c342 : Nat.Prime 3009560706724275469223358066042703 :=
  pock_of 3009560706724275469223358066042703 ((3009560706724275469223358066042703 - 1) / fprod [(2, 1), (3, 1), (7, 1), (607, 1), (2579, 1), (82633, 1), (1054169, 1)]) 3 112 [(2, 1), (3, 1), (7, 1), (607, 1), (2579, 1), (82633, 1), (1054169, 1)] ⟨s8, s9, s21, s337, s338, s339, c341, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c343 : Nat.Prime 53239923658586070810355954497339119072466172858816924901 :=
  pock_of 53239923658586070810355954497339119072466172858816924901 ((53239923658586070810355954497339119072466172858816924901 - 1) / fprod [(2, 2), (5, 2), (6389, 1), (111637, 1), (248023750631, 1), (3009560706724275469223358066042703, 1)]) 2 186 [(2, 2), (5, 2), (6389, 1), (111637, 1), (248023750631, 1), (3009560706724275469223358066042703, 1)] ⟨s8, s0, s332, s333, c336, c342, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c344 : Nat.Prime 106479847317172141620711908994678238144932345717633849803 :=
  pock_of 106479847317172141620711908994678238144932345717633849803 ((106479847317172141620711908994678238144932345717633849803 - 1) / fprod [(2, 1), (53239923658586070810355954497339119072466172858816924901, 1)]) 2 187 [(2, 1), (53239923658586070810355954497339119072466172858816924901, 1)] ⟨s8, c343, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c345 : Nat.Prime 1178592028057337798919492158708040779191295979133205038545335822736251365392077 :=
  pock_of 1178592028057337798919492158708040779191295979133205038545335822736251365392077 ((1178592028057337798919492158708040779191295979133205038545335822736251365392077 - 1) / fprod [(2, 2), (2767171576952629490873, 1), (106479847317172141620711908994678238144932345717633849803, 1)]) 2 260 [(2, 2), (2767171576952629490873, 1), (106479847317172141620711908994678238144932345717633849803, 1)] ⟨s8, c331, c344, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c346 : Nat.Prime 7799922041683461553249199106329813876687996789903550945093032474868511536164765587 :=
  pock_of 7799922041683461553249199106329813876687996789903550945093032474868511536164765587 ((7799922041683461553249199106329813876687996789903550945093032474868511536164765587 - 1) / fprod [(2, 1), (3, 1), (1103, 1), (1178592028057337798919492158708040779191295979133205038545335822736251365392077, 1)]) 2 273 [(2, 1), (3, 1), (1103, 1), (1178592028057337798919492158708040779191295979133205038545335822736251365392077, 1)] ⟨s8, s9, s325, c345, trivial⟩ (by decide +kernel)

theorem s347 : Nat.Prime 1117 := by norm_num

theorem s348 : Nat.Prime 199109 := by norm_num

theorem s349 : Nat.Prime 1399 := by norm_num

set_option maxHeartbeats 0 in
theorem c350 : Nat.Prime 1124797 :=
  pock_of 1124797 ((1124797 - 1) / fprod [(2, 2), (3, 1), (67, 1), (1399, 1)]) 2 21 [(2, 2), (3, 1), (67, 1), (1399, 1)] ⟨s8, s9, s302, s349, trivial⟩ (by decide +kernel)

theorem s351 : Nat.Prime 2647 := by norm_num

theorem s352 : Nat.Prime 188719 := by norm_num

set_option maxHeartbeats 0 in
theorem c353 : Nat.Prime 18734135131 :=
  pock_of 18734135131 ((18734135131 - 1) / fprod [(2, 1), (3, 2), (5, 1), (1103, 1), (188719, 1)]) 2 35 [(2, 1), (3, 2), (5, 1), (1103, 1), (188719, 1)] ⟨s8, s9, s0, s325, s352, trivial⟩ (by decide +kernel)

theorem s354 : Nat.Prime 317 := by norm_num

theorem s355 : Nat.Prime 9973 := by norm_num

theorem s356 : Nat.Prime 484607 := by norm_num

theorem s357 : Nat.Prime 524521 := by norm_num

set_option maxHeartbeats 0 in
theorem c358 : Nat.Prime 58746353 :=
  pock_of 58746353 ((58746353 - 1) / fprod [(2, 4), (7, 1), (524521, 1)]) 3 26 [(2, 4), (7, 1), (524521, 1)] ⟨s8, s21, s357, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c359 : Nat.Prime 37205257057 :=
  pock_of 37205257057 ((37205257057 - 1) / fprod [(2, 5), (3, 1), (11, 1), (19, 1), (23, 1)]) 5 36 [(2, 5), (3, 1), (11, 1), (19, 1), (23, 1)] ⟨s8, s9, s1, s24, s41, trivial⟩ (by decide +kernel)

theorem s360 : Nat.Prime 6473 := by norm_num

theorem s361 : Nat.Prime 67493 := by norm_num

set_option maxHeartbeats 0 in
theorem c362 : Nat.Prime 127561771 :=
  pock_of 127561771 ((127561771 - 1) / fprod [(2, 1), (3, 3), (5, 1), (7, 1), (67493, 1)]) 2 27 [(2, 1), (3, 3), (5, 1), (7, 1), (67493, 1)] ⟨s8, s9, s0, s21, s361, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c363 : Nat.Prime 94130637179863 :=
  pock_of 94130637179863 ((94130637179863 - 1) / fprod [(2, 1), (3, 1), (19, 1), (6473, 1), (127561771, 1)]) 5 47 [(2, 1), (3, 1), (19, 1), (6473, 1), (127561771, 1)] ⟨s8, s9, s24, s360, c362, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c364 : Nat.Prime 35021545532160044590431911 :=
  pock_of 35021545532160044590431911 ((35021545532160044590431911 - 1) / fprod [(2, 1), (5, 1), (37205257057, 1), (94130637179863, 1)]) 11 85 [(2, 1), (5, 1), (37205257057, 1), (94130637179863, 1)] ⟨s8, s0, c359, c363, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c365 : Nat.Prime 1994049327116631279435139732864134031763 :=
  pock_of 1994049327116631279435139732864134031763 ((1994049327116631279435139732864134031763 - 1) / fprod [(2, 1), (484607, 1), (58746353, 1), (35021545532160044590431911, 1)]) 2 131 [(2, 1), (484607, 1), (58746353, 1), (35021545532160044590431911, 1)] ⟨s8, s356, c358, c364, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c366 : Nat.Prime 25216277195075719634754830368822883030043401933 :=
  pock_of 25216277195075719634754830368822883030043401933 ((25216277195075719634754830368822883030043401933 - 1) / fprod [(2, 2), (317, 1), (9973, 1), (1994049327116631279435139732864134031763, 1)]) 2 155 [(2, 2), (317, 1), (9973, 1), (1994049327116631279435139732864134031763, 1)] ⟨s8, s354, s355, c365, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c367 : Nat.Prime 657891845959652238131070081628874124703434641909279606598509945457533 :=
  pock_of 657891845959652238131070081628874124703434641909279606598509945457533 ((657891845959652238131070081628874124703434641909279606598509945457533 - 1) / fprod [(2, 2), (7, 1), (17, 1), (173, 1), (2647, 1), (6389, 1), (18734135131, 1), (25216277195075719634754830368822883030043401933, 1)]) 2 229 [(2, 2), (7, 1), (17, 1), (173, 1), (2647, 1), (6389, 1), (18734135131, 1), (25216277195075719634754830368822883030043401933, 1)] ⟨s8, s21, s87, s90, s351, s332, c353, c366, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c368 : Nat.Prime 1645783550795210387735581011435590727981167322669649249414629852197255934130751921531 :=
  pock_of 1645783550795210387735581011435590727981167322669649249414629852197255934130751921531 ((1645783550795210387735581011435590727981167322669649249414629852197255934130751921531 - 1) / fprod [(2, 1), (5, 1), (1117, 1), (199109, 1), (1124797, 1), (657891845959652238131070081628874124703434641909279606598509945457533, 1)]) 2 280 [(2, 1), (5, 1), (1117, 1), (199109, 1), (1124797, 1), (657891845959652238131070081628874124703434641909279606598509945457533, 1)] ⟨s8, s0, s347, s348, c350, c367, trivial⟩ (by decide +kernel)

theorem s369 : Nat.Prime 12569 := by norm_num

theorem s370 : Nat.Prime 1907 := by norm_num

set_option maxHeartbeats 0 in
theorem c371 : Nat.Prime 7061720575913 :=
  pock_of 7061720575913 ((7061720575913 - 1) / fprod [(2, 3), (467, 1), (1907, 1)]) 3 43 [(2, 3), (467, 1), (1907, 1)] ⟨s8, s73, s370, trivial⟩ (by decide +kernel)

theorem s372 : Nat.Prime 18919 := by norm_num

theorem s373 : Nat.Prime 346397 := by norm_num

set_option maxHeartbeats 0 in
theorem c374 : Nat.Prime 2771177 :=
  pock_of 2771177 ((2771177 - 1) / fprod [(2, 3), (346397, 1)]) 3 22 [(2, 3), (346397, 1)] ⟨s8, s373, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c375 : Nat.Prime 123046849695153078815093989 :=
  pock_of 123046849695153078815093989 ((123046849695153078815093989 - 1) / fprod [(2, 2), (3, 1), (7, 1), (17, 1), (18919, 1), (2771177, 1)]) 6 87 [(2, 2), (3, 1), (7, 1), (17, 1), (18919, 1), (2771177, 1)] ⟨s8, s9, s21, s87, s372, c374, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c376 : Nat.Prime 298019469961660756890157641359 :=
  pock_of 298019469961660756890157641359 ((298019469961660756890157641359 - 1) / fprod [(2, 1), (7, 1), (173, 1), (123046849695153078815093989, 1)]) 7 98 [(2, 1), (7, 1), (173, 1), (123046849695153078815093989, 1)] ⟨s8, s21, s90, c375, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c377 : Nat.Prime 367009731827331916465034565550136732339800312955331782619462457039988073311157667274447 :=
  pock_of 367009731827331916465034565550136732339800312955331782619462457039988073311157667274447 ((367009731827331916465034565550136732339800312955331782619462457039988073311157667274447 - 1) / fprod [(2, 1), (7, 1), (13, 1), (12569, 1), (7061720575913, 1), (298019469961660756890157641359, 1)]) 5 288 [(2, 1), (7, 1), (13, 1), (12569, 1), (7061720575913, 1), (298019469961660756890157641359, 1)] ⟨s8, s21, s44, s369, c371, c376, trivial⟩ (by decide +kernel)

theorem s378 : Nat.Prime 57329 := by norm_num

theorem s379 : Nat.Prime 144479 := by norm_num

theorem s380 : Nat.Prime 23431 := by norm_num

set_option maxHeartbeats 0 in
theorem c381 : Nat.Prime 15413143 :=
  pock_of 15413143 ((15413143 - 1) / fprod [(2, 1), (3, 1), (19, 1), (53, 1)]) 6 24 [(2, 1), (3, 1), (19, 1), (53, 1)] ⟨s8, s9, s24, s83, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c382 : Nat.Prime 5610384053 :=
  pock_of 5610384053 ((5610384053 - 1) / fprod [(2, 2), (7, 1), (13, 1), (15413143, 1)]) 3 33 [(2, 2), (7, 1), (13, 1), (15413143, 1)] ⟨s8, s21, s44, c381, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c383 : Nat.Prime 788741452475059 :=
  pock_of 788741452475059 ((788741452475059 - 1) / fprod [(2, 1), (3, 1), (23431, 1), (5610384053, 1)]) 10 50 [(2, 1), (3, 1), (23431, 1), (5610384053, 1)] ⟨s8, s9, s380, c382, trivial⟩ (by decide +kernel)

theorem s384 : Nat.Prime 751 := by norm_num

theorem s385 : Nat.Prime 16843 := by norm_num

theorem s386 : Nat.Prime 417491 := by norm_num

theorem s387 : Nat.Prime 478801 := by norm_num

theorem s388 : Nat.Prime 14107 := by norm_num

theorem s389 : Nat.Prime 47717 := by norm_num

theorem s390 : Nat.Prime 80953 := by norm_num

theorem s391 : Nat.Prime 199 := by norm_num

set_option maxHeartbeats 0 in
theorem c392 : Nat.Prime 1510013 :=
  pock_of 1510013 ((1510013 - 1) / fprod [(2, 2), (7, 1), (199, 1)]) 2 21 [(2, 2), (7, 1), (199, 1)] ⟨s8, s21, s391, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c393 : Nat.Prime 3020027 :=
  pock_of 3020027 ((3020027 - 1) / fprod [(2, 1), (1510013, 1)]) 2 22 [(2, 1), (1510013, 1)] ⟨s8, c392, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c394 : Nat.Prime 108720973 :=
  pock_of 108720973 ((108720973 - 1) / fprod [(2, 2), (3, 2), (3020027, 1)]) 2 27 [(2, 2), (3, 2), (3020027, 1)] ⟨s8, s9, c393, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c395 : Nat.Prime 1456617267730852483 :=
  pock_of 1456617267730852483 ((1456617267730852483 - 1) / fprod [(2, 1), (3, 1), (17, 1), (108720973, 1)]) 2 61 [(2, 1), (3, 1), (17, 1), (108720973, 1)] ⟨s8, s9, s87, c394, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c396 : Nat.Prime 7143790486105208241434640351238291 :=
  pock_of 7143790486105208241434640351238291 ((7143790486105208241434640351238291 - 1) / fprod [(2, 1), (3, 2), (5, 1), (14107, 1), (47717, 1), (80953, 1), (1456617267730852483, 1)]) 7 113 [(2, 1), (3, 2), (5, 1), (14107, 1), (47717, 1), (80953, 1), (1456617267730852483, 1)] ⟨s8, s9, s0, s388, s389, s390, c395, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c397 : Nat.Prime 451499931766971095079343434995348335920013 :=
  pock_of 451499931766971095079343434995348335920013 ((451499931766971095079343434995348335920013 - 1) / fprod [(2, 2), (3, 1), (11, 1), (478801, 1), (7143790486105208241434640351238291, 1)]) 2 139 [(2, 2), (3, 1), (11, 1), (478801, 1), (7143790486105208241434640351238291, 1)] ⟨s8, s9, s1, s387, c396, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c398 : Nat.Prime 33380453147247320971741867740859860934501325431421830667 :=
  pock_of 33380453147247320971741867740859860934501325431421830667 ((33380453147247320971741867740859860934501325431421830667 - 1) / fprod [(2, 1), (7, 1), (751, 1), (16843, 1), (417491, 1), (451499931766971095079343434995348335920013, 1)]) 5 185 [(2, 1), (7, 1), (751, 1), (16843, 1), (417491, 1), (451499931766971095079343434995348335920013, 1)] ⟨s8, s21, s384, s385, s386, c397, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c399 : Nat.Prime 88557874873303081075537570730352839021178933351006076853921663 :=
  pock_of 88557874873303081075537570730352839021178933351006076853921663 ((88557874873303081075537570730352839021178933351006076853921663 - 1) / fprod [(2, 1), (7, 1), (17, 1), (71, 1), (157, 1), (33380453147247320971741867740859860934501325431421830667, 1)]) 5 206 [(2, 1), (7, 1), (17, 1), (71, 1), (157, 1), (33380453147247320971741867740859860934501325431421830667, 1)] ⟨s8, s21, s87, s15, s53, c398, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c400 : Nat.Prime 83311209124804345037562846379881038241134671040860314654617977748077292641632790457397169 :=
  pock_of 83311209124804345037562846379881038241134671040860314654617977748077292641632790457397169 ((83311209124804345037562846379881038241134671040860314654617977748077292641632790457397169 - 1) / fprod [(2, 4), (3, 2), (57329, 1), (144479, 1), (788741452475059, 1), (88557874873303081075537570730352839021178933351006076853921663, 1)]) 11 296 [(2, 4), (3, 2), (57329, 1), (144479, 1), (788741452475059, 1), (88557874873303081075537570730352839021178933351006076853921663, 1)] ⟨s8, s9, s378, s379, c383, c399, trivial⟩ (by decide +kernel)

theorem s401 : Nat.Prime 213799 := by norm_num

set_option maxHeartbeats 0 in
theorem c402 : Nat.Prime 79533229 :=
  pock_of 79533229 ((79533229 - 1) / fprod [(2, 2), (3, 1), (31, 1), (213799, 1)]) 2 27 [(2, 2), (3, 1), (31, 1), (213799, 1)] ⟨s8, s9, s2, s401, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c403 : Nat.Prime 3004681 :=
  pock_of 3004681 ((3004681 - 1) / fprod [(2, 3), (3, 1), (5, 1), (7, 3)]) 23 22 [(2, 3), (3, 1), (5, 1), (7, 3)] ⟨s8, s9, s0, s21, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c404 : Nat.Prime 9855353681 :=
  pock_of 9855353681 ((9855353681 - 1) / fprod [(2, 4), (5, 1), (41, 1), (3004681, 1)]) 3 34 [(2, 4), (5, 1), (41, 1), (3004681, 1)] ⟨s8, s0, s52, c403, trivial⟩ (by decide +kernel)

theorem s405 : Nat.Prime 109 := by norm_num

set_option maxHeartbeats 0 in
theorem c406 : Nat.Prime 5695253 :=
  pock_of 5695253 ((5695253 - 1) / fprod [(2, 2), (29, 2)]) 2 23 [(2, 2), (29, 2)] ⟨s8, s22, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c407 : Nat.Prime 605872404647 :=
  pock_of 605872404647 ((605872404647 - 1) / fprod [(2, 1), (43, 1), (1237, 1), (5695253, 1)]) 5 40 [(2, 1), (43, 1), (1237, 1), (5695253, 1)] ⟨s8, s33, s180, c406, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c408 : Nat.Prime 12364686445104301291 :=
  pock_of 12364686445104301291 ((12364686445104301291 - 1) / fprod [(2, 1), (3, 1), (5, 1), (79, 2), (109, 1), (605872404647, 1)]) 3 64 [(2, 1), (3, 1), (5, 1), (79, 2), (109, 1), (605872404647, 1)] ⟨s8, s9, s0, s3, s405, c407, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c409 : Nat.Prime 2299831678789400040127 :=
  pock_of 2299831678789400040127 ((2299831678789400040127 - 1) / fprod [(2, 1), (3, 1), (31, 1), (12364686445104301291, 1)]) 3 71 [(2, 1), (3, 1), (31, 1), (12364686445104301291, 1)] ⟨s8, s9, s2, c408, trivial⟩ (by decide +kernel)

theorem s410 : Nat.Prime 2221 := by norm_num

set_option maxHeartbeats 0 in
theorem c411 : Nat.Prime 1021661 :=
  pock_of 1021661 ((1021661 - 1) / fprod [(2, 2), (5, 1), (23, 1), (2221, 1)]) 2 20 [(2, 2), (5, 1), (23, 1), (2221, 1)] ⟨s8, s0, s41, s410, trivial⟩ (by decide +kernel)

theorem s412 : Nat.Prime 14051 := by norm_num

set_option maxHeartbeats 0 in
theorem c413 : Nat.Prime 4721137 :=
  pock_of 4721137 ((4721137 - 1) / fprod [(2, 4), (3, 1), (7, 1), (14051, 1)]) 5 23 [(2, 4), (3, 1), (7, 1), (14051, 1)] ⟨s8, s9, s21, s412, trivial⟩ (by decide +kernel)

theorem s414 : Nat.Prime 72431 := by norm_num

set_option maxHeartbeats 0 in
theorem c415 : Nat.Prime 1305141287239 :=
  pock_of 1305141287239 ((1305141287239 - 1) / fprod [(2, 1), (3, 4), (72431, 1)]) 3 41 [(2, 1), (3, 4), (72431, 1)] ⟨s8, s9, s414, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c416 : Nat.Prime 36970504928470024459 :=
  pock_of 36970504928470024459 ((36970504928470024459 - 1) / fprod [(2, 1), (3, 1), (4721137, 1), (1305141287239, 1)]) 2 66 [(2, 1), (3, 1), (4721137, 1), (1305141287239, 1)] ⟨s8, s9, c413, c415, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c417 : Nat.Prime 20197180731448985868472185840384912768145964573641 :=
  pock_of 20197180731448985868472185840384912768145964573641 ((20197180731448985868472185840384912768145964573641 - 1) / fprod [(2, 3), (3, 1), (5, 1), (19, 1), (1021661, 1), (36970504928470024459, 1)]) 11 164 [(2, 3), (3, 1), (5, 1), (19, 1), (1021661, 1), (36970504928470024459, 1)] ⟨s8, s9, s0, s24, c411, c416, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c418 : Nat.Prime 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729803333 :=
  pock_of 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729803333 ((19078266889580195013601891820992757757219839668357012055907516904309700014933909014729803333 - 1) / fprod [(2, 2), (131, 1), (79533229, 1), (9855353681, 1), (2299831678789400040127, 1), (20197180731448985868472185840384912768145964573641, 1)]) 2 304 [(2, 2), (131, 1), (79533229, 1), (9855353681, 1), (2299831678789400040127, 1), (20197180731448985868472185840384912768145964573641, 1)] ⟨s8, s19, c402, c404, c409, c417, trivial⟩ (by decide +kernel)

theorem s419 : Nat.Prime 113 := by norm_num

theorem s420 : Nat.Prime 359 := by norm_num

set_option maxHeartbeats 0 in
theorem c421 : Nat.Prime 30052261 :=
  pock_of 30052261 ((30052261 - 1) / fprod [(2, 2), (3, 2), (5, 1), (7, 1), (17, 1)]) 2 25 [(2, 2), (3, 2), (5, 1), (7, 1), (17, 1)] ⟨s8, s9, s0, s21, s87, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c422 : Nat.Prime 3365853233 :=
  pock_of 3365853233 ((3365853233 - 1) / fprod [(2, 4), (7, 1), (30052261, 1)]) 3 32 [(2, 4), (7, 1), (30052261, 1)] ⟨s8, s21, c421, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c423 : Nat.Prime 4994987668363613533586506788007 :=
  pock_of 4994987668363613533586506788007 ((4994987668363613533586506788007 - 1) / fprod [(2, 1), (3, 6), (113, 1), (359, 1), (3365853233, 1)]) 3 102 [(2, 1), (3, 6), (113, 1), (359, 1), (3365853233, 1)] ⟨s8, s9, s419, s420, c422, trivial⟩ (by decide +kernel)

theorem s424 : Nat.Prime 181 := by norm_num

theorem s425 : Nat.Prime 3323 := by norm_num

set_option maxHeartbeats 0 in
theorem c426 : Nat.Prime 1182989 :=
  pock_of 1182989 ((1182989 - 1) / fprod [(2, 2), (89, 1), (3323, 1)]) 2 21 [(2, 2), (89, 1), (3323, 1)] ⟨s8, s182, s425, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c427 : Nat.Prime 23659781 :=
  pock_of 23659781 ((23659781 - 1) / fprod [(2, 2), (5, 1), (1182989, 1)]) 3 25 [(2, 2), (5, 1), (1182989, 1)] ⟨s8, s0, c426, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c428 : Nat.Prime 47319563 :=
  pock_of 47319563 ((47319563 - 1) / fprod [(2, 1), (23659781, 1)]) 2 26 [(2, 1), (23659781, 1)] ⟨s8, c427, trivial⟩ (by decide +kernel)

theorem s429 : Nat.Prime 739 := by norm_num

set_option maxHeartbeats 0 in
theorem c430 : Nat.Prime 235995217 :=
  pock_of 235995217 ((235995217 - 1) / fprod [(2, 4), (3, 1), (739, 1)]) 5 28 [(2, 4), (3, 1), (739, 1)] ⟨s8, s9, s429, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c431 : Nat.Prime 12603088568669 :=
  pock_of 12603088568669 ((12603088568669 - 1) / fprod [(2, 2), (13, 2), (79, 1), (235995217, 1)]) 2 44 [(2, 2), (13, 2), (79, 1), (235995217, 1)] ⟨s8, s44, s3, c430, trivial⟩ (by decide +kernel)

theorem s432 : Nat.Prime 66377 := by norm_num

set_option maxHeartbeats 0 in
theorem c433 : Nat.Prime 3626967577182713 :=
  pock_of 3626967577182713 ((3626967577182713 - 1) / fprod [(2, 3), (7, 1), (383, 1), (66377, 1)]) 3 52 [(2, 3), (7, 1), (383, 1), (66377, 1)] ⟨s8, s21, s145, s432, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c434 : Nat.Prime 7176930413770090094403272782876895290934338984034545937594251 :=
  pock_of 7176930413770090094403272782876895290934338984034545937594251 ((7176930413770090094403272782876895290934338984034545937594251 - 1) / fprod [(2, 1), (3, 1), (5, 3), (181, 1), (47319563, 1), (12603088568669, 1), (3626967577182713, 1)]) 2 203 [(2, 1), (3, 1), (5, 3), (181, 1), (47319563, 1), (12603088568669, 1), (3626967577182713, 1)] ⟨s8, s9, s0, s424, c428, c431, c433, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c435 : Nat.Prime 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029521869 :=
  pock_of 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029521869 ((4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029521869 - 1) / fprod [(2, 2), (31, 1), (4994987668363613533586506788007, 1), (7176930413770090094403272782876895290934338984034545937594251, 1)]) 2 312 [(2, 2), (31, 1), (4994987668363613533586506788007, 1), (7176930413770090094403272782876895290934338984034545937594251, 1)] ⟨s8, s2, c423, c434, trivial⟩ (by decide +kernel)

theorem s436 : Nat.Prime 6337 := by norm_num

theorem s437 : Nat.Prime 1091 := by norm_num

set_option maxHeartbeats 0 in
theorem c438 : Nat.Prime 2232461863 :=
  pock_of 2232461863 ((2232461863 - 1) / fprod [(2, 1), (3, 2), (17, 1), (191, 1)]) 5 32 [(2, 1), (3, 2), (17, 1), (191, 1)] ⟨s8, s9, s87, s227, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c439 : Nat.Prime 58454781420793 :=
  pock_of 58454781420793 ((58454781420793 - 1) / fprod [(2, 3), (3, 1), (1091, 1), (2232461863, 1)]) 5 46 [(2, 3), (3, 1), (1091, 1), (2232461863, 1)] ⟨s8, s9, s437, c438, trivial⟩ (by decide +kernel)

theorem s440 : Nat.Prime 186299 := by norm_num

theorem s441 : Nat.Prime 21767 := by norm_num

set_option maxHeartbeats 0 in
theorem c442 : Nat.Prime 246620111 :=
  pock_of 246620111 ((246620111 - 1) / fprod [(2, 1), (5, 1), (11, 1), (103, 1), (21767, 1)]) 11 28 [(2, 1), (5, 1), (11, 1), (103, 1), (21767, 1)] ⟨s8, s0, s1, s18, s441, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c443 : Nat.Prime 19236368659 :=
  pock_of 19236368659 ((19236368659 - 1) / fprod [(2, 1), (3, 1), (13, 1), (246620111, 1)]) 3 35 [(2, 1), (3, 1), (13, 1), (246620111, 1)] ⟨s8, s9, s44, c442, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c444 : Nat.Prime 34102643785545738157 :=
  pock_of 34102643785545738157 ((34102643785545738157 - 1) / fprod [(2, 2), (3, 1), (13, 1), (61, 1), (186299, 1), (19236368659, 1)]) 2 65 [(2, 2), (3, 1), (13, 1), (61, 1), (186299, 1), (19236368659, 1)] ⟨s8, s9, s44, s234, s440, c443, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c445 : Nat.Prime 7024131188813 :=
  pock_of 7024131188813 ((7024131188813 - 1) / fprod [(2, 2), (97, 1), (131, 1), (3571, 1)]) 2 43 [(2, 2), (97, 1), (131, 1), (3571, 1)] ⟨s8, s140, s19, s209, trivial⟩ (by decide +kernel)

theorem s446 : Nat.Prime 31567 := by norm_num

set_option maxHeartbeats 0 in
theorem c447 : Nat.Prime 39774421 :=
  pock_of 39774421 ((39774421 - 1) / fprod [(2, 2), (3, 2), (5, 1), (7, 1), (31567, 1)]) 6 26 [(2, 2), (3, 2), (5, 1), (7, 1), (31567, 1)] ⟨s8, s9, s0, s21, s446, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c448 : Nat.Prime 133767676182114193 :=
  pock_of 133767676182114193 ((133767676182114193 - 1) / fprod [(2, 4), (3, 1), (39774421, 1)]) 5 57 [(2, 4), (3, 1), (39774421, 1)] ⟨s8, s9, c447, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c449 : Nat.Prime 5618242399648796107 :=
  pock_of 5618242399648796107 ((5618242399648796107 - 1) / fprod [(2, 1), (3, 1), (7, 1), (133767676182114193, 1)]) 13 63 [(2, 1), (3, 1), (7, 1), (133767676182114193, 1)] ⟨s8, s9, s21, c448, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c450 : Nat.Prime 22472969598595184429 :=
  pock_of 22472969598595184429 ((22472969598595184429 - 1) / fprod [(2, 2), (5618242399648796107, 1)]) 2 65 [(2, 2), (5618242399648796107, 1)] ⟨s8, c449, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c451 : Nat.Prime 720350821751072924021884379782144236234186947534899247 :=
  pock_of 720350821751072924021884379782144236234186947534899247 ((720350821751072924021884379782144236234186947534899247 - 1) / fprod [(2, 1), (7024131188813, 1), (22472969598595184429, 1)]) 5 179 [(2, 1), (7024131188813, 1), (22472969598595184429, 1)] ⟨s8, c445, c450, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c452 : Nat.Prime 1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255042028251 :=
  pock_of 1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255042028251 ((1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255042028251 - 1) / fprod [(2, 1), (5, 3), (467, 1), (6337, 1), (58454781420793, 1), (34102643785545738157, 1), (720350821751072924021884379782144236234186947534899247, 1)]) 2 319 [(2, 1), (5, 3), (467, 1), (6337, 1), (58454781420793, 1), (34102643785545738157, 1), (720350821751072924021884379782144236234186947534899247, 1)] ⟨s8, s0, s73, s436, c439, c444, c451, trivial⟩ (by decide +kernel)

theorem s453 : Nat.Prime 683 := by norm_num

theorem s454 : Nat.Prime 12919 := by norm_num

set_option maxHeartbeats 0 in
theorem c455 : Nat.Prime 2170393 :=
  pock_of 2170393 ((2170393 - 1) / fprod [(2, 3), (3, 1), (7, 1), (12919, 1)]) 5 22 [(2, 3), (3, 1), (7, 1), (12919, 1)] ⟨s8, s9, s21, s454, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c456 : Nat.Prime 21356667121 :=
  pock_of 21356667121 ((21356667121 - 1) / fprod [(2, 4), (3, 1), (5, 1), (41, 1), (2170393, 1)]) 7 35 [(2, 4), (3, 1), (5, 1), (41, 1), (2170393, 1)] ⟨s8, s9, s0, s52, c455, trivial⟩ (by decide +kernel)

theorem s457 : Nat.Prime 409 := by norm_num

set_option maxHeartbeats 0 in
theorem c458 : Nat.Prime 30650461 :=
  pock_of 30650461 ((30650461 - 1) / fprod [(2, 2), (3, 1), (5, 1), (409, 1)]) 6 25 [(2, 2), (3, 1), (5, 1), (409, 1)] ⟨s8, s9, s0, s457, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c459 : Nat.Prime 102249937897 :=
  pock_of 102249937897 ((102249937897 - 1) / fprod [(2, 3), (3, 1), (139, 1), (30650461, 1)]) 5 37 [(2, 3), (3, 1), (139, 1), (30650461, 1)] ⟨s8, s9, s54, c458, trivial⟩ (by decide +kernel)

theorem s460 : Nat.Prime 1427 := by norm_num

theorem s461 : Nat.Prime 11317 := by norm_num

set_option maxHeartbeats 0 in
theorem c462 : Nat.Prime 1674917 :=
  pock_of 1674917 ((1674917 - 1) / fprod [(2, 2), (37, 1), (11317, 1)]) 2 21 [(2, 2), (37, 1), (11317, 1)] ⟨s8, s82, s461, trivial⟩ (by decide +kernel)

theorem s463 : Nat.Prime 409099 := by norm_num

set_option maxHeartbeats 0 in
theorem c464 : Nat.Prime 3293246951 :=
  pock_of 3293246951 ((3293246951 - 1) / fprod [(2, 1), (5, 2), (7, 1), (23, 1), (409099, 1)]) 7 32 [(2, 1), (5, 2), (7, 1), (23, 1), (409099, 1)] ⟨s8, s0, s21, s41, s463, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c465 : Nat.Prime 3128584603451 :=
  pock_of 3128584603451 ((3128584603451 - 1) / fprod [(2, 1), (5, 2), (19, 1), (3293246951, 1)]) 2 42 [(2, 1), (5, 2), (19, 1), (3293246951, 1)] ⟨s8, s0, s24, c464, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c466 : Nat.Prime 28307433492024649 :=
  pock_of 28307433492024649 ((28307433492024649 - 1) / fprod [(2, 3), (3, 1), (13, 1), (29, 1), (3128584603451, 1)]) 11 55 [(2, 3), (3, 1), (13, 1), (29, 1), (3128584603451, 1)] ⟨s8, s9, s44, s22, c465, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c467 : Nat.Prime 1217840084239398979762310239 :=
  pock_of 1217840084239398979762310239 ((1217840084239398979762310239 - 1) / fprod [(2, 1), (3, 2), (1427, 1), (1674917, 1), (28307433492024649, 1)]) 12 90 [(2, 1), (3, 2), (1427, 1), (1674917, 1), (28307433492024649, 1)] ⟨s8, s9, s460, c462, c466, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c468 : Nat.Prime 861763531613056517142399289674948954467755731186548960345846504646571888944307 :=
  pock_of 861763531613056517142399289674948954467755731186548960345846504646571888944307 ((861763531613056517142399289674948954467755731186548960345846504646571888944307 - 1) / fprod [(2, 1), (3, 3), (102249937897, 1), (1217840084239398979762310239, 1)]) 2 259 [(2, 1), (3, 3), (102249937897, 1), (1217840084239398979762310239, 1)] ⟨s8, s9, c459, c467, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c469 : Nat.Prime 256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112567297 :=
  pock_of 256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112567297 ((256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112567297 - 1) / fprod [(2, 9), (3, 1), (89, 1), (149, 1), (683, 1), (21356667121, 1), (861763531613056517142399289674948954467755731186548960345846504646571888944307, 1)]) 5 327 [(2, 9), (3, 1), (89, 1), (149, 1), (683, 1), (21356667121, 1), (861763531613056517142399289674948954467755731186548960345846504646571888944307, 1)] ⟨s8, s9, s182, s121, s453, c456, c468, trivial⟩ (by decide +kernel)

theorem s470 : Nat.Prime 1249 := by norm_num

theorem s471 : Nat.Prime 134263 := by norm_num

set_option maxHeartbeats 0 in
theorem c472 : Nat.Prime 55889075903588281223 :=
  pock_of 55889075903588281223 ((55889075903588281223 - 1) / fprod [(2, 1), (11, 1), (17, 1), (59, 1), (1249, 1), (134263, 1)]) 10 66 [(2, 1), (11, 1), (17, 1), (59, 1), (1249, 1), (134263, 1)] ⟨s8, s1, s87, s147, s470, s471, trivial⟩ (by decide +kernel)

theorem s473 : Nat.Prime 126227 := by norm_num

theorem s474 : Nat.Prime 678077 := by norm_num

set_option maxHeartbeats 0 in
theorem c475 : Nat.Prime 9493079 :=
  pock_of 9493079 ((9493079 - 1) / fprod [(2, 1), (7, 1), (678077, 1)]) 7 24 [(2, 1), (7, 1), (678077, 1)] ⟨s8, s21, s474, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c476 : Nat.Prime 1237470427674003654517889 :=
  pock_of 1237470427674003654517889 ((1237470427674003654517889 - 1) / fprod [(2, 7), (126227, 1), (9493079, 1)]) 3 81 [(2, 7), (126227, 1), (9493079, 1)] ⟨s8, s473, c475, trivial⟩ (by decide +kernel)

theorem s477 : Nat.Prime 397 := by norm_num

theorem s478 : Nat.Prime 54371 := by norm_num

set_option maxHeartbeats 0 in
theorem c479 : Nat.Prime 3044777 :=
  pock_of 3044777 ((3044777 - 1) / fprod [(2, 3), (7, 1), (54371, 1)]) 3 22 [(2, 3), (7, 1), (54371, 1)] ⟨s8, s21, s478, trivial⟩ (by decide +kernel)

theorem s480 : Nat.Prime 3463 := by norm_num

theorem s481 : Nat.Prime 38959 := by norm_num

set_option maxHeartbeats 0 in
theorem c482 : Nat.Prime 1349150171 :=
  pock_of 1349150171 ((1349150171 - 1) / fprod [(2, 1), (5, 1), (3463, 1), (38959, 1)]) 2 31 [(2, 1), (5, 1), (3463, 1), (38959, 1)] ⟨s8, s0, s480, s481, trivial⟩ (by decide +kernel)

theorem s483 : Nat.Prime 4211 := by norm_num

set_option maxHeartbeats 0 in
theorem c484 : Nat.Prime 196468163341 :=
  pock_of 196468163341 ((196468163341 - 1) / fprod [(2, 2), (3, 1), (5, 1), (101, 1), (4211, 1)]) 2 38 [(2, 2), (3, 1), (5, 1), (101, 1), (4211, 1)] ⟨s8, s9, s0, s32, s483, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c485 : Nat.Prime 3139279881620598257114618527438304627290394495148625781 :=
  pock_of 3139279881620598257114618527438304627290394495148625781 ((3139279881620598257114618527438304627290394495148625781 - 1) / fprod [(2, 2), (5, 1), (23, 2), (397, 1), (3044777, 1), (1349150171, 1), (196468163341, 1)]) 7 182 [(2, 2), (5, 1), (23, 2), (397, 1), (3044777, 1), (1349150171, 1), (196468163341, 1)] ⟨s8, s0, s41, s477, c479, c482, c484, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c486 : Nat.Prime 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234548473 :=
  pock_of 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234548473 ((64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234548473 - 1) / fprod [(2, 3), (37, 1), (55889075903588281223, 1), (1237470427674003654517889, 1), (3139279881620598257114618527438304627290394495148625781, 1)]) 3 335 [(2, 3), (37, 1), (55889075903588281223, 1), (1237470427674003654517889, 1), (3139279881620598257114618527438304627290394495148625781, 1)] ⟨s8, s82, c472, c476, c485, trivial⟩ (by decide +kernel)

theorem s487 : Nat.Prime 239 := by norm_num

theorem s488 : Nat.Prime 337901 := by norm_num

theorem s489 : Nat.Prime 83 := by norm_num

set_option maxHeartbeats 0 in
theorem c490 : Nat.Prime 48379207 :=
  pock_of 48379207 ((48379207 - 1) / fprod [(2, 1), (3, 1), (19, 1), (83, 1)]) 5 26 [(2, 1), (3, 1), (19, 1), (83, 1)] ⟨s8, s9, s24, s489, trivial⟩ (by decide +kernel)

theorem s491 : Nat.Prime 461 := by norm_num

set_option maxHeartbeats 0 in
theorem c492 : Nat.Prime 8884148786543 :=
  pock_of 8884148786543 ((8884148786543 - 1) / fprod [(2, 1), (37, 1), (89, 1), (103, 1), (461, 1)]) 5 44 [(2, 1), (37, 1), (89, 1), (103, 1), (461, 1)] ⟨s8, s82, s182, s18, s491, trivial⟩ (by decide +kernel)

theorem s493 : Nat.Prime 216919 := by norm_num

set_option maxHeartbeats 0 in
theorem c494 : Nat.Prime 1623809617 :=
  pock_of 1623809617 ((1623809617 - 1) / fprod [(2, 4), (3, 1), (11, 1), (13, 1), (19, 1)]) 5 31 [(2, 4), (3, 1), (11, 1), (13, 1), (19, 1)] ⟨s8, s9, s1, s44, s24, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c495 : Nat.Prime 58457146213 :=
  pock_of 58457146213 ((58457146213 - 1) / fprod [(2, 2), (3, 2), (1623809617, 1)]) 5 36 [(2, 2), (3, 2), (1623809617, 1)] ⟨s8, s9, c494, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c496 : Nat.Prime 584571462131 :=
  pock_of 584571462131 ((584571462131 - 1) / fprod [(2, 1), (5, 1), (58457146213, 1)]) 10 40 [(2, 1), (5, 1), (58457146213, 1)] ⟨s8, s0, c495, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c497 : Nat.Prime 771479533151461862677 :=
  pock_of 771479533151461862677 ((771479533151461862677 - 1) / fprod [(2, 2), (3, 2), (13, 2), (216919, 1), (584571462131, 1)]) 2 70 [(2, 2), (3, 2), (13, 2), (216919, 1), (584571462131, 1)] ⟨s8, s9, s44, s493, c496, trivial⟩ (by decide +kernel)

theorem s498 : Nat.Prime 304259 := by norm_num

set_option maxHeartbeats 0 in
theorem c499 : Nat.Prime 5476663 :=
  pock_of 5476663 ((5476663 - 1) / fprod [(2, 1), (3, 2), (304259, 1)]) 11 23 [(2, 1), (3, 2), (304259, 1)] ⟨s8, s9, s498, trivial⟩ (by decide +kernel)

theorem s500 : Nat.Prime 1069 := by norm_num

theorem s501 : Nat.Prime 3881 := by norm_num

set_option maxHeartbeats 0 in
theorem c502 : Nat.Prime 1056302197 :=
  pock_of 1056302197 ((1056302197 - 1) / fprod [(2, 2), (3, 1), (37, 1), (89, 1)]) 6 30 [(2, 2), (3, 1), (37, 1), (89, 1)] ⟨s8, s9, s82, s182, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c503 : Nat.Prime 4225208789 :=
  pock_of 4225208789 ((4225208789 - 1) / fprod [(2, 2), (1056302197, 1)]) 2 32 [(2, 2), (1056302197, 1)] ⟨s8, c502, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c504 : Nat.Prime 736238989353273883 :=
  pock_of 736238989353273883 ((736238989353273883 - 1) / fprod [(2, 1), (3, 1), (7, 1), (1069, 1), (3881, 1), (4225208789, 1)]) 7 60 [(2, 1), (3, 1), (7, 1), (1069, 1), (3881, 1), (4225208789, 1)] ⟨s8, s9, s21, s500, s501, c503, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c505 : Nat.Prime 61677998720265925390094122549284329750986570914345377 :=
  pock_of 61677998720265925390094122549284329750986570914345377 ((61677998720265925390094122549284329750986570914345377 - 1) / fprod [(2, 5), (7, 1), (5476663, 1), (736238989353273883, 1)]) 3 176 [(2, 5), (7, 1), (5476663, 1), (736238989353273883, 1)] ⟨s8, s21, c499, c504, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c506 : Nat.Prime 16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011246190311 :=
  pock_of 16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011246190311 ((16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011246190311 - 1) / fprod [(2, 1), (5, 1), (239, 1), (337901, 1), (48379207, 1), (8884148786543, 1), (771479533151461862677, 1), (61677998720265925390094122549284329750986570914345377, 1)]) 19 343 [(2, 1), (5, 1), (239, 1), (337901, 1), (48379207, 1), (8884148786543, 1), (771479533151461862677, 1), (61677998720265925390094122549284329750986570914345377, 1)] ⟨s8, s0, s487, s488, c490, c492, c497, c505, trivial⟩ (by decide +kernel)

theorem s507 : Nat.Prime 3919 := by norm_num

theorem s508 : Nat.Prime 641 := by norm_num

theorem s509 : Nat.Prime 2503 := by norm_num

set_option maxHeartbeats 0 in
theorem c510 : Nat.Prime 3208847 :=
  pock_of 3208847 ((3208847 - 1) / fprod [(2, 1), (641, 1), (2503, 1)]) 5 22 [(2, 1), (641, 1), (2503, 1)] ⟨s8, s508, s509, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c511 : Nat.Prime 6334263979 :=
  pock_of 6334263979 ((6334263979 - 1) / fprod [(2, 1), (3, 1), (7, 1), (47, 1), (3208847, 1)]) 3 33 [(2, 1), (3, 1), (7, 1), (47, 1), (3208847, 1)] ⟨s8, s9, s21, s79, c510, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c512 : Nat.Prime 3546911 :=
  pock_of 3546911 ((3546911 - 1) / fprod [(2, 1), (5, 1), (41, 2)]) 7 22 [(2, 1), (5, 1), (41, 2)] ⟨s8, s0, s52, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c513 : Nat.Prime 234096127 :=
  pock_of 234096127 ((234096127 - 1) / fprod [(2, 1), (3, 1), (11, 1), (3546911, 1)]) 5 28 [(2, 1), (3, 1), (11, 1), (3546911, 1)] ⟨s8, s9, s1, c512, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c514 : Nat.Prime 9363845081 :=
  pock_of 9363845081 ((9363845081 - 1) / fprod [(2, 3), (5, 1), (234096127, 1)]) 6 34 [(2, 3), (5, 1), (234096127, 1)] ⟨s8, s0, c513, trivial⟩ (by decide +kernel)

theorem s515 : Nat.Prime 2311 := by norm_num

set_option maxHeartbeats 0 in
theorem c516 : Nat.Prime 1271051 :=
  pock_of 1271051 ((1271051 - 1) / fprod [(2, 1), (5, 2), (11, 1), (2311, 1)]) 2 21 [(2, 1), (5, 2), (11, 1), (2311, 1)] ⟨s8, s0, s1, s515, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c517 : Nat.Prime 2542103 :=
  pock_of 2542103 ((2542103 - 1) / fprod [(2, 1), (1271051, 1)]) 5 22 [(2, 1), (1271051, 1)] ⟨s8, c516, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c518 : Nat.Prime 166074802590436951 :=
  pock_of 166074802590436951 ((166074802590436951 - 1) / fprod [(2, 1), (3, 1), (5, 2), (7, 1), (2542103, 1)]) 3 58 [(2, 1), (3, 1), (5, 2), (7, 1), (2542103, 1)] ⟨s8, s9, s0, s21, c517, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c519 : Nat.Prime 40854401437247489947 :=
  pock_of 40854401437247489947 ((40854401437247489947 - 1) / fprod [(2, 1), (3, 1), (41, 1), (166074802590436951, 1)]) 2 66 [(2, 1), (3, 1), (41, 1), (166074802590436951, 1)] ⟨s8, s9, s52, c518, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c520 : Nat.Prime 46304299 :=
  pock_of 46304299 ((46304299 - 1) / fprod [(2, 1), (3, 4), (53, 1)]) 13 26 [(2, 1), (3, 4), (53, 1)] ⟨s8, s9, s83, trivial⟩ (by decide +kernel)

theorem s521 : Nat.Prime 84389 := by norm_num

set_option maxHeartbeats 0 in
theorem c522 : Nat.Prime 1096381889 :=
  pock_of 1096381889 ((1096381889 - 1) / fprod [(2, 6), (7, 1), (29, 1), (84389, 1)]) 3 31 [(2, 6), (7, 1), (29, 1), (84389, 1)] ⟨s8, s21, s22, s521, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c523 : Nat.Prime 46048039339 :=
  pock_of 46048039339 ((46048039339 - 1) / fprod [(2, 1), (3, 1), (7, 1), (1096381889, 1)]) 2 36 [(2, 1), (3, 1), (7, 1), (1096381889, 1)] ⟨s8, s9, s21, c522, trivial⟩ (by decide +kernel)

theorem s524 : Nat.Prime 673 := by norm_num

set_option maxHeartbeats 0 in
theorem c525 : Nat.Prime 18787469 :=
  pock_of 18787469 ((18787469 - 1) / fprod [(2, 2), (7, 1), (673, 1)]) 2 25 [(2, 2), (7, 1), (673, 1)] ⟨s8, s21, s524, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c526 : Nat.Prime 150299753 :=
  pock_of 150299753 ((150299753 - 1) / fprod [(2, 3), (18787469, 1)]) 3 28 [(2, 3), (18787469, 1)] ⟨s8, c525, trivial⟩ (by decide +kernel)

theorem s527 : Nat.Prime 3637 := by norm_num

set_option maxHeartbeats 0 in
theorem c528 : Nat.Prime 4029797 :=
  pock_of 4029797 ((4029797 - 1) / fprod [(2, 2), (277, 1), (3637, 1)]) 2 22 [(2, 2), (277, 1), (3637, 1)] ⟨s8, s106, s527, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c529 : Nat.Prime 797899807 :=
  pock_of 797899807 ((797899807 - 1) / fprod [(2, 1), (3, 2), (11, 1), (4029797, 1)]) 10 30 [(2, 1), (3, 2), (11, 1), (4029797, 1)] ⟨s8, s9, s1, c528, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c530 : Nat.Prime 56125174057545108457 :=
  pock_of 56125174057545108457 ((56125174057545108457 - 1) / fprod [(2, 3), (3, 2), (797899807, 1)]) 5 66 [(2, 3), (3, 2), (797899807, 1)] ⟨s8, s9, c529, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c531 : Nat.Prime 58053797809361400676798631134723 :=
  pock_of 58053797809361400676798631134723 ((58053797809361400676798631134723 - 1) / fprod [(2, 1), (3, 1), (31, 1), (37, 1), (150299753, 1), (56125174057545108457, 1)]) 2 106 [(2, 1), (3, 1), (31, 1), (37, 1), (150299753, 1), (56125174057545108457, 1)] ⟨s8, s9, s2, s82, c526, c530, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c532 : Nat.Prime 489440336344590321619427934896992788445090451887757863 :=
  pock_of 489440336344590321619427934896992788445090451887757863 ((489440336344590321619427934896992788445090451887757863 - 1) / fprod [(2, 1), (3, 1), (659, 1), (46304299, 1), (46048039339, 1), (58053797809361400676798631134723, 1)]) 3 179 [(2, 1), (3, 1), (659, 1), (46304299, 1), (46048039339, 1), (58053797809361400676798631134723, 1)] ⟨s8, s9, s132, c520, c523, c531, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c533 : Nat.Prime 170785690775360256859724014533328384917874154550687414269710723902162443780499024582261052613617 :=
  pock_of 170785690775360256859724014533328384917874154550687414269710723902162443780499024582261052613617 ((170785690775360256859724014533328384917874154550687414269710723902162443780499024582261052613617 - 1) / fprod [(2, 4), (3, 2), (6334263979, 1), (9363845081, 1), (40854401437247489947, 1), (489440336344590321619427934896992788445090451887757863, 1)]) 5 317 [(2, 4), (3, 2), (6334263979, 1), (9363845081, 1), (40854401437247489947, 1), (489440336344590321619427934896992788445090451887757863, 1)] ⟨s8, s9, c511, c514, c519, c532, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c534 : Nat.Prime 4343825573072363215565699965702960859395702691913457985649917484000586881515424606782330843435957697980323 :=
  pock_of 4343825573072363215565699965702960859395702691913457985649917484000586881515424606782330843435957697980323 ((4343825573072363215565699965702960859395702691913457985649917484000586881515424606782330843435957697980323 - 1) / fprod [(2, 1), (3, 1), (569, 1), (1901, 1), (3919, 1), (170785690775360256859724014533328384917874154550687414269710723902162443780499024582261052613617, 1)]) 3 351 [(2, 1), (3, 1), (569, 1), (1901, 1), (3919, 1), (170785690775360256859724014533328384917874154550687414269710723902162443780499024582261052613617, 1)] ⟨s8, s9, s293, s165, s507, c533, trivial⟩ (by decide +kernel)

theorem s535 : Nat.Prime 200087 := by norm_num

set_option maxHeartbeats 0 in
theorem c536 : Nat.Prime 4001741 :=
  pock_of 4001741 ((4001741 - 1) / fprod [(2, 2), (5, 1), (200087, 1)]) 2 22 [(2, 2), (5, 1), (200087, 1)] ⟨s8, s0, s535, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c537 : Nat.Prime 344149727 :=
  pock_of 344149727 ((344149727 - 1) / fprod [(2, 1), (43, 1), (4001741, 1)]) 5 29 [(2, 1), (43, 1), (4001741, 1)] ⟨s8, s33, c536, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c538 : Nat.Prime 481809617801 :=
  pock_of 481809617801 ((481809617801 - 1) / fprod [(2, 3), (5, 2), (7, 1), (344149727, 1)]) 6 39 [(2, 3), (5, 2), (7, 1), (344149727, 1)] ⟨s8, s0, s21, c537, trivial⟩ (by decide +kernel)

theorem s539 : Nat.Prime 881 := by norm_num

set_option maxHeartbeats 0 in
theorem c540 : Nat.Prime 7715621798239 :=
  pock_of 7715621798239 ((7715621798239 - 1) / fprod [(2, 1), (3, 1), (19, 1), (41, 1), (881, 1)]) 6 43 [(2, 1), (3, 1), (19, 1), (41, 1), (881, 1)] ⟨s8, s9, s24, s52, s539, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c541 : Nat.Prime 169743679561259 :=
  pock_of 169743679561259 ((169743679561259 - 1) / fprod [(2, 1), (11, 1), (7715621798239, 1)]) 2 48 [(2, 1), (11, 1), (7715621798239, 1)] ⟨s8, s1, c540, trivial⟩ (by decide +kernel)

theorem s542 : Nat.Prime 433 := by norm_num

theorem s543 : Nat.Prime 769 := by norm_num

theorem s544 : Nat.Prime 2161 := by norm_num

set_option maxHeartbeats 0 in
theorem c545 : Nat.Prime 4193349645003384886721 :=
  pock_of 4193349645003384886721 ((4193349645003384886721 - 1) / fprod [(2, 6), (5, 1), (7, 1), (23, 1), (433, 1), (769, 1), (2161, 1)]) 3 72 [(2, 6), (5, 1), (7, 1), (23, 1), (433, 1), (769, 1), (2161, 1)] ⟨s8, s0, s21, s41, s542, s543, s544, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c546 : Nat.Prime 75480293610060927960979 :=
  pock_of 75480293610060927960979 ((75480293610060927960979 - 1) / fprod [(2, 1), (3, 2), (4193349645003384886721, 1)]) 3 76 [(2, 1), (3, 2), (4193349645003384886721, 1)] ⟨s8, s9, c545, trivial⟩ (by decide +kernel)

theorem s547 : Nat.Prime 117727 := by norm_num

theorem s548 : Nat.Prime 7753 := by norm_num

set_option maxHeartbeats 0 in
theorem c549 : Nat.Prime 2682539 :=
  pock_of 2682539 ((2682539 - 1) / fprod [(2, 1), (173, 1), (7753, 1)]) 2 22 [(2, 1), (173, 1), (7753, 1)] ⟨s8, s90, s548, trivial⟩ (by decide +kernel)

theorem s550 : Nat.Prime 66499 := by norm_num

theorem s551 : Nat.Prime 499 := by norm_num

theorem s552 : Nat.Prime 27031 := by norm_num

set_option maxHeartbeats 0 in
theorem c553 : Nat.Prime 10812401 :=
  pock_of 10812401 ((10812401 - 1) / fprod [(2, 4), (5, 2), (27031, 1)]) 3 24 [(2, 4), (5, 2), (27031, 1)] ⟨s8, s0, s552, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c554 : Nat.Prime 776935886257 :=
  pock_of 776935886257 ((776935886257 - 1) / fprod [(2, 4), (3, 2), (499, 1), (10812401, 1)]) 5 40 [(2, 4), (3, 2), (499, 1), (10812401, 1)] ⟨s8, s9, s551, c553, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c555 : Nat.Prime 8899023641187679 :=
  pock_of 8899023641187679 ((8899023641187679 - 1) / fprod [(2, 1), (3, 1), (23, 1), (83, 1), (776935886257, 1)]) 6 53 [(2, 1), (3, 1), (23, 1), (83, 1), (776935886257, 1)] ⟨s8, s9, s41, s489, c554, trivial⟩ (by decide +kernel)

theorem s556 : Nat.Prime 811 := by norm_num

theorem s557 : Nat.Prime 8543 := by norm_num

theorem s558 : Nat.Prime 487 := by norm_num

set_option maxHeartbeats 0 in
theorem c559 : Nat.Prime 20753831291 :=
  pock_of 20753831291 ((20753831291 - 1) / fprod [(2, 1), (5, 1), (19, 1), (211, 1), (487, 1)]) 2 35 [(2, 1), (5, 1), (19, 1), (211, 1), (487, 1)] ⟨s8, s0, s24, s144, s558, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c560 : Nat.Prime 36236189434087 :=
  pock_of 36236189434087 ((36236189434087 - 1) / fprod [(2, 1), (3, 2), (97, 1), (20753831291, 1)]) 3 46 [(2, 1), (3, 2), (97, 1), (20753831291, 1)] ⟨s8, s9, s140, c559, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c561 : Nat.Prime 620614971823089743914873 :=
  pock_of 620614971823089743914873 ((620614971823089743914873 - 1) / fprod [(2, 3), (3, 1), (103, 1), (811, 1), (8543, 1), (36236189434087, 1)]) 5 80 [(2, 3), (3, 1), (103, 1), (811, 1), (8543, 1), (36236189434087, 1)] ⟨s8, s9, s18, s556, s557, c560, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c562 : Nat.Prime 12487015202120777554682846456129080661979894923 :=
  pock_of 12487015202120777554682846456129080661979894923 ((12487015202120777554682846456129080661979894923 - 1) / fprod [(2, 1), (17, 1), (66499, 1), (8899023641187679, 1), (620614971823089743914873, 1)]) 5 154 [(2, 1), (17, 1), (66499, 1), (8899023641187679, 1), (620614971823089743914873, 1)] ⟨s8, s87, s550, c555, c561, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c563 : Nat.Prime 47321882005291854395869603199016898155475294694742608799829 :=
  pock_of 47321882005291854395869603199016898155475294694742608799829 ((47321882005291854395869603199016898155475294694742608799829 - 1) / fprod [(2, 2), (3, 1), (117727, 1), (2682539, 1), (12487015202120777554682846456129080661979894923, 1)]) 6 195 [(2, 2), (3, 1), (117727, 1), (2682539, 1), (12487015202120777554682846456129080661979894923, 1)] ⟨s8, s9, s547, c549, c562, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c564 : Nat.Prime 1168489079156465704987173290774096471177444024124720198139827803196157871127649219224446996884272620699121077 :=
  pock_of 1168489079156465704987173290774096471177444024124720198139827803196157871127649219224446996884272620699121077 ((1168489079156465704987173290774096471177444024124720198139827803196157871127649219224446996884272620699121077 - 1) / fprod [(2, 2), (481809617801, 1), (169743679561259, 1), (75480293610060927960979, 1), (47321882005291854395869603199016898155475294694742608799829, 1)]) 2 359 [(2, 2), (481809617801, 1), (169743679561259, 1), (75480293610060927960979, 1), (47321882005291854395869603199016898155475294694742608799829, 1)] ⟨s8, c538, c541, c546, c563, trivial⟩ (by decide +kernel)

theorem s565 : Nat.Prime 3583 := by norm_num

theorem s566 : Nat.Prime 29207 := by norm_num

theorem s567 : Nat.Prime 15493 := by norm_num

set_option maxHeartbeats 0 in
theorem c568 : Nat.Prime 975294668339 :=
  pock_of 975294668339 ((975294668339 - 1) / fprod [(2, 1), (467, 1), (15493, 1)]) 2 40 [(2, 1), (467, 1), (15493, 1)] ⟨s8, s73, s567, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c569 : Nat.Prime 284854313781771731 :=
  pock_of 284854313781771731 ((284854313781771731 - 1) / fprod [(2, 1), (5, 1), (29207, 1), (975294668339, 1)]) 2 58 [(2, 1), (5, 1), (29207, 1), (975294668339, 1)] ⟨s8, s0, s566, c568, trivial⟩ (by decide +kernel)

theorem s570 : Nat.Prime 8693 := by norm_num

theorem s571 : Nat.Prime 9803 := by norm_num

set_option maxHeartbeats 0 in
theorem c572 : Nat.Prime 9096625758757707899 :=
  pock_of 9096625758757707899 ((9096625758757707899 - 1) / fprod [(2, 1), (7, 1), (13, 2), (401, 1), (9803, 1)]) 2 63 [(2, 1), (7, 1), (13, 2), (401, 1), (9803, 1)] ⟨s8, s21, s44, s240, s571, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c573 : Nat.Prime 316307870883523019064029 :=
  pock_of 316307870883523019064029 ((316307870883523019064029 - 1) / fprod [(2, 2), (8693, 1), (9096625758757707899, 1)]) 2 79 [(2, 2), (8693, 1), (9096625758757707899, 1)] ⟨s8, s570, c572, trivial⟩ (by decide +kernel)

theorem s574 : Nat.Prime 1511 := by norm_num

theorem s575 : Nat.Prime 14419 := by norm_num

theorem s576 : Nat.Prime 41387 := by norm_num

set_option maxHeartbeats 0 in
theorem c577 : Nat.Prime 4127273 :=
  pock_of 4127273 ((4127273 - 1) / fprod [(2, 3), (283, 1)]) 3 22 [(2, 3), (283, 1)] ⟨s8, s294, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c578 : Nat.Prime 5258145803 :=
  pock_of 5258145803 ((5258145803 - 1) / fprod [(2, 1), (7, 2), (13, 1), (4127273, 1)]) 5 33 [(2, 1), (7, 2), (13, 1), (4127273, 1)] ⟨s8, s21, s44, c577, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c579 : Nat.Prime 10516291607 :=
  pock_of 10516291607 ((10516291607 - 1) / fprod [(2, 1), (5258145803, 1)]) 5 34 [(2, 1), (5258145803, 1)] ⟨s8, c578, trivial⟩ (by decide +kernel)

theorem s580 : Nat.Prime 4733 := by norm_num

theorem s581 : Nat.Prime 64231 := by norm_num

theorem s582 : Nat.Prime 170299 := by norm_num

set_option maxHeartbeats 0 in
theorem c583 : Nat.Prime 64115689336777443540408188678599 :=
  pock_of 64115689336777443540408188678599 ((64115689336777443540408188678599 - 1) / fprod [(2, 1), (3, 1), (293, 1), (4733, 1), (64231, 1), (170299, 1)]) 3 106 [(2, 1), (3, 1), (293, 1), (4733, 1), (64231, 1), (170299, 1)] ⟨s8, s9, s289, s580, s581, s582, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c584 : Nat.Prime 40016176777023440810884308871063308198662406059274379535863217 :=
  pock_of 40016176777023440810884308871063308198662406059274379535863217 ((40016176777023440810884308871063308198662406059274379535863217 - 1) / fprod [(2, 4), (13, 2), (101, 1), (241, 1), (1511, 1), (14419, 1), (41387, 1), (10516291607, 1), (64115689336777443540408188678599, 1)]) 5 205 [(2, 4), (13, 2), (101, 1), (241, 1), (1511, 1), (14419, 1), (41387, 1), (10516291607, 1), (64115689336777443540408188678599, 1)] ⟨s8, s44, s32, s202, s574, s575, s576, c579, c583, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c585 : Nat.Prime 316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438776769 :=
  pock_of 316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438776769 ((316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438776769 - 1) / fprod [(2, 6), (383, 1), (3583, 1), (284854313781771731, 1), (316307870883523019064029, 1), (40016176777023440810884308871063308198662406059274379535863217, 1)]) 3 368 [(2, 6), (383, 1), (3583, 1), (284854313781771731, 1), (316307870883523019064029, 1), (40016176777023440810884308871063308198662406059274379535863217, 1)] ⟨s8, s145, s565, c569, c573, c584, trivial⟩ (by decide +kernel)

theorem s586 : Nat.Prime 1223 := by norm_num

theorem s587 : Nat.Prime 134191 := by norm_num

set_option maxHeartbeats 0 in
theorem c588 : Nat.Prime 1341911 :=
  pock_of 1341911 ((1341911 - 1) / fprod [(2, 1), (5, 1), (134191, 1)]) 14 21 [(2, 1), (5, 1), (134191, 1)] ⟨s8, s0, s587, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c589 : Nat.Prime 2683823 :=
  pock_of 2683823 ((2683823 - 1) / fprod [(2, 1), (1341911, 1)]) 5 22 [(2, 1), (1341911, 1)] ⟨s8, c588, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c590 : Nat.Prime 59081679523 :=
  pock_of 59081679523 ((59081679523 - 1) / fprod [(2, 1), (3, 2), (1223, 1), (2683823, 1)]) 2 36 [(2, 1), (3, 2), (1223, 1), (2683823, 1)] ⟨s8, s9, s586, c589, trivial⟩ (by decide +kernel)

theorem s591 : Nat.Prime 823 := by norm_num

theorem s592 : Nat.Prime 733 := by norm_num

set_option maxHeartbeats 0 in
theorem c593 : Nat.Prime 7356259 :=
  pock_of 7356259 ((7356259 - 1) / fprod [(2, 1), (3, 4), (7, 1), (13, 1)]) 7 23 [(2, 1), (3, 4), (7, 1), (13, 1)] ⟨s8, s9, s21, s44, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c594 : Nat.Prime 355881097903 :=
  pock_of 355881097903 ((355881097903 - 1) / fprod [(2, 1), (3, 1), (11, 1), (733, 1), (7356259, 1)]) 5 39 [(2, 1), (3, 1), (11, 1), (733, 1), (7356259, 1)] ⟨s8, s9, s1, s592, c593, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c595 : Nat.Prime 6443583158631719 :=
  pock_of 6443583158631719 ((6443583158631719 - 1) / fprod [(2, 1), (11, 1), (823, 1), (355881097903, 1)]) 11 53 [(2, 1), (11, 1), (823, 1), (355881097903, 1)] ⟨s8, s1, s591, c594, trivial⟩ (by decide +kernel)

theorem s596 : Nat.Prime 4943 := by norm_num

set_option maxHeartbeats 0 in
theorem c597 : Nat.Prime 31571102153 :=
  pock_of 31571102153 ((31571102153 - 1) / fprod [(2, 3), (17, 2), (601, 1)]) 3 35 [(2, 3), (17, 2), (601, 1)] ⟨s8, s87, s155, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c598 : Nat.Prime 2336261559323 :=
  pock_of 2336261559323 ((2336261559323 - 1) / fprod [(2, 1), (37, 1), (31571102153, 1)]) 2 42 [(2, 1), (37, 1), (31571102153, 1)] ⟨s8, s82, c597, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c599 : Nat.Prime 207866535979204603 :=
  pock_of 207866535979204603 ((207866535979204603 - 1) / fprod [(2, 1), (3, 2), (4943, 1), (2336261559323, 1)]) 7 58 [(2, 1), (3, 2), (4943, 1), (2336261559323, 1)] ⟨s8, s9, s596, c598, trivial⟩ (by decide +kernel)

theorem s600 : Nat.Prime 1129 := by norm_num

theorem s601 : Nat.Prime 7793 := by norm_num

theorem s602 : Nat.Prime 57793 := by norm_num

set_option maxHeartbeats 0 in
theorem c603 : Nat.Prime 517169615588175961199 :=
  pock_of 517169615588175961199 ((517169615588175961199 - 1) / fprod [(2, 1), (383, 1), (1129, 1), (7793, 1), (57793, 1)]) 17 69 [(2, 1), (383, 1), (1129, 1), (7793, 1), (57793, 1)] ⟨s8, s145, s600, s601, s602, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c604 : Nat.Prime 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473243237 :=
  pock_of 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473243237 ((87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473243237 - 1) / fprod [(2, 2), (53, 1), (59081679523, 1), (6443583158631719, 1), (207866535979204603, 1), (517169615588175961199, 1)]) 2 376 [(2, 2), (53, 1), (59081679523, 1), (6443583158631719, 1), (207866535979204603, 1), (517169615588175961199, 1)] ⟨s8, s83, c590, c595, c599, c603, trivial⟩ (by decide +kernel)

theorem s605 : Nat.Prime 863 := by norm_num

theorem s606 : Nat.Prime 2203 := by norm_num

theorem s607 : Nat.Prime 18077 := by norm_num

theorem s608 : Nat.Prime 4441 := by norm_num

set_option maxHeartbeats 0 in
theorem c609 : Nat.Prime 12326119849 :=
  pock_of 12326119849 ((12326119849 - 1) / fprod [(2, 3), (3, 2), (7, 1), (4441, 1)]) 11 34 [(2, 3), (3, 2), (7, 1), (4441, 1)] ⟨s8, s9, s21, s608, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c610 : Nat.Prime 820560079 :=
  pock_of 820560079 ((820560079 - 1) / fprod [(2, 1), (3, 3), (13, 1), (83, 1)]) 11 30 [(2, 1), (3, 3), (13, 1), (83, 1)] ⟨s8, s9, s44, s489, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c611 : Nat.Prime 88620488533 :=
  pock_of 88620488533 ((88620488533 - 1) / fprod [(2, 2), (3, 3), (820560079, 1)]) 2 37 [(2, 2), (3, 3), (820560079, 1)] ⟨s8, s9, c610, trivial⟩ (by decide +kernel)

theorem s612 : Nat.Prime 15559 := by norm_num

set_option maxHeartbeats 0 in
theorem c613 : Nat.Prime 25246967 :=
  pock_of 25246967 ((25246967 - 1) / fprod [(2, 1), (97, 1), (181, 1)]) 5 25 [(2, 1), (97, 1), (181, 1)] ⟨s8, s140, s424, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c614 : Nat.Prime 495810224651916244804771 :=
  pock_of 495810224651916244804771 ((495810224651916244804771 - 1) / fprod [(2, 1), (3, 3), (5, 1), (15559, 1), (25246967, 1)]) 2 79 [(2, 1), (3, 3), (5, 1), (15559, 1), (25246967, 1)] ⟨s8, s9, s0, s612, c613, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c615 : Nat.Prime 24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066943039637 :=
  pock_of 24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066943039637 ((24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066943039637 - 1) / fprod [(2, 2), (7, 1), (863, 1), (2203, 1), (2221, 1), (18077, 1), (12326119849, 1), (88620488533, 1), (495810224651916244804771, 1)]) 2 384 [(2, 2), (7, 1), (863, 1), (2203, 1), (2221, 1), (18077, 1), (12326119849, 1), (88620488533, 1), (495810224651916244804771, 1)] ⟨s8, s21, s605, s606, s410, s607, c609, c611, c614, trivial⟩ (by decide +kernel)

theorem s616 : Nat.Prime 109597 := by norm_num

set_option maxHeartbeats 0 in
theorem c617 : Nat.Prime 22412701 :=
  pock_of 22412701 ((22412701 - 1) / fprod [(2, 2), (3, 4), (5, 2)]) 10 25 [(2, 2), (3, 4), (5, 2)] ⟨s8, s9, s0, trivial⟩ (by decide +kernel)

theorem s618 : Nat.Prime 8719 := by norm_num

set_option maxHeartbeats 0 in
theorem c619 : Nat.Prime 6521813 :=
  pock_of 6521813 ((6521813 - 1) / fprod [(2, 2), (11, 1), (17, 1), (8719, 1)]) 2 23 [(2, 2), (11, 1), (17, 1), (8719, 1)] ⟨s8, s1, s87, s618, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c620 : Nat.Prime 1330449853 :=
  pock_of 1330449853 ((1330449853 - 1) / fprod [(2, 2), (3, 1), (17, 1), (6521813, 1)]) 2 31 [(2, 2), (3, 1), (17, 1), (6521813, 1)] ⟨s8, s9, s87, c619, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c621 : Nat.Prime 1019917535510389 :=
  pock_of 1019917535510389 ((1019917535510389 - 1) / fprod [(2, 2), (3, 1), (193, 1), (331, 1), (1330449853, 1)]) 2 50 [(2, 2), (3, 1), (193, 1), (331, 1), (1330449853, 1)] ⟨s8, s9, s80, s4, c620, trivial⟩ (by decide +kernel)

theorem s622 : Nat.Prime 39877 := by norm_num

theorem s623 : Nat.Prime 526739 := by norm_num

set_option maxHeartbeats 0 in
theorem c624 : Nat.Prime 32657819 :=
  pock_of 32657819 ((32657819 - 1) / fprod [(2, 1), (31, 1), (526739, 1)]) 6 25 [(2, 1), (31, 1), (526739, 1)] ⟨s8, s2, s623, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c625 : Nat.Prime 17896484813 :=
  pock_of 17896484813 ((17896484813 - 1) / fprod [(2, 2), (137, 1), (32657819, 1)]) 2 35 [(2, 2), (137, 1), (32657819, 1)] ⟨s8, s122, c624, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c626 : Nat.Prime 17624501052234072697 :=
  pock_of 17624501052234072697 ((17624501052234072697 - 1) / fprod [(2, 3), (3, 2), (7, 3), (39877, 1), (17896484813, 1)]) 5 64 [(2, 3), (3, 2), (7, 3), (39877, 1), (17896484813, 1)] ⟨s8, s9, s21, s622, c625, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c627 : Nat.Prime 317241018940213308547 :=
  pock_of 317241018940213308547 ((317241018940213308547 - 1) / fprod [(2, 1), (3, 2), (17624501052234072697, 1)]) 2 69 [(2, 1), (3, 2), (17624501052234072697, 1)] ⟨s8, s9, c626, trivial⟩ (by decide +kernel)

theorem s628 : Nat.Prime 116471 := by norm_num

set_option maxHeartbeats 0 in
theorem c629 : Nat.Prime 33948137 :=
  pock_of 33948137 ((33948137 - 1) / fprod [(2, 3), (19, 1), (173, 1)]) 3 26 [(2, 3), (19, 1), (173, 1)] ⟨s8, s24, s90, trivial⟩ (by decide +kernel)

theorem s630 : Nat.Prime 30983 := by norm_num

theorem s631 : Nat.Prime 16729 := by norm_num

set_option maxHeartbeats 0 in
theorem c632 : Nat.Prime 1907107 :=
  pock_of 1907107 ((1907107 - 1) / fprod [(2, 1), (3, 1), (19, 1), (16729, 1)]) 2 21 [(2, 1), (3, 1), (19, 1), (16729, 1)] ⟨s8, s9, s24, s631, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c633 : Nat.Prime 3308922186137 :=
  pock_of 3308922186137 ((3308922186137 - 1) / fprod [(2, 3), (7, 1), (30983, 1), (1907107, 1)]) 3 42 [(2, 3), (7, 1), (30983, 1), (1907107, 1)] ⟨s8, s21, s630, c632, trivial⟩ (by decide +kernel)

theorem s634 : Nat.Prime 12983 := by norm_num

theorem s635 : Nat.Prime 64063 := by norm_num

theorem s636 : Nat.Prime 1109 := by norm_num

set_option maxHeartbeats 0 in
theorem c637 : Nat.Prime 37570703 :=
  pock_of 37570703 ((37570703 - 1) / fprod [(2, 1), (13, 1), (1109, 1)]) 5 26 [(2, 1), (13, 1), (1109, 1)] ⟨s8, s44, s636, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c638 : Nat.Prime 216620275166011 :=
  pock_of 216620275166011 ((216620275166011 - 1) / fprod [(2, 1), (3, 2), (5, 1), (64063, 1), (37570703, 1)]) 3 48 [(2, 1), (3, 2), (5, 1), (64063, 1), (37570703, 1)] ⟨s8, s9, s0, s635, c637, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c639 : Nat.Prime 137011651364017068578060266811188408489493 :=
  pock_of 137011651364017068578060266811188408489493 ((137011651364017068578060266811188408489493 - 1) / fprod [(2, 2), (7, 1), (41, 1), (12983, 1), (216620275166011, 1)]) 2 137 [(2, 2), (7, 1), (41, 1), (12983, 1), (216620275166011, 1)] ⟨s8, s21, s52, s634, c638, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c640 : Nat.Prime 64532769861919265124853943285947656914994281109252589178497695903853 :=
  pock_of 64532769861919265124853943285947656914994281109252589178497695903853 ((64532769861919265124853943285947656914994281109252589178497695903853 - 1) / fprod [(2, 2), (3, 2), (116471, 1), (33948137, 1), (3308922186137, 1), (137011651364017068578060266811188408489493, 1)]) 2 226 [(2, 2), (3, 2), (116471, 1), (33948137, 1), (3308922186137, 1), (137011651364017068578060266811188408489493, 1)] ⟨s8, s9, s628, c629, c633, c639, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c641 : Nat.Prime 6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839605209 :=
  pock_of 6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839605209 ((6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839605209 - 1) / fprod [(2, 3), (17, 1), (109597, 1), (22412701, 1), (1019917535510389, 1), (317241018940213308547, 1), (64532769861919265124853943285947656914994281109252589178497695903853, 1)]) 3 392 [(2, 3), (17, 1), (109597, 1), (22412701, 1), (1019917535510389, 1), (317241018940213308547, 1), (64532769861919265124853943285947656914994281109252589178497695903853, 1)] ⟨s8, s87, s616, c617, c621, c627, c640, trivial⟩ (by decide +kernel)

theorem s642 : Nat.Prime 7489 := by norm_num

theorem s643 : Nat.Prime 28703 := by norm_num

set_option maxHeartbeats 0 in
theorem c644 : Nat.Prime 93155533 :=
  pock_of 93155533 ((93155533 - 1) / fprod [(2, 2), (3, 1), (101, 2)]) 2 27 [(2, 2), (3, 1), (101, 2)] ⟨s8, s9, s32, trivial⟩ (by decide +kernel)

theorem s645 : Nat.Prime 716899 := by norm_num

set_option maxHeartbeats 0 in
theorem c646 : Nat.Prime 2867597 :=
  pock_of 2867597 ((2867597 - 1) / fprod [(2, 2), (716899, 1)]) 2 22 [(2, 2), (716899, 1)] ⟨s8, s645, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c647 : Nat.Prime 74557523 :=
  pock_of 74557523 ((74557523 - 1) / fprod [(2, 1), (13, 1), (2867597, 1)]) 5 27 [(2, 1), (13, 1), (2867597, 1)] ⟨s8, s44, c646, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c648 : Nat.Prime 838099838425285873 :=
  pock_of 838099838425285873 ((838099838425285873 - 1) / fprod [(2, 4), (3, 2), (74557523, 1)]) 7 60 [(2, 4), (3, 2), (74557523, 1)] ⟨s8, s9, c647, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c649 : Nat.Prime 100571980611034304761 :=
  pock_of 100571980611034304761 ((100571980611034304761 - 1) / fprod [(2, 3), (3, 1), (5, 1), (838099838425285873, 1)]) 17 67 [(2, 3), (3, 1), (5, 1), (838099838425285873, 1)] ⟨s8, s9, s0, c648, trivial⟩ (by decide +kernel)

theorem s650 : Nat.Prime 235927 := by norm_num

theorem s651 : Nat.Prime 84347 := by norm_num

theorem s652 : Nat.Prime 56747 := by norm_num

theorem s653 : Nat.Prime 34253 := by norm_num

set_option maxHeartbeats 0 in
theorem c654 : Nat.Prime 36376687 :=
  pock_of 36376687 ((36376687 - 1) / fprod [(2, 1), (3, 2), (59, 1), (34253, 1)]) 3 26 [(2, 1), (3, 2), (59, 1), (34253, 1)] ⟨s8, s9, s147, s653, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c655 : Nat.Prime 218260123 :=
  pock_of 218260123 ((218260123 - 1) / fprod [(2, 1), (3, 1), (36376687, 1)]) 3 28 [(2, 1), (3, 1), (36376687, 1)] ⟨s8, s9, c654, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c656 : Nat.Prime 148627286398573 :=
  pock_of 148627286398573 ((148627286398573 - 1) / fprod [(2, 2), (3, 1), (56747, 1), (218260123, 1)]) 6 48 [(2, 2), (3, 1), (56747, 1), (218260123, 1)] ⟨s8, s9, s652, c655, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c657 : Nat.Prime 25072531451720873663 :=
  pock_of 25072531451720873663 ((25072531451720873663 - 1) / fprod [(2, 1), (84347, 1), (148627286398573, 1)]) 5 65 [(2, 1), (84347, 1), (148627286398573, 1)] ⟨s8, s651, c656, trivial⟩ (by decide +kernel)

theorem s658 : Nat.Prime 311957 := by norm_num

theorem s659 : Nat.Prime 269 := by norm_num

theorem s660 : Nat.Prime 883 := by norm_num

theorem s661 : Nat.Prime 2251 := by norm_num

theorem s662 : Nat.Prime 4567 := by norm_num

theorem s663 : Nat.Prime 1061 := by norm_num

theorem s664 : Nat.Prime 44729 := by norm_num

theorem s665 : Nat.Prime 391739 := by norm_num

set_option maxHeartbeats 0 in
theorem c666 : Nat.Prime 16453039 :=
  pock_of 16453039 ((16453039 - 1) / fprod [(2, 1), (3, 1), (7, 1), (391739, 1)]) 6 24 [(2, 1), (3, 1), (7, 1), (391739, 1)] ⟨s8, s9, s21, s665, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c667 : Nat.Prime 32971890157 :=
  pock_of 32971890157 ((32971890157 - 1) / fprod [(2, 2), (3, 1), (167, 1), (16453039, 1)]) 2 35 [(2, 2), (3, 1), (167, 1), (16453039, 1)] ⟨s8, s9, s100, c666, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c668 : Nat.Prime 197831340943 :=
  pock_of 197831340943 ((197831340943 - 1) / fprod [(2, 1), (3, 1), (32971890157, 1)]) 5 38 [(2, 1), (3, 1), (32971890157, 1)] ⟨s8, s9, c667, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c669 : Nat.Prime 190191784943183323978371101 :=
  pock_of 190191784943183323978371101 ((190191784943183323978371101 - 1) / fprod [(2, 2), (5, 2), (11, 1), (197831340943, 1)]) 2 88 [(2, 2), (5, 2), (11, 1), (197831340943, 1)] ⟨s8, s0, s1, c668, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c670 : Nat.Prime 1521534279545466591826968809 :=
  pock_of 1521534279545466591826968809 ((1521534279545466591826968809 - 1) / fprod [(2, 3), (190191784943183323978371101, 1)]) 3 91 [(2, 3), (190191784943183323978371101, 1)] ⟨s8, c669, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c671 : Nat.Prime 144416331807932629744328051234168843 :=
  pock_of 144416331807932629744328051234168843 ((144416331807932629744328051234168843 - 1) / fprod [(2, 1), (1061, 1), (44729, 1), (1521534279545466591826968809, 1)]) 2 117 [(2, 1), (1061, 1), (44729, 1), (1521534279545466591826968809, 1)] ⟨s8, s663, s664, c670, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c672 : Nat.Prime 866497990847595778465968307405013059 :=
  pock_of 866497990847595778465968307405013059 ((866497990847595778465968307405013059 - 1) / fprod [(2, 1), (3, 1), (144416331807932629744328051234168843, 1)]) 2 120 [(2, 1), (3, 1), (144416331807932629744328051234168843, 1)] ⟨s8, s9, c671, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c673 : Nat.Prime 12695163562323521963044056967031455301840053646887 :=
  pock_of 12695163562323521963044056967031455301840053646887 ((12695163562323521963044056967031455301840053646887 - 1) / fprod [(2, 1), (3, 1), (269, 1), (883, 1), (2251, 1), (4567, 1), (866497990847595778465968307405013059, 1)]) 3 164 [(2, 1), (3, 1), (269, 1), (883, 1), (2251, 1), (4567, 1), (866497990847595778465968307405013059, 1)] ⟨s8, s9, s659, s660, s661, s662, c672, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c674 : Nat.Prime 150493115297646839758962725412040804660652469389833258643 :=
  pock_of 150493115297646839758962725412040804660652469389833258643 ((150493115297646839758962725412040804660652469389833258643 - 1) / fprod [(2, 1), (19, 1), (311957, 1), (12695163562323521963044056967031455301840053646887, 1)]) 2 187 [(2, 1), (19, 1), (311957, 1), (12695163562323521963044056967031455301840053646887, 1)] ⟨s8, s24, s658, c673, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c675 : Nat.Prime 169139897671401649207808690043327924312750435660946231668597314319364510383101744171 :=
  pock_of 169139897671401649207808690043327924312750435660946231668597314319364510383101744171 ((169139897671401649207808690043327924312750435660946231668597314319364510383101744171 - 1) / fprod [(2, 1), (5, 1), (19, 1), (235927, 1), (25072531451720873663, 1), (150493115297646839758962725412040804660652469389833258643, 1)]) 2 277 [(2, 1), (5, 1), (19, 1), (235927, 1), (25072531451720873663, 1), (150493115297646839758962725412040804660652469389833258643, 1)] ⟨s8, s0, s24, s650, c657, c674, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c676 : Nat.Prime 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959731447 :=
  pock_of 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959731447 ((2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959731447 - 1) / fprod [(2, 1), (3, 1), (7489, 1), (28703, 1), (93155533, 1), (100571980611034304761, 1), (169139897671401649207808690043327924312750435660946231668597314319364510383101744171, 1)]) 3 400 [(2, 1), (3, 1), (7489, 1), (28703, 1), (93155533, 1), (100571980611034304761, 1), (169139897671401649207808690043327924312750435660946231668597314319364510383101744171, 1)] ⟨s8, s9, s642, s643, c644, c649, c675, trivial⟩ (by decide +kernel)

theorem s677 : Nat.Prime 3851 := by norm_num

theorem s678 : Nat.Prime 4861 := by norm_num

theorem s679 : Nat.Prime 3467 := by norm_num

set_option maxHeartbeats 0 in
theorem c680 : Nat.Prime 5789891 :=
  pock_of 5789891 ((5789891 - 1) / fprod [(2, 1), (5, 1), (167, 1), (3467, 1)]) 6 23 [(2, 1), (5, 1), (167, 1), (3467, 1)] ⟨s8, s0, s100, s679, trivial⟩ (by decide +kernel)

theorem s681 : Nat.Prime 32531 := by norm_num

theorem s682 : Nat.Prime 54139 := by norm_num

set_option maxHeartbeats 0 in
theorem c683 : Nat.Prime 11716760972857117579 :=
  pock_of 11716760972857117579 ((11716760972857117579 - 1) / fprod [(2, 1), (3, 1), (29, 1), (32531, 1), (54139, 1)]) 3 64 [(2, 1), (3, 1), (29, 1), (32531, 1), (54139, 1)] ⟨s8, s9, s22, s681, s682, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c684 : Nat.Prime 1025113 :=
  pock_of 1025113 ((1025113 - 1) / fprod [(2, 3), (3, 1), (11, 2)]) 5 20 [(2, 3), (3, 1), (11, 2)] ⟨s8, s9, s1, trivial⟩ (by decide +kernel)

theorem s685 : Nat.Prime 4217 := by norm_num

set_option maxHeartbeats 0 in
theorem c686 : Nat.Prime 21159161 :=
  pock_of 21159161 ((21159161 - 1) / fprod [(2, 3), (5, 1), (11, 1), (19, 1)]) 6 25 [(2, 3), (5, 1), (11, 1), (19, 1)] ⟨s8, s0, s1, s24, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c687 : Nat.Prime 124027172892431 :=
  pock_of 124027172892431 ((124027172892431 - 1) / fprod [(2, 1), (5, 1), (139, 1), (4217, 1), (21159161, 1)]) 7 47 [(2, 1), (5, 1), (139, 1), (4217, 1), (21159161, 1)] ⟨s8, s0, s54, s685, c686, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c688 : Nat.Prime 2845905669037225610403280507 :=
  pock_of 2845905669037225610403280507 ((2845905669037225610403280507 - 1) / fprod [(2, 1), (3, 5), (11, 1), (53, 1), (79, 1), (1025113, 1), (124027172892431, 1)]) 3 92 [(2, 1), (3, 5), (11, 1), (53, 1), (79, 1), (1025113, 1), (124027172892431, 1)] ⟨s8, s9, s1, s83, s3, c684, c687, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c689 : Nat.Prime 627440385707582426053018125484090845262177494922473844946893937672054123806336803541937264773086545786776463753253544356553 :=
  pock_of 627440385707582426053018125484090845262177494922473844946893937672054123806336803541937264773086545786776463753253544356553 ((627440385707582426053018125484090845262177494922473844946893937672054123806336803541937264773086545786776463753253544356553 - 1) / fprod [(2, 3), (3, 1), (11, 1), (17, 1), (181, 1), (3851, 1), (4861, 1), (5789891, 1), (11716760972857117579, 1), (2845905669037225610403280507, 1)]) 5 408 [(2, 3), (3, 1), (11, 1), (17, 1), (181, 1), (3851, 1), (4861, 1), (5789891, 1), (11716760972857117579, 1), (2845905669037225610403280507, 1)] ⟨s8, s9, s1, s87, s424, s677, s678, c680, c683, c688, trivial⟩ (by decide +kernel)

theorem s690 : Nat.Prime 215279 := by norm_num

theorem s691 : Nat.Prime 2969 := by norm_num

set_option maxHeartbeats 0 in
theorem c692 : Nat.Prime 1840781 :=
  pock_of 1840781 ((1840781 - 1) / fprod [(2, 2), (5, 1), (31, 1), (2969, 1)]) 2 21 [(2, 2), (5, 1), (31, 1), (2969, 1)] ⟨s8, s0, s2, s691, trivial⟩ (by decide +kernel)

theorem s693 : Nat.Prime 947 := by norm_num

set_option maxHeartbeats 0 in
theorem c694 : Nat.Prime 10010991205327493 :=
  pock_of 10010991205327493 ((10010991205327493 - 1) / fprod [(2, 2), (37, 1), (73, 1), (947, 1), (1499, 1)]) 2 54 [(2, 2), (37, 1), (73, 1), (947, 1), (1499, 1)] ⟨s8, s82, s88, s693, s68, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c695 : Nat.Prime 14018801 :=
  pock_of 14018801 ((14018801 - 1) / fprod [(2, 4), (5, 2), (101, 1)]) 3 24 [(2, 4), (5, 2), (101, 1)] ⟨s8, s0, s32, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c696 : Nat.Prime 280376021 :=
  pock_of 280376021 ((280376021 - 1) / fprod [(2, 2), (5, 1), (14018801, 1)]) 3 29 [(2, 2), (5, 1), (14018801, 1)] ⟨s8, s0, c695, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c697 : Nat.Prime 5046768379 :=
  pock_of 5046768379 ((5046768379 - 1) / fprod [(2, 1), (3, 2), (280376021, 1)]) 10 33 [(2, 1), (3, 2), (280376021, 1)] ⟨s8, s9, c696, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c698 : Nat.Prime 13020662417821 :=
  pock_of 13020662417821 ((13020662417821 - 1) / fprod [(2, 2), (3, 1), (5, 1), (43, 1), (5046768379, 1)]) 2 44 [(2, 2), (3, 1), (5, 1), (43, 1), (5046768379, 1)] ⟨s8, s9, s0, s33, c697, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c699 : Nat.Prime 151638634517943367 :=
  pock_of 151638634517943367 ((151638634517943367 - 1) / fprod [(2, 1), (3, 2), (647, 1), (13020662417821, 1)]) 5 58 [(2, 1), (3, 2), (647, 1), (13020662417821, 1)] ⟨s8, s9, s59, c698, trivial⟩ (by decide +kernel)

theorem s700 : Nat.Prime 421 := by norm_num

theorem s701 : Nat.Prime 5591 := by norm_num

set_option maxHeartbeats 0 in
theorem c702 : Nat.Prime 2044963 :=
  pock_of 2044963 ((2044963 - 1) / fprod [(2, 1), (3, 2), (103, 1)]) 2 21 [(2, 1), (3, 2), (103, 1)] ⟨s8, s9, s18, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c703 : Nat.Prime 1819311710288889537220947494460583 :=
  pock_of 1819311710288889537220947494460583 ((1819311710288889537220947494460583 - 1) / fprod [(2, 1), (3, 1), (13, 1), (17, 1), (19, 1), (421, 1), (5591, 1), (2044963, 1)]) 5 111 [(2, 1), (3, 1), (13, 1), (17, 1), (19, 1), (421, 1), (5591, 1), (2044963, 1)] ⟨s8, s9, s44, s87, s24, s700, s701, c702, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c704 : Nat.Prime 16261163329588177875207386418796021073044766743407447148207001218000736041980895491795207445369159644973956685605154352658991 :=
  pock_of 16261163329588177875207386418796021073044766743407447148207001218000736041980895491795207445369159644973956685605154352658991 ((16261163329588177875207386418796021073044766743407447148207001218000736041980895491795207445369159644973956685605154352658991 - 1) / fprod [(2, 1), (3, 1), (5, 1), (7, 2), (23, 1), (37, 1), (215279, 1), (1840781, 1), (10010991205327493, 1), (151638634517943367, 1), (1819311710288889537220947494460583, 1)]) 13 413 [(2, 1), (3, 1), (5, 1), (7, 2), (23, 1), (37, 1), (215279, 1), (1840781, 1), (10010991205327493, 1), (151638634517943367, 1), (1819311710288889537220947494460583, 1)] ⟨s8, s9, s0, s21, s41, s82, s690, c692, c694, c699, c703, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c705 : Nat.Prime 195133959955058134502488637025552252876537200920889365778484014616008832503770745901542489344429915739687480227261852231907893 :=
  pock_of 195133959955058134502488637025552252876537200920889365778484014616008832503770745901542489344429915739687480227261852231907893 ((195133959955058134502488637025552252876537200920889365778484014616008832503770745901542489344429915739687480227261852231907893 - 1) / fprod [(2, 2), (3, 1), (16261163329588177875207386418796021073044766743407447148207001218000736041980895491795207445369159644973956685605154352658991, 1)]) 5 417 [(2, 2), (3, 1), (16261163329588177875207386418796021073044766743407447148207001218000736041980895491795207445369159644973956685605154352658991, 1)] ⟨s8, s9, c704, trivial⟩ (by decide +kernel)

theorem s706 : Nat.Prime 2521 := by norm_num

theorem s707 : Nat.Prime 1087 := by norm_num

theorem s708 : Nat.Prime 3203 := by norm_num

set_option maxHeartbeats 0 in
theorem c709 : Nat.Prime 94862804866943 :=
  pock_of 94862804866943 ((94862804866943 - 1) / fprod [(2, 1), (7, 1), (1087, 1), (3203, 1)]) 5 47 [(2, 1), (7, 1), (1087, 1), (3203, 1)] ⟨s8, s21, s707, s708, trivial⟩ (by decide +kernel)

theorem s710 : Nat.Prime 1433 := by norm_num

set_option maxHeartbeats 0 in
theorem c711 : Nat.Prime 1977751 :=
  pock_of 1977751 ((1977751 - 1) / fprod [(2, 1), (3, 3), (5, 3)]) 3 21 [(2, 1), (3, 3), (5, 3)] ⟨s8, s9, s0, trivial⟩ (by decide +kernel)

theorem s712 : Nat.Prime 4457 := by norm_num

set_option maxHeartbeats 0 in
theorem c713 : Nat.Prime 1158821 :=
  pock_of 1158821 ((1158821 - 1) / fprod [(2, 2), (5, 1), (13, 1), (4457, 1)]) 2 21 [(2, 2), (5, 1), (13, 1), (4457, 1)] ⟨s8, s0, s44, s712, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c714 : Nat.Prime 81849844873 :=
  pock_of 81849844873 ((81849844873 - 1) / fprod [(2, 3), (3, 4), (109, 1), (1158821, 1)]) 5 37 [(2, 3), (3, 4), (109, 1), (1158821, 1)] ⟨s8, s9, s405, c713, trivial⟩ (by decide +kernel)

theorem s715 : Nat.Prime 312089 := by norm_num

set_option maxHeartbeats 0 in
theorem c716 : Nat.Prime 132786657747389 :=
  pock_of 132786657747389 ((132786657747389 - 1) / fprod [(2, 2), (173, 1), (312089, 1)]) 2 47 [(2, 2), (173, 1), (312089, 1)] ⟨s8, s90, s715, trivial⟩ (by decide +kernel)

theorem s717 : Nat.Prime 30323 := by norm_num

theorem s718 : Nat.Prime 619 := by norm_num

theorem s719 : Nat.Prime 19031 := by norm_num

set_option maxHeartbeats 0 in
theorem c720 : Nat.Prime 94241513 :=
  pock_of 94241513 ((94241513 - 1) / fprod [(2, 3), (619, 1), (19031, 1)]) 3 27 [(2, 3), (619, 1), (19031, 1)] ⟨s8, s718, s719, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c721 : Nat.Prime 72942931063 :=
  pock_of 72942931063 ((72942931063 - 1) / fprod [(2, 1), (3, 2), (43, 1), (94241513, 1)]) 5 37 [(2, 1), (3, 2), (43, 1), (94241513, 1)] ⟨s8, s9, s33, c720, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c722 : Nat.Prime 4423696997246699 :=
  pock_of 4423696997246699 ((4423696997246699 - 1) / fprod [(2, 1), (30323, 1), (72942931063, 1)]) 2 52 [(2, 1), (30323, 1), (72942931063, 1)] ⟨s8, s717, c721, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c723 : Nat.Prime 8847393994493399 :=
  pock_of 8847393994493399 ((8847393994493399 - 1) / fprod [(2, 1), (4423696997246699, 1)]) 7 53 [(2, 1), (4423696997246699, 1)] ⟨s8, c722, trivial⟩ (by decide +kernel)

theorem s724 : Nat.Prime 18913 := by norm_num

set_option maxHeartbeats 0 in
theorem c725 : Nat.Prime 8005271 :=
  pock_of 8005271 ((8005271 - 1) / fprod [(2, 1), (5, 1), (7, 1), (13, 1), (19, 1)]) 14 23 [(2, 1), (5, 1), (7, 1), (13, 1), (19, 1)] ⟨s8, s0, s21, s44, s24, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c726 : Nat.Prime 53596906409743 :=
  pock_of 53596906409743 ((53596906409743 - 1) / fprod [(2, 1), (3, 1), (59, 1), (18913, 1), (8005271, 1)]) 3 46 [(2, 1), (3, 1), (59, 1), (18913, 1), (8005271, 1)] ⟨s8, s9, s147, s724, c725, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c727 : Nat.Prime 18008560553673649 :=
  pock_of 18008560553673649 ((18008560553673649 - 1) / fprod [(2, 4), (3, 1), (7, 1), (53596906409743, 1)]) 13 54 [(2, 4), (3, 1), (7, 1), (53596906409743, 1)] ⟨s8, s9, s21, c726, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c728 : Nat.Prime 1046691173733080509212575517864459897451624259537063605300401791800086581674920825185457332865569163983417549 :=
  pock_of 1046691173733080509212575517864459897451624259537063605300401791800086581674920825185457332865569163983417549 ((1046691173733080509212575517864459897451624259537063605300401791800086581674920825185457332865569163983417549 - 1) / fprod [(2, 2), (1433, 1), (1977751, 1), (81849844873, 1), (132786657747389, 1), (8847393994493399, 1), (18008560553673649, 1)]) 2 359 [(2, 2), (1433, 1), (1977751, 1), (81849844873, 1), (132786657747389, 1), (8847393994493399, 1), (18008560553673649, 1)] ⟨s8, s710, c711, c714, c716, c723, c727, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c729 : Nat.Prime 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531460669 :=
  pock_of 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531460669 ((61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531460669 - 1) / fprod [(2, 2), (61, 1), (2521, 1), (94862804866943, 1), (1046691173733080509212575517864459897451624259537063605300401791800086581674920825185457332865569163983417549, 1)]) 2 425 [(2, 2), (61, 1), (2521, 1), (94862804866943, 1), (1046691173733080509212575517864459897451624259537063605300401791800086581674920825185457332865569163983417549, 1)] ⟨s8, s234, s706, c709, c728, trivial⟩ (by decide +kernel)

theorem s730 : Nat.Prime 853 := by norm_num

theorem s731 : Nat.Prime 21191 := by norm_num

set_option maxHeartbeats 0 in
theorem c732 : Nat.Prime 36151847 :=
  pock_of 36151847 ((36151847 - 1) / fprod [(2, 1), (853, 1), (21191, 1)]) 5 26 [(2, 1), (853, 1), (21191, 1)] ⟨s8, s730, s731, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c733 : Nat.Prime 132604974797 :=
  pock_of 132604974797 ((132604974797 - 1) / fprod [(2, 2), (7, 1), (131, 1), (36151847, 1)]) 3 37 [(2, 2), (7, 1), (131, 1), (36151847, 1)] ⟨s8, s21, s19, c732, trivial⟩ (by decide +kernel)

theorem s734 : Nat.Prime 4507 := by norm_num

set_option maxHeartbeats 0 in
theorem c735 : Nat.Prime 3042761422959721 :=
  pock_of 3042761422959721 ((3042761422959721 - 1) / fprod [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (41, 1), (4507, 1)]) 13 52 [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (41, 1), (4507, 1)] ⟨s8, s9, s0, s21, s1, s52, s734, trivial⟩ (by decide +kernel)

theorem s736 : Nat.Prime 962413 := by norm_num

theorem s737 : Nat.Prime 7993 := by norm_num

set_option maxHeartbeats 0 in
theorem c738 : Nat.Prime 27336061 :=
  pock_of 27336061 ((27336061 - 1) / fprod [(2, 2), (3, 2), (5, 1), (19, 1), (7993, 1)]) 6 25 [(2, 2), (3, 2), (5, 1), (19, 1), (7993, 1)] ⟨s8, s9, s0, s24, s737, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c739 : Nat.Prime 315702965702317 :=
  pock_of 315702965702317 ((315702965702317 - 1) / fprod [(2, 2), (3, 1), (962413, 1), (27336061, 1)]) 2 49 [(2, 2), (3, 1), (962413, 1), (27336061, 1)] ⟨s8, s9, s736, c738, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c740 : Nat.Prime 37252949952873407 :=
  pock_of 37252949952873407 ((37252949952873407 - 1) / fprod [(2, 1), (59, 1), (315702965702317, 1)]) 5 56 [(2, 1), (59, 1), (315702965702317, 1)] ⟨s8, s147, c739, trivial⟩ (by decide +kernel)

theorem s741 : Nat.Prime 25657 := by norm_num

set_option maxHeartbeats 0 in
theorem c742 : Nat.Prime 68074185847928685377 :=
  pock_of 68074185847928685377 ((68074185847928685377 - 1) / fprod [(2, 6), (7, 1), (17, 1), (19, 1), (67, 1), (25657, 1)]) 3 66 [(2, 6), (7, 1), (17, 1), (19, 1), (67, 1), (25657, 1)] ⟨s8, s21, s87, s24, s302, s741, trivial⟩ (by decide +kernel)

theorem s743 : Nat.Prime 1601 := by norm_num

theorem s744 : Nat.Prime 11549 := by norm_num

theorem s745 : Nat.Prime 333769 := by norm_num

theorem s746 : Nat.Prime 177791 := by norm_num

set_option maxHeartbeats 0 in
theorem c747 : Nat.Prime 54759629 :=
  pock_of 54759629 ((54759629 - 1) / fprod [(2, 2), (7, 1), (11, 1), (177791, 1)]) 2 26 [(2, 2), (7, 1), (11, 1), (177791, 1)] ⟨s8, s21, s1, s746, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c748 : Nat.Prime 11114578411 :=
  pock_of 11114578411 ((11114578411 - 1) / fprod [(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (67, 1)]) 10 34 [(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (67, 1)] ⟨s8, s9, s0, s44, s87, s302, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c749 : Nat.Prime 727766844247374912577932369703699044786909762043985356009013761801 :=
  pock_of 727766844247374912577932369703699044786909762043985356009013761801 ((727766844247374912577932369703699044786909762043985356009013761801 - 1) / fprod [(2, 3), (3, 2), (5, 2), (1601, 1), (11549, 1), (333769, 1), (54759629, 1), (11114578411, 1)]) 11 219 [(2, 3), (3, 2), (5, 2), (1601, 1), (11549, 1), (333769, 1), (54759629, 1), (11114578411, 1)] ⟨s8, s9, s0, s743, s744, s745, c747, c748, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c750 : Nat.Prime 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284400135119 :=
  pock_of 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284400135119 ((19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284400135119 - 1) / fprod [(2, 1), (13, 1), (132604974797, 1), (3042761422959721, 1), (37252949952873407, 1), (68074185847928685377, 1), (727766844247374912577932369703699044786909762043985356009013761801, 1)]) 34 433 [(2, 1), (13, 1), (132604974797, 1), (3042761422959721, 1), (37252949952873407, 1), (68074185847928685377, 1), (727766844247374912577932369703699044786909762043985356009013761801, 1)] ⟨s8, s44, c733, c735, c740, c742, c749, trivial⟩ (by decide +kernel)

theorem s751 : Nat.Prime 263 := by norm_num

theorem s752 : Nat.Prime 23203 := by norm_num

theorem s753 : Nat.Prime 612263 := by norm_num

theorem s754 : Nat.Prime 1613 := by norm_num

theorem s755 : Nat.Prime 119489 := by norm_num

set_option maxHeartbeats 0 in
theorem c756 : Nat.Prime 1927357571 :=
  pock_of 1927357571 ((1927357571 - 1) / fprod [(2, 1), (5, 1), (1613, 1), (119489, 1)]) 2 31 [(2, 1), (5, 1), (1613, 1), (119489, 1)] ⟨s8, s0, s754, s755, trivial⟩ (by decide +kernel)

theorem s757 : Nat.Prime 44279 := by norm_num

set_option maxHeartbeats 0 in
theorem c758 : Nat.Prime 315379302893 :=
  pock_of 315379302893 ((315379302893 - 1) / fprod [(2, 2), (23, 1), (44279, 1)]) 2 39 [(2, 2), (23, 1), (44279, 1)] ⟨s8, s41, s757, trivial⟩ (by decide +kernel)

theorem s759 : Nat.Prime 4079 := by norm_num

theorem s760 : Nat.Prime 14327 := by norm_num

theorem s761 : Nat.Prime 52081 := by norm_num

set_option maxHeartbeats 0 in
theorem c762 : Nat.Prime 10207877 :=
  pock_of 10207877 ((10207877 - 1) / fprod [(2, 2), (7, 2), (52081, 1)]) 2 24 [(2, 2), (7, 2), (52081, 1)] ⟨s8, s21, s761, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c763 : Nat.Prime 16351794008761 :=
  pock_of 16351794008761 ((16351794008761 - 1) / fprod [(2, 3), (3, 1), (5, 1), (7, 1), (1907, 1), (10207877, 1)]) 11 44 [(2, 3), (3, 1), (5, 1), (7, 1), (1907, 1), (10207877, 1)] ⟨s8, s9, s0, s21, s370, c762, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c764 : Nat.Prime 9555961111223933769131 :=
  pock_of 9555961111223933769131 ((9555961111223933769131 - 1) / fprod [(2, 1), (5, 1), (4079, 1), (14327, 1), (16351794008761, 1)]) 2 74 [(2, 1), (5, 1), (4079, 1), (14327, 1), (16351794008761, 1)] ⟨s8, s0, s759, s760, c763, trivial⟩ (by decide +kernel)

theorem s765 : Nat.Prime 17389 := by norm_num

theorem s766 : Nat.Prime 411937 := by norm_num

set_option maxHeartbeats 0 in
theorem c767 : Nat.Prime 333668971 :=
  pock_of 333668971 ((333668971 - 1) / fprod [(2, 1), (3, 4), (5, 1), (411937, 1)]) 2 29 [(2, 1), (3, 4), (5, 1), (411937, 1)] ⟨s8, s9, s0, s766, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c768 : Nat.Prime 80981014755788025181064849660327 :=
  pock_of 80981014755788025181064849660327 ((80981014755788025181064849660327 - 1) / fprod [(2, 1), (13, 1), (67, 1), (17389, 1), (333668971, 1)]) 5 106 [(2, 1), (13, 1), (67, 1), (17389, 1), (333668971, 1)] ⟨s8, s44, s302, s765, c767, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c769 : Nat.Prime 6408618978071972467109041692977377947361419109761187605191204559105169094422546906281089567965658301640092918433248067534136392521347 :=
  pock_of 6408618978071972467109041692977377947361419109761187605191204559105169094422546906281089567965658301640092918433248067534136392521347 ((6408618978071972467109041692977377947361419109761187605191204559105169094422546906281089567965658301640092918433248067534136392521347 - 1) / fprod [(2, 1), (263, 1), (23203, 1), (612263, 1), (1927357571, 1), (315379302893, 1), (9555961111223933769131, 1), (80981014755788025181064849660327, 1)]) 2 442 [(2, 1), (263, 1), (23203, 1), (612263, 1), (1927357571, 1), (315379302893, 1), (9555961111223933769131, 1), (80981014755788025181064849660327, 1)] ⟨s8, s751, s752, s753, c756, c758, c764, c768, trivial⟩ (by decide +kernel)

theorem s770 : Nat.Prime 135623 := by norm_num

set_option maxHeartbeats 0 in
theorem c771 : Nat.Prime 1036769 :=
  pock_of 1036769 ((1036769 - 1) / fprod [(2, 5), (179, 1)]) 3 20 [(2, 5), (179, 1)] ⟨s8, s16, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c772 : Nat.Prime 609620173 :=
  pock_of 609620173 ((609620173 - 1) / fprod [(2, 2), (3, 1), (7, 2), (1036769, 1)]) 11 30 [(2, 2), (3, 1), (7, 2), (1036769, 1)] ⟨s8, s9, s21, c771, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c773 : Nat.Prime 10366669 :=
  pock_of 10366669 ((10366669 - 1) / fprod [(2, 2), (3, 2), (13, 1), (17, 1)]) 2 24 [(2, 2), (3, 2), (13, 1), (17, 1)] ⟨s8, s9, s44, s87, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c774 : Nat.Prime 228066719 :=
  pock_of 228066719 ((228066719 - 1) / fprod [(2, 1), (11, 1), (10366669, 1)]) 17 28 [(2, 1), (11, 1), (10366669, 1)] ⟨s8, s1, c773, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c775 : Nat.Prime 4561334381 :=
  pock_of 4561334381 ((4561334381 - 1) / fprod [(2, 2), (5, 1), (228066719, 1)]) 2 33 [(2, 2), (5, 1), (228066719, 1)] ⟨s8, s0, c774, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c776 : Nat.Prime 4600839370630501 :=
  pock_of 4600839370630501 ((4600839370630501 - 1) / fprod [(2, 2), (3, 3), (5, 3), (19, 1), (311, 1)]) 6 53 [(2, 2), (3, 3), (5, 3), (19, 1), (311, 1)] ⟨s8, s9, s0, s24, s154, trivial⟩ (by decide +kernel)

theorem s777 : Nat.Prime 1031 := by norm_num

theorem s778 : Nat.Prime 19891 := by norm_num

set_option maxHeartbeats 0 in
theorem c779 : Nat.Prime 13088760102233118221 :=
  pock_of 13088760102233118221 ((13088760102233118221 - 1) / fprod [(2, 2), (5, 1), (109, 1), (173, 1), (19891, 1)]) 2 64 [(2, 2), (5, 1), (109, 1), (173, 1), (19891, 1)] ⟨s8, s0, s405, s90, s778, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c780 : Nat.Prime 134945116654023448858511 :=
  pock_of 134945116654023448858511 ((134945116654023448858511 - 1) / fprod [(2, 1), (5, 1), (1031, 1), (13088760102233118221, 1)]) 17 77 [(2, 1), (5, 1), (1031, 1), (13088760102233118221, 1)] ⟨s8, s0, s777, c779, trivial⟩ (by decide +kernel)

theorem s781 : Nat.Prime 2591 := by norm_num

theorem s782 : Nat.Prime 2549 := by norm_num

set_option maxHeartbeats 0 in
theorem c783 : Nat.Prime 1254109 :=
  pock_of 1254109 ((1254109 - 1) / fprod [(2, 2), (3, 1), (41, 1), (2549, 1)]) 2 21 [(2, 2), (3, 1), (41, 1), (2549, 1)] ⟨s8, s9, s52, s782, trivial⟩ (by decide +kernel)

theorem s784 : Nat.Prime 6637 := by norm_num

set_option maxHeartbeats 0 in
theorem c785 : Nat.Prime 6460079302794809 :=
  pock_of 6460079302794809 ((6460079302794809 - 1) / fprod [(2, 3), (281, 1), (383, 1), (6637, 1)]) 3 53 [(2, 3), (281, 1), (383, 1), (6637, 1)] ⟨s8, s12, s145, s784, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c786 : Nat.Prime 11594996723897117182677575911271 :=
  pock_of 11594996723897117182677575911271 ((11594996723897117182677575911271 - 1) / fprod [(2, 1), (5, 1), (7, 1), (13, 1), (607, 1), (2591, 1), (1254109, 1), (6460079302794809, 1)]) 11 104 [(2, 1), (5, 1), (7, 1), (13, 1), (607, 1), (2591, 1), (1254109, 1), (6460079302794809, 1)] ⟨s8, s0, s21, s44, s337, s781, c783, c785, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c787 : Nat.Prime 2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186654009 :=
  pock_of 2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186654009 ((2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186654009 - 1) / fprod [(2, 3), (135623, 1), (609620173, 1), (4561334381, 1), (4600839370630501, 1), (134945116654023448858511, 1), (11594996723897117182677575911271, 1)]) 3 450 [(2, 3), (135623, 1), (609620173, 1), (4561334381, 1), (4600839370630501, 1), (134945116654023448858511, 1), (11594996723897117182677575911271, 1)] ⟨s8, s770, c772, c775, c776, c780, c786, trivial⟩ (by decide +kernel)

theorem s788 : Nat.Prime 1621 := by norm_num

set_option maxHeartbeats 0 in
theorem c789 : Nat.Prime 77739919 :=
  pock_of 77739919 ((77739919 - 1) / fprod [(2, 1), (3, 1), (1621, 1)]) 6 27 [(2, 1), (3, 1), (1621, 1)] ⟨s8, s9, s788, trivial⟩ (by decide +kernel)

theorem s790 : Nat.Prime 298099 := by norm_num

set_option maxHeartbeats 0 in
theorem c791 : Nat.Prime 94795483 :=
  pock_of 94795483 ((94795483 - 1) / fprod [(2, 1), (3, 1), (53, 1), (298099, 1)]) 2 27 [(2, 1), (3, 1), (53, 1), (298099, 1)] ⟨s8, s9, s83, s790, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c792 : Nat.Prime 32230464221 :=
  pock_of 32230464221 ((32230464221 - 1) / fprod [(2, 2), (5, 1), (17, 1), (94795483, 1)]) 2 35 [(2, 2), (5, 1), (17, 1), (94795483, 1)] ⟨s8, s0, s87, c791, trivial⟩ (by decide +kernel)

theorem s793 : Nat.Prime 3539 := by norm_num

theorem s794 : Nat.Prime 36821 := by norm_num

set_option maxHeartbeats 0 in
theorem c795 : Nat.Prime 1178273 :=
  pock_of 1178273 ((1178273 - 1) / fprod [(2, 5), (36821, 1)]) 3 21 [(2, 5), (36821, 1)] ⟨s8, s794, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c796 : Nat.Prime 825641813107 :=
  pock_of 825641813107 ((825641813107 - 1) / fprod [(2, 1), (3, 2), (11, 1), (3539, 1), (1178273, 1)]) 3 40 [(2, 1), (3, 2), (11, 1), (3539, 1), (1178273, 1)] ⟨s8, s9, s1, s793, c795, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c797 : Nat.Prime 2085792073 :=
  pock_of 2085792073 ((2085792073 - 1) / fprod [(2, 3), (3, 1), (7, 1), (13, 1), (59, 1)]) 5 31 [(2, 3), (3, 1), (7, 1), (13, 1), (59, 1)] ⟨s8, s9, s21, s44, s147, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c798 : Nat.Prime 3879573255781 :=
  pock_of 3879573255781 ((3879573255781 - 1) / fprod [(2, 2), (3, 1), (5, 1), (31, 1), (2085792073, 1)]) 2 42 [(2, 2), (3, 1), (5, 1), (31, 1), (2085792073, 1)] ⟨s8, s9, s0, s2, c797, trivial⟩ (by decide +kernel)

theorem s799 : Nat.Prime 1759 := by norm_num

set_option maxHeartbeats 0 in
theorem c800 : Nat.Prime 2286701 :=
  pock_of 2286701 ((2286701 - 1) / fprod [(2, 2), (5, 2), (13, 1), (1759, 1)]) 2 22 [(2, 2), (5, 2), (13, 1), (1759, 1)] ⟨s8, s0, s44, s799, trivial⟩ (by decide +kernel)

theorem s801 : Nat.Prime 371957 := by norm_num

theorem s802 : Nat.Prime 421801 := by norm_num

set_option maxHeartbeats 0 in
theorem c803 : Nat.Prime 5061613 :=
  pock_of 5061613 ((5061613 - 1) / fprod [(2, 2), (3, 1), (421801, 1)]) 5 23 [(2, 2), (3, 1), (421801, 1)] ⟨s8, s9, s802, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c804 : Nat.Prime 73469482990940928364918097 :=
  pock_of 73469482990940928364918097 ((73469482990940928364918097 - 1) / fprod [(2, 4), (31, 1), (53, 1), (371957, 1), (5061613, 1)]) 5 86 [(2, 4), (31, 1), (53, 1), (371957, 1), (5061613, 1)] ⟨s8, s2, s83, s801, c803, trivial⟩ (by decide +kernel)

theorem s805 : Nat.Prime 1021 := by norm_num

theorem s806 : Nat.Prime 2687 := by norm_num

theorem s807 : Nat.Prime 3833 := by norm_num

theorem s808 : Nat.Prime 2069 := by norm_num

theorem s809 : Nat.Prime 54949 := by norm_num

set_option maxHeartbeats 0 in
theorem c810 : Nat.Prime 2273789621 :=
  pock_of 2273789621 ((2273789621 - 1) / fprod [(2, 2), (5, 1), (2069, 1), (54949, 1)]) 2 32 [(2, 2), (5, 1), (2069, 1), (54949, 1)] ⟨s8, s0, s808, s809, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c811 : Nat.Prime 7460412888402809 :=
  pock_of 7460412888402809 ((7460412888402809 - 1) / fprod [(2, 3), (107, 1), (3833, 1), (2273789621, 1)]) 3 53 [(2, 3), (107, 1), (3833, 1), (2273789621, 1)] ⟨s8, s134, s807, c810, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c812 : Nat.Prime 1313626493017664897213655649110670807091832277 :=
  pock_of 1313626493017664897213655649110670807091832277 ((1313626493017664897213655649110670807091832277 - 1) / fprod [(2, 2), (3, 1), (167, 1), (1021, 1), (2687, 1), (7460412888402809, 1)]) 2 150 [(2, 2), (3, 1), (167, 1), (1021, 1), (2687, 1), (7460412888402809, 1)] ⟨s8, s9, s100, s805, s806, c811, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c813 : Nat.Prime 77962397738829815144421385358001767812838218089535948108054375210677067678360759279 :=
  pock_of 77962397738829815144421385358001767812838218089535948108054375210677067678360759279 ((77962397738829815144421385358001767812838218089535948108054375210677067678360759279 - 1) / fprod [(2, 1), (3, 1), (7, 1), (13, 1), (647, 1), (2286701, 1), (73469482990940928364918097, 1), (1313626493017664897213655649110670807091832277, 1)]) 7 276 [(2, 1), (3, 1), (7, 1), (13, 1), (647, 1), (2286701, 1), (73469482990940928364918097, 1), (1313626493017664897213655649110670807091832277, 1)] ⟨s8, s9, s21, s44, s59, c800, c804, c812, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c814 : Nat.Prime 23257553506385634886635083803601888385667927417904010098379397563891742890200227302787108881364360271001922374363437737760552087191 :=
  pock_of 23257553506385634886635083803601888385667927417904010098379397563891742890200227302787108881364360271001922374363437737760552087191 ((23257553506385634886635083803601888385667927417904010098379397563891742890200227302787108881364360271001922374363437737760552087191 - 1) / fprod [(2, 1), (3, 2), (5, 1), (7, 1), (59, 1), (77739919, 1), (32230464221, 1), (825641813107, 1), (3879573255781, 1), (77962397738829815144421385358001767812838218089535948108054375210677067678360759279, 1)]) 3 434 [(2, 1), (3, 2), (5, 1), (7, 1), (59, 1), (77739919, 1), (32230464221, 1), (825641813107, 1), (3879573255781, 1), (77962397738829815144421385358001767812838218089535948108054375210677067678360759279, 1)] ⟨s8, s9, s0, s21, s147, c789, c792, c796, c798, c813, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c815 : Nat.Prime 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699659523 :=
  pock_of 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699659523 ((749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699659523 - 1) / fprod [(2, 1), (11, 2), (47, 1), (2833, 1), (23257553506385634886635083803601888385667927417904010098379397563891742890200227302787108881364360271001922374363437737760552087191, 1)]) 2 459 [(2, 1), (11, 2), (47, 1), (2833, 1), (23257553506385634886635083803601888385667927417904010098379397563891742890200227302787108881364360271001922374363437737760552087191, 1)] ⟨s8, s1, s79, s169, c814, trivial⟩ (by decide +kernel)

theorem s816 : Nat.Prime 886097 := by norm_num

set_option maxHeartbeats 0 in
theorem c817 : Nat.Prime 5316583 :=
  pock_of 5316583 ((5316583 - 1) / fprod [(2, 1), (3, 1), (886097, 1)]) 3 23 [(2, 1), (3, 1), (886097, 1)] ⟨s8, s9, s816, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c818 : Nat.Prime 8134371991 :=
  pock_of 8134371991 ((8134371991 - 1) / fprod [(2, 1), (3, 2), (5, 1), (17, 1), (5316583, 1)]) 6 33 [(2, 1), (3, 2), (5, 1), (17, 1), (5316583, 1)] ⟨s8, s9, s0, s87, c817, trivial⟩ (by decide +kernel)

theorem s819 : Nat.Prime 4093 := by norm_num

theorem s820 : Nat.Prime 260009 := by norm_num

set_option maxHeartbeats 0 in
theorem c821 : Nat.Prime 371292853 :=
  pock_of 371292853 ((371292853 - 1) / fprod [(2, 2), (3, 1), (7, 1), (17, 1), (260009, 1)]) 2 29 [(2, 2), (3, 1), (7, 1), (17, 1), (260009, 1)] ⟨s8, s9, s21, s87, s820, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c822 : Nat.Prime 208666583387 :=
  pock_of 208666583387 ((208666583387 - 1) / fprod [(2, 1), (281, 1), (371292853, 1)]) 2 38 [(2, 1), (281, 1), (371292853, 1)] ⟨s8, s12, c821, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c823 : Nat.Prime 2216039115569941 :=
  pock_of 2216039115569941 ((2216039115569941 - 1) / fprod [(2, 2), (3, 2), (5, 1), (59, 1), (208666583387, 1)]) 6 51 [(2, 2), (3, 2), (5, 1), (59, 1), (208666583387, 1)] ⟨s8, s9, s0, s147, c822, trivial⟩ (by decide +kernel)

theorem s824 : Nat.Prime 449 := by norm_num

theorem s825 : Nat.Prime 1549 := by norm_num

theorem s826 : Nat.Prime 4909 := by norm_num

theorem s827 : Nat.Prime 14071 := by norm_num

set_option maxHeartbeats 0 in
theorem c828 : Nat.Prime 39004813 :=
  pock_of 39004813 ((39004813 - 1) / fprod [(2, 2), (3, 2), (7, 1), (11, 1), (14071, 1)]) 15 26 [(2, 2), (3, 2), (7, 1), (11, 1), (14071, 1)] ⟨s8, s9, s21, s1, s827, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c829 : Nat.Prime 10339629858919 :=
  pock_of 10339629858919 ((10339629858919 - 1) / fprod [(2, 1), (3, 3), (4909, 1), (39004813, 1)]) 3 44 [(2, 1), (3, 3), (4909, 1), (39004813, 1)] ⟨s8, s9, s826, c828, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c830 : Nat.Prime 14382445813016046839 :=
  pock_of 14382445813016046839 ((14382445813016046839 - 1) / fprod [(2, 1), (449, 1), (1549, 1), (10339629858919, 1)]) 13 64 [(2, 1), (449, 1), (1549, 1), (10339629858919, 1)] ⟨s8, s824, s825, c829, trivial⟩ (by decide +kernel)

theorem s831 : Nat.Prime 114883 := by norm_num

set_option maxHeartbeats 0 in
theorem c832 : Nat.Prime 1883993 :=
  pock_of 1883993 ((1883993 - 1) / fprod [(2, 3), (11, 1), (79, 1)]) 3 21 [(2, 3), (11, 1), (79, 1)] ⟨s8, s1, s3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c833 : Nat.Prime 1085179969 :=
  pock_of 1085179969 ((1085179969 - 1) / fprod [(2, 6), (3, 2), (1883993, 1)]) 7 31 [(2, 6), (3, 2), (1883993, 1)] ⟨s8, s9, c832, trivial⟩ (by decide +kernel)

theorem s834 : Nat.Prime 242911 := by norm_num

theorem s835 : Nat.Prime 439 := by norm_num

set_option maxHeartbeats 0 in
theorem c836 : Nat.Prime 56757433 :=
  pock_of 56757433 ((56757433 - 1) / fprod [(2, 3), (3, 1), (439, 1)]) 5 26 [(2, 3), (3, 1), (439, 1)] ⟨s8, s9, s835, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c837 : Nat.Prime 137870048074631 :=
  pock_of 137870048074631 ((137870048074631 - 1) / fprod [(2, 1), (5, 1), (242911, 1), (56757433, 1)]) 11 47 [(2, 1), (5, 1), (242911, 1), (56757433, 1)] ⟨s8, s0, s834, c836, trivial⟩ (by decide +kernel)

theorem s838 : Nat.Prime 1151 := by norm_num

theorem s839 : Nat.Prime 6983 := by norm_num

theorem s840 : Nat.Prime 576161 := by norm_num

set_option maxHeartbeats 0 in
theorem c841 : Nat.Prime 19592226301 :=
  pock_of 19592226301 ((19592226301 - 1) / fprod [(2, 2), (3, 1), (5, 2), (17, 1), (31, 1)]) 2 35 [(2, 2), (3, 1), (5, 2), (17, 1), (31, 1)] ⟨s8, s9, s0, s87, s2, trivial⟩ (by decide +kernel)

theorem s842 : Nat.Prime 991 := by norm_num

set_option maxHeartbeats 0 in
theorem c843 : Nat.Prime 82664090942743 :=
  pock_of 82664090942743 ((82664090942743 - 1) / fprod [(2, 1), (3, 2), (23, 2), (109, 1), (991, 1)]) 3 47 [(2, 1), (3, 2), (23, 2), (109, 1), (991, 1)] ⟨s8, s9, s41, s405, s842, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c844 : Nat.Prime 16569143234893581018456776982590855353106242071036335323 :=
  pock_of 16569143234893581018456776982590855353106242071036335323 ((16569143234893581018456776982590855353106242071036335323 - 1) / fprod [(2, 1), (3, 2), (1151, 1), (6983, 1), (576161, 1), (19592226301, 1), (82664090942743, 1)]) 2 184 [(2, 1), (3, 2), (1151, 1), (6983, 1), (576161, 1), (19592226301, 1), (82664090942743, 1)] ⟨s8, s9, s838, s839, s840, c841, c843, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c845 : Nat.Prime 49579454445946627618063826292973624479545915286663031701054576660471096822495941 :=
  pock_of 49579454445946627618063826292973624479545915286663031701054576660471096822495941 ((49579454445946627618063826292973624479545915286663031701054576660471096822495941 - 1) / fprod [(2, 2), (5, 1), (1085179969, 1), (137870048074631, 1), (16569143234893581018456776982590855353106242071036335323, 1)]) 3 265 [(2, 2), (5, 1), (1085179969, 1), (137870048074631, 1), (16569143234893581018456776982590855353106242071036335323, 1)] ⟨s8, s0, c833, c837, c844, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c846 : Nat.Prime 3907343815067988884563174217426762586143399942712108422645805510312642097153537616273459 :=
  pock_of 3907343815067988884563174217426762586143399942712108422645805510312642097153537616273459 ((3907343815067988884563174217426762586143399942712108422645805510312642097153537616273459 - 1) / fprod [(2, 1), (7, 3), (114883, 1), (49579454445946627618063826292973624479545915286663031701054576660471096822495941, 1)]) 2 291 [(2, 1), (7, 3), (114883, 1), (49579454445946627618063826292973624479545915286663031701054576660471096822495941, 1)] ⟨s8, s21, s831, c845, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c847 : Nat.Prime 1607663787269430013995601735327274131822326253246529622349585636303626107967261613171828154551195669134024843247694872499663982203 :=
  pock_of 1607663787269430013995601735327274131822326253246529622349585636303626107967261613171828154551195669134024843247694872499663982203 ((1607663787269430013995601735327274131822326253246529622349585636303626107967261613171828154551195669134024843247694872499663982203 - 1) / fprod [(2, 1), (19, 1), (83, 1), (4093, 1), (2216039115569941, 1), (14382445813016046839, 1), (3907343815067988884563174217426762586143399942712108422645805510312642097153537616273459, 1)]) 2 430 [(2, 1), (19, 1), (83, 1), (4093, 1), (2216039115569941, 1), (14382445813016046839, 1), (3907343815067988884563174217426762586143399942712108422645805510312642097153537616273459, 1)] ⟨s8, s24, s489, s819, c823, c830, c846, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c848 : Nat.Prime 261546705642188677527611215060743478325487449257450867559845540208082579687704696223087912212929304531286298200244292923511657074872113523461 :=
  pock_of 261546705642188677527611215060743478325487449257450867559845540208082579687704696223087912212929304531286298200244292923511657074872113523461 ((261546705642188677527611215060743478325487449257450867559845540208082579687704696223087912212929304531286298200244292923511657074872113523461 - 1) / fprod [(2, 2), (5, 1), (8134371991, 1), (1607663787269430013995601735327274131822326253246529622349585636303626107967261613171828154551195669134024843247694872499663982203, 1)]) 2 467 [(2, 2), (5, 1), (8134371991, 1), (1607663787269430013995601735327274131822326253246529622349585636303626107967261613171828154551195669134024843247694872499663982203, 1)] ⟨s8, s0, c818, c847, trivial⟩ (by decide +kernel)

theorem s849 : Nat.Prime 2753 := by norm_num

theorem s850 : Nat.Prime 3121 := by norm_num

theorem s851 : Nat.Prime 14851 := by norm_num

theorem s852 : Nat.Prime 519797 := by norm_num

theorem s853 : Nat.Prime 300109 := by norm_num

set_option maxHeartbeats 0 in
theorem c854 : Nat.Prime 9348395351 :=
  pock_of 9348395351 ((9348395351 - 1) / fprod [(2, 1), (5, 2), (7, 1), (89, 1), (300109, 1)]) 7 34 [(2, 1), (5, 2), (7, 1), (89, 1), (300109, 1)] ⟨s8, s0, s21, s182, s853, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c855 : Nat.Prime 18696790703 :=
  pock_of 18696790703 ((18696790703 - 1) / fprod [(2, 1), (9348395351, 1)]) 5 35 [(2, 1), (9348395351, 1)] ⟨s8, c854, trivial⟩ (by decide +kernel)

theorem s856 : Nat.Prime 719 := by norm_num

theorem s857 : Nat.Prime 5107 := by norm_num

set_option maxHeartbeats 0 in
theorem c858 : Nat.Prime 7190657 :=
  pock_of 7190657 ((7190657 - 1) / fprod [(2, 7), (11, 1), (5107, 1)]) 3 23 [(2, 7), (11, 1), (5107, 1)] ⟨s8, s1, s857, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c859 : Nat.Prime 345151537 :=
  pock_of 345151537 ((345151537 - 1) / fprod [(2, 4), (3, 1), (7190657, 1)]) 7 29 [(2, 4), (3, 1), (7190657, 1)] ⟨s8, s9, c858, trivial⟩ (by decide +kernel)

theorem s860 : Nat.Prime 8821 := by norm_num

set_option maxHeartbeats 0 in
theorem c861 : Nat.Prime 21197389 :=
  pock_of 21197389 ((21197389 - 1) / fprod [(2, 2), (3, 1), (19, 1), (239, 1)]) 6 25 [(2, 2), (3, 1), (19, 1), (239, 1)] ⟨s8, s9, s24, s487, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c862 : Nat.Prime 159308807450389 :=
  pock_of 159308807450389 ((159308807450389 - 1) / fprod [(2, 2), (3, 1), (71, 1), (8821, 1), (21197389, 1)]) 10 48 [(2, 2), (3, 1), (71, 1), (8821, 1), (21197389, 1)] ⟨s8, s9, s15, s860, c861, trivial⟩ (by decide +kernel)

theorem s863 : Nat.Prime 155083 := by norm_num

theorem s864 : Nat.Prime 435647 := by norm_num

set_option maxHeartbeats 0 in
theorem c865 : Nat.Prime 5345388691 :=
  pock_of 5345388691 ((5345388691 - 1) / fprod [(2, 1), (3, 1), (5, 1), (409, 1), (435647, 1)]) 3 33 [(2, 1), (3, 1), (5, 1), (409, 1), (435647, 1)] ⟨s8, s9, s0, s457, s864, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c866 : Nat.Prime 3315915657465413 :=
  pock_of 3315915657465413 ((3315915657465413 - 1) / fprod [(2, 2), (155083, 1), (5345388691, 1)]) 2 52 [(2, 2), (155083, 1), (5345388691, 1)] ⟨s8, s863, c865, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c867 : Nat.Prime 6233921436034976441 :=
  pock_of 6233921436034976441 ((6233921436034976441 - 1) / fprod [(2, 3), (5, 1), (47, 1), (3315915657465413, 1)]) 6 63 [(2, 3), (5, 1), (47, 1), (3315915657465413, 1)] ⟨s8, s0, s79, c866, trivial⟩ (by decide +kernel)

theorem s868 : Nat.Prime 6869 := by norm_num

theorem s869 : Nat.Prime 316753 := by norm_num

theorem s870 : Nat.Prime 337 := by norm_num

set_option maxHeartbeats 0 in
theorem c871 : Nat.Prime 283492590449 :=
  pock_of 283492590449 ((283492590449 - 1) / fprod [(2, 4), (37, 1), (337, 1), (607, 1)]) 3 39 [(2, 4), (37, 1), (337, 1), (607, 1)] ⟨s8, s82, s870, s337, trivial⟩ (by decide +kernel)

theorem s872 : Nat.Prime 223 := by norm_num

theorem s873 : Nat.Prime 229 := by norm_num

theorem s874 : Nat.Prime 4759 := by norm_num

set_option maxHeartbeats 0 in
theorem c875 : Nat.Prime 2942227 :=
  pock_of 2942227 ((2942227 - 1) / fprod [(2, 1), (3, 2), (7, 1), (19, 1)]) 7 22 [(2, 1), (3, 2), (7, 1), (19, 1)] ⟨s8, s9, s21, s24, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c876 : Nat.Prime 39760598094511722932099432554578153791 :=
  pock_of 39760598094511722932099432554578153791 ((39760598094511722932099432554578153791 - 1) / fprod [(2, 1), (5, 1), (7, 2), (71, 1), (101, 1), (223, 1), (229, 1), (4759, 1), (2942227, 1)]) 11 125 [(2, 1), (5, 1), (7, 2), (71, 1), (101, 1), (223, 1), (229, 1), (4759, 1), (2942227, 1)] ⟨s8, s0, s21, s15, s32, s872, s873, s874, c875, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c877 : Nat.Prime 7259397628367934028708815648473873295332137382527595907089849 :=
  pock_of 7259397628367934028708815648473873295332137382527595907089849 ((7259397628367934028708815648473873295332137382527595907089849 - 1) / fprod [(2, 3), (37, 1), (6869, 1), (316753, 1), (283492590449, 1), (39760598094511722932099432554578153791, 1)]) 3 203 [(2, 3), (37, 1), (6869, 1), (316753, 1), (283492590449, 1), (39760598094511722932099432554578153791, 1)] ⟨s8, s82, s868, s869, c871, c876, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c878 : Nat.Prime 1352577610317425490019094894115172300084877158573838196849552914902789284512352269335396985371695656197300669 :=
  pock_of 1352577610317425490019094894115172300084877158573838196849552914902789284512352269335396985371695656197300669 ((1352577610317425490019094894115172300084877158573838196849552914902789284512352269335396985371695656197300669 - 1) / fprod [(2, 2), (3, 3), (7, 1), (719, 1), (345151537, 1), (159308807450389, 1), (6233921436034976441, 1), (7259397628367934028708815648473873295332137382527595907089849, 1)]) 2 360 [(2, 2), (3, 3), (7, 1), (719, 1), (345151537, 1), (159308807450389, 1), (6233921436034976441, 1), (7259397628367934028708815648473873295332137382527595907089849, 1)] ⟨s8, s9, s21, s856, c859, c862, c867, c877, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c879 : Nat.Prime 92325987091692603167246758916442447848897069587880156248625475693453150629759757766750033011164044499544063264686235401999614947429856005781801 :=
  pock_of 92325987091692603167246758916442447848897069587880156248625475693453150629759757766750033011164044499544063264686235401999614947429856005781801 ((92325987091692603167246758916442447848897069587880156248625475693453150629759757766750033011164044499544063264686235401999614947429856005781801 - 1) / fprod [(2, 3), (3, 1), (5, 2), (199, 1), (461, 1), (2753, 1), (3121, 1), (14851, 1), (519797, 1), (18696790703, 1), (1352577610317425490019094894115172300084877158573838196849552914902789284512352269335396985371695656197300669, 1)]) 11 475 [(2, 3), (3, 1), (5, 2), (199, 1), (461, 1), (2753, 1), (3121, 1), (14851, 1), (519797, 1), (18696790703, 1), (1352577610317425490019094894115172300084877158573838196849552914902789284512352269335396985371695656197300669, 1)] ⟨s8, s9, s0, s391, s491, s849, s850, s851, s852, c855, c878, trivial⟩ (by decide +kernel)

theorem s880 : Nat.Prime 58897 := by norm_num

set_option maxHeartbeats 0 in
theorem c881 : Nat.Prime 5933437 :=
  pock_of 5933437 ((5933437 - 1) / fprod [(2, 2), (3, 1), (383, 1)]) 6 23 [(2, 2), (3, 1), (383, 1)] ⟨s8, s9, s145, trivial⟩ (by decide +kernel)

theorem s882 : Nat.Prime 32993 := by norm_num

theorem s883 : Nat.Prime 88427 := by norm_num

set_option maxHeartbeats 0 in
theorem c884 : Nat.Prime 251905061 :=
  pock_of 251905061 ((251905061 - 1) / fprod [(2, 2), (5, 1), (11, 3)]) 3 28 [(2, 2), (5, 1), (11, 3)] ⟨s8, s0, s1, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c885 : Nat.Prime 222752088290471 :=
  pock_of 222752088290471 ((222752088290471 - 1) / fprod [(2, 1), (5, 1), (88427, 1), (251905061, 1)]) 11 48 [(2, 1), (5, 1), (88427, 1), (251905061, 1)] ⟨s8, s0, s883, c884, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c886 : Nat.Prime 79299743431407677 :=
  pock_of 79299743431407677 ((79299743431407677 - 1) / fprod [(2, 2), (89, 1), (222752088290471, 1)]) 2 57 [(2, 2), (89, 1), (222752088290471, 1)] ⟨s8, s182, c885, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c887 : Nat.Prime 73257420180908137643309 :=
  pock_of 73257420180908137643309 ((73257420180908137643309 - 1) / fprod [(2, 2), (7, 1), (32993, 1), (79299743431407677, 1)]) 3 76 [(2, 2), (7, 1), (32993, 1), (79299743431407677, 1)] ⟨s8, s21, s882, c886, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c888 : Nat.Prime 1318633563256346477579563 :=
  pock_of 1318633563256346477579563 ((1318633563256346477579563 - 1) / fprod [(2, 1), (3, 2), (73257420180908137643309, 1)]) 3 81 [(2, 1), (3, 2), (73257420180908137643309, 1)] ⟨s8, s9, c887, trivial⟩ (by decide +kernel)

theorem s889 : Nat.Prime 114613 := by norm_num

set_option maxHeartbeats 0 in
theorem c890 : Nat.Prime 1616043301 :=
  pock_of 1616043301 ((1616043301 - 1) / fprod [(2, 2), (3, 1), (5, 2), (47, 1), (114613, 1)]) 10 31 [(2, 2), (3, 1), (5, 2), (47, 1), (114613, 1)] ⟨s8, s9, s0, s79, s889, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c891 : Nat.Prime 496861685562800338787983267 :=
  pock_of 496861685562800338787983267 ((496861685562800338787983267 - 1) / fprod [(2, 1), (3, 3), (2203, 1), (1616043301, 1)]) 2 89 [(2, 1), (3, 3), (2203, 1), (1616043301, 1)] ⟨s8, s9, s606, c890, trivial⟩ (by decide +kernel)

theorem s892 : Nat.Prime 4229 := by norm_num

theorem s893 : Nat.Prime 1607 := by norm_num

set_option maxHeartbeats 0 in
theorem c894 : Nat.Prime 23623136494616883941 :=
  pock_of 23623136494616883941 ((23623136494616883941 - 1) / fprod [(2, 2), (5, 1), (73, 1), (103, 1), (311, 1), (1607, 1)]) 3 65 [(2, 2), (5, 1), (73, 1), (103, 1), (311, 1), (1607, 1)] ⟨s8, s0, s88, s18, s154, s893, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c895 : Nat.Prime 37148779347349 :=
  pock_of 37148779347349 ((37148779347349 - 1) / fprod [(2, 2), (3, 1), (67, 2), (157, 1)]) 6 46 [(2, 2), (3, 1), (67, 2), (157, 1)] ⟨s8, s9, s302, s53, trivial⟩ (by decide +kernel)

theorem s896 : Nat.Prime 563 := by norm_num

set_option maxHeartbeats 0 in
theorem c897 : Nat.Prime 25519861091663 :=
  pock_of 25519861091663 ((25519861091663 - 1) / fprod [(2, 1), (7, 1), (41, 1), (179, 1), (563, 1)]) 5 45 [(2, 1), (7, 1), (41, 1), (179, 1), (563, 1)] ⟨s8, s21, s52, s16, s896, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c898 : Nat.Prime 51039722183327 :=
  pock_of 51039722183327 ((51039722183327 - 1) / fprod [(2, 1), (25519861091663, 1)]) 5 46 [(2, 1), (25519861091663, 1)] ⟨s8, c897, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c899 : Nat.Prime 719375355172189160109195594418379728177864242483600589 :=
  pock_of 719375355172189160109195594418379728177864242483600589 ((719375355172189160109195594418379728177864242483600589 - 1) / fprod [(2, 2), (3, 1), (37148779347349, 1), (51039722183327, 1)]) 14 179 [(2, 2), (3, 1), (37148779347349, 1), (51039722183327, 1)] ⟨s8, s9, c895, c898, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c900 : Nat.Prime 548346830837699295395289599598856877540048518613809609282998155381917195686620231 :=
  pock_of 548346830837699295395289599598856877540048518613809609282998155381917195686620231 ((548346830837699295395289599598856877540048518613809609282998155381917195686620231 - 1) / fprod [(2, 1), (5, 1), (7, 1), (109, 1), (4229, 1), (23623136494616883941, 1), (719375355172189160109195594418379728177864242483600589, 1)]) 7 269 [(2, 1), (5, 1), (7, 1), (109, 1), (4229, 1), (23623136494616883941, 1), (719375355172189160109195594418379728177864242483600589, 1)] ⟨s8, s0, s21, s405, s892, c894, c899, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c901 : Nat.Prime 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017953497 :=
  pock_of 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017953497 ((33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017953497 - 1) / fprod [(2, 3), (3, 1), (11, 1), (58897, 1), (5933437, 1), (1318633563256346477579563, 1), (496861685562800338787983267, 1), (548346830837699295395289599598856877540048518613809609282998155381917195686620231, 1)]) 5 484 [(2, 3), (3, 1), (11, 1), (58897, 1), (5933437, 1), (1318633563256346477579563, 1), (496861685562800338787983267, 1), (548346830837699295395289599598856877540048518613809609282998155381917195686620231, 1)] ⟨s8, s9, s1, s880, c881, c888, c891, c900, trivial⟩ (by decide +kernel)

theorem s902 : Nat.Prime 1451 := by norm_num

theorem s903 : Nat.Prime 9007 := by norm_num

set_option maxHeartbeats 0 in
theorem c904 : Nat.Prime 4845767 :=
  pock_of 4845767 ((4845767 - 1) / fprod [(2, 1), (269, 1), (9007, 1)]) 5 23 [(2, 1), (269, 1), (9007, 1)] ⟨s8, s659, s903, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c905 : Nat.Prime 51620208109 :=
  pock_of 51620208109 ((51620208109 - 1) / fprod [(2, 2), (3, 1), (7, 1), (43, 1), (1433, 1)]) 10 36 [(2, 2), (3, 1), (7, 1), (43, 1), (1433, 1)] ⟨s8, s9, s21, s33, s710, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c906 : Nat.Prime 28081393211297 :=
  pock_of 28081393211297 ((28081393211297 - 1) / fprod [(2, 5), (17, 1), (51620208109, 1)]) 3 45 [(2, 5), (17, 1), (51620208109, 1)] ⟨s8, s87, c905, trivial⟩ (by decide +kernel)

theorem s907 : Nat.Prime 3119 := by norm_num

set_option maxHeartbeats 0 in
theorem c908 : Nat.Prime 7898565664981811 :=
  pock_of 7898565664981811 ((7898565664981811 - 1) / fprod [(2, 1), (5, 1), (7, 2), (13, 1), (23, 1), (3119, 1)]) 7 53 [(2, 1), (5, 1), (7, 2), (13, 1), (23, 1), (3119, 1)] ⟨s8, s0, s21, s44, s41, s907, trivial⟩ (by decide +kernel)

theorem s909 : Nat.Prime 219277 := by norm_num

set_option maxHeartbeats 0 in
theorem c910 : Nat.Prime 14606051 :=
  pock_of 14606051 ((14606051 - 1) / fprod [(2, 1), (5, 2), (293, 1)]) 2 24 [(2, 1), (5, 2), (293, 1)] ⟨s8, s0, s289, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c911 : Nat.Prime 26995181209302462278686441 :=
  pock_of 26995181209302462278686441 ((26995181209302462278686441 - 1) / fprod [(2, 3), (3, 1), (5, 1), (219277, 1), (14606051, 1)]) 21 85 [(2, 3), (3, 1), (5, 1), (219277, 1), (14606051, 1)] ⟨s8, s9, s0, s909, c910, trivial⟩ (by decide +kernel)

theorem s912 : Nat.Prime 11273 := by norm_num

set_option maxHeartbeats 0 in
theorem c913 : Nat.Prime 1030069 :=
  pock_of 1030069 ((1030069 - 1) / fprod [(2, 2), (3, 2), (13, 1), (31, 1)]) 2 20 [(2, 2), (3, 2), (13, 1), (31, 1)] ⟨s8, s9, s44, s2, trivial⟩ (by decide +kernel)

theorem s914 : Nat.Prime 617 := by norm_num

theorem s915 : Nat.Prime 16963 := by norm_num

set_option maxHeartbeats 0 in
theorem c916 : Nat.Prime 2917637 :=
  pock_of 2917637 ((2917637 - 1) / fprod [(2, 2), (43, 1), (16963, 1)]) 2 22 [(2, 2), (43, 1), (16963, 1)] ⟨s8, s33, s915, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c917 : Nat.Prime 3312334933361 :=
  pock_of 3312334933361 ((3312334933361 - 1) / fprod [(2, 4), (5, 1), (23, 1), (617, 1), (2917637, 1)]) 7 42 [(2, 4), (5, 1), (23, 1), (617, 1), (2917637, 1)] ⟨s8, s0, s41, s914, c916, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c918 : Nat.Prime 39748019200333 :=
  pock_of 39748019200333 ((39748019200333 - 1) / fprod [(2, 2), (3, 1), (3312334933361, 1)]) 2 46 [(2, 2), (3, 1), (3312334933361, 1)] ⟨s8, s9, c917, trivial⟩ (by decide +kernel)

theorem s919 : Nat.Prime 1171 := by norm_num

set_option maxHeartbeats 0 in
theorem c920 : Nat.Prime 90541721 :=
  pock_of 90541721 ((90541721 - 1) / fprod [(2, 3), (5, 1), (1171, 1)]) 6 27 [(2, 3), (5, 1), (1171, 1)] ⟨s8, s0, s919, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c921 : Nat.Prime 543250327 :=
  pock_of 543250327 ((543250327 - 1) / fprod [(2, 1), (3, 1), (90541721, 1)]) 5 30 [(2, 1), (3, 1), (90541721, 1)] ⟨s8, s9, c920, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c922 : Nat.Prime 2173001309 :=
  pock_of 2173001309 ((2173001309 - 1) / fprod [(2, 2), (543250327, 1)]) 2 32 [(2, 2), (543250327, 1)] ⟨s8, c921, trivial⟩ (by decide +kernel)

theorem s923 : Nat.Prime 178571 := by norm_num

set_option maxHeartbeats 0 in
theorem c924 : Nat.Prime 19953443381084881859 :=
  pock_of 19953443381084881859 ((19953443381084881859 - 1) / fprod [(2, 1), (101, 1), (439, 1), (178571, 1)]) 2 65 [(2, 1), (101, 1), (439, 1), (178571, 1)] ⟨s8, s32, s835, s923, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c925 : Nat.Prime 99164890232096562746719560425599353725668766355877 :=
  pock_of 99164890232096562746719560425599353725668766355877 ((99164890232096562746719560425599353725668766355877 - 1) / fprod [(2, 2), (3, 1), (2173001309, 1), (19953443381084881859, 1)]) 5 167 [(2, 2), (3, 1), (2173001309, 1), (19953443381084881859, 1)] ⟨s8, s9, c922, c924, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c926 : Nat.Prime 445888626933249755263704030431722837306370247296534368331230583102852164077727027 :=
  pock_of 445888626933249755263704030431722837306370247296534368331230583102852164077727027 ((445888626933249755263704030431722837306370247296534368331230583102852164077727027 - 1) / fprod [(2, 1), (3, 3), (223, 1), (809, 1), (11273, 1), (1030069, 1), (39748019200333, 1), (99164890232096562746719560425599353725668766355877, 1)]) 2 268 [(2, 1), (3, 3), (223, 1), (809, 1), (11273, 1), (1030069, 1), (39748019200333, 1), (99164890232096562746719560425599353725668766355877, 1)] ⟨s8, s9, s872, s123, s912, c913, c918, c925, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c927 : Nat.Prime 8025995284798495594746672547771011071514664451337618629962150495851338953399086487 :=
  pock_of 8025995284798495594746672547771011071514664451337618629962150495851338953399086487 ((8025995284798495594746672547771011071514664451337618629962150495851338953399086487 - 1) / fprod [(2, 1), (3, 2), (445888626933249755263704030431722837306370247296534368331230583102852164077727027, 1)]) 3 273 [(2, 1), (3, 2), (445888626933249755263704030431722837306370247296534368331230583102852164077727027, 1)] ⟨s8, s9, c926, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c928 : Nat.Prime 12164225777291775545094262227518041831435735609411974226225152299039532954922737365042617099319896354948428967312205572919655268168725818308532804869 :=
  pock_of 12164225777291775545094262227518041831435735609411974226225152299039532954922737365042617099319896354948428967312205572919655268168725818308532804869 ((12164225777291775545094262227518041831435735609411974226225152299039532954922737365042617099319896354948428967312205572919655268168725818308532804869 - 1) / fprod [(2, 2), (3, 2), (1451, 1), (4845767, 1), (28081393211297, 1), (7898565664981811, 1), (26995181209302462278686441, 1), (8025995284798495594746672547771011071514664451337618629962150495851338953399086487, 1)]) 2 492 [(2, 2), (3, 2), (1451, 1), (4845767, 1), (28081393211297, 1), (7898565664981811, 1), (26995181209302462278686441, 1), (8025995284798495594746672547771011071514664451337618629962150495851338953399086487, 1)] ⟨s8, s9, s902, c904, c906, c908, c911, c927, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c929 : Nat.Prime 1122181 :=
  pock_of 1122181 ((1122181 - 1) / fprod [(2, 2), (3, 1), (5, 1), (59, 1)]) 2 21 [(2, 2), (3, 1), (5, 1), (59, 1)] ⟨s8, s9, s0, s147, trivial⟩ (by decide +kernel)

theorem s930 : Nat.Prime 300977 := by norm_num

set_option maxHeartbeats 0 in
theorem c931 : Nat.Prime 1805863 :=
  pock_of 1805863 ((1805863 - 1) / fprod [(2, 1), (3, 1), (300977, 1)]) 3 21 [(2, 1), (3, 1), (300977, 1)] ⟨s8, s9, s930, trivial⟩ (by decide +kernel)

theorem s932 : Nat.Prime 11971 := by norm_num

set_option maxHeartbeats 0 in
theorem c933 : Nat.Prime 83704919069 :=
  pock_of 83704919069 ((83704919069 - 1) / fprod [(2, 2), (61, 1), (11971, 1)]) 2 37 [(2, 2), (61, 1), (11971, 1)] ⟨s8, s234, s932, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c934 : Nat.Prime 2756569 :=
  pock_of 2756569 ((2756569 - 1) / fprod [(2, 3), (3, 1), (331, 1)]) 22 22 [(2, 3), (3, 1), (331, 1)] ⟨s8, s9, s4, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c935 : Nat.Prime 11026277 :=
  pock_of 11026277 ((11026277 - 1) / fprod [(2, 2), (2756569, 1)]) 2 24 [(2, 2), (2756569, 1)] ⟨s8, c934, trivial⟩ (by decide +kernel)

theorem s936 : Nat.Prime 2551 := by norm_num

set_option maxHeartbeats 0 in
theorem c937 : Nat.Prime 14985706562369 :=
  pock_of 14985706562369 ((14985706562369 - 1) / fprod [(2, 6), (43, 1), (2551, 1)]) 3 44 [(2, 6), (43, 1), (2551, 1)] ⟨s8, s33, s936, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c938 : Nat.Prime 1982838619168780442557 :=
  pock_of 1982838619168780442557 ((1982838619168780442557 - 1) / fprod [(2, 2), (3, 1), (11026277, 1), (14985706562369, 1)]) 13 71 [(2, 2), (3, 1), (11026277, 1), (14985706562369, 1)] ⟨s8, s9, c935, c937, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c939 : Nat.Prime 552856933 :=
  pock_of 552856933 ((552856933 - 1) / fprod [(2, 2), (3, 2), (17, 1), (67, 1)]) 6 30 [(2, 2), (3, 2), (17, 1), (67, 1)] ⟨s8, s9, s87, s302, trivial⟩ (by decide +kernel)

theorem s940 : Nat.Prime 1597 := by norm_num

set_option maxHeartbeats 0 in
theorem c941 : Nat.Prime 6906286993 :=
  pock_of 6906286993 ((6906286993 - 1) / fprod [(2, 4), (3, 1), (11, 2), (17, 1)]) 5 33 [(2, 4), (3, 1), (11, 2), (17, 1)] ⟨s8, s9, s1, s87, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c942 : Nat.Prime 310893415276889 :=
  pock_of 310893415276889 ((310893415276889 - 1) / fprod [(2, 3), (17, 1), (331, 1), (6906286993, 1)]) 3 49 [(2, 3), (17, 1), (331, 1), (6906286993, 1)] ⟨s8, s87, s4, c941, trivial⟩ (by decide +kernel)

theorem s943 : Nat.Prime 112403 := by norm_num

set_option maxHeartbeats 0 in
theorem c944 : Nat.Prime 3596897 :=
  pock_of 3596897 ((3596897 - 1) / fprod [(2, 5), (112403, 1)]) 3 22 [(2, 5), (112403, 1)] ⟨s8, s943, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c945 : Nat.Prime 93519323 :=
  pock_of 93519323 ((93519323 - 1) / fprod [(2, 1), (13, 1), (3596897, 1)]) 2 27 [(2, 1), (13, 1), (3596897, 1)] ⟨s8, s44, c944, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c946 : Nat.Prime 187038647 :=
  pock_of 187038647 ((187038647 - 1) / fprod [(2, 1), (93519323, 1)]) 5 28 [(2, 1), (93519323, 1)] ⟨s8, c945, trivial⟩ (by decide +kernel)

theorem s947 : Nat.Prime 563777 := by norm_num

set_option maxHeartbeats 0 in
theorem c948 : Nat.Prime 3382663 :=
  pock_of 3382663 ((3382663 - 1) / fprod [(2, 1), (3, 1), (563777, 1)]) 6 22 [(2, 1), (3, 1), (563777, 1)] ⟨s8, s9, s947, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c949 : Nat.Prime 126748382611 :=
  pock_of 126748382611 ((126748382611 - 1) / fprod [(2, 1), (3, 1), (5, 1), (1249, 1), (3382663, 1)]) 7 37 [(2, 1), (3, 1), (5, 1), (1249, 1), (3382663, 1)] ⟨s8, s9, s0, s470, c948, trivial⟩ (by decide +kernel)

theorem s950 : Nat.Prime 37201 := by norm_num

set_option maxHeartbeats 0 in
theorem c951 : Nat.Prime 347952287011780747 :=
  pock_of 347952287011780747 ((347952287011780747 - 1) / fprod [(2, 1), (3, 2), (19, 1), (137, 1), (157, 1), (37201, 1)]) 2 59 [(2, 1), (3, 2), (19, 1), (137, 1), (157, 1), (37201, 1)] ⟨s8, s9, s24, s122, s53, s950, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c952 : Nat.Prime 215034513373280501647 :=
  pock_of 215034513373280501647 ((215034513373280501647 - 1) / fprod [(2, 1), (3, 1), (103, 1), (347952287011780747, 1)]) 6 68 [(2, 1), (3, 1), (103, 1), (347952287011780747, 1)] ⟨s8, s9, s18, c951, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c953 : Nat.Prime 31747243632037917045274592704891678072928776014011065142366597033 :=
  pock_of 31747243632037917045274592704891678072928776014011065142366597033 ((31747243632037917045274592704891678072928776014011065142366597033 - 1) / fprod [(2, 3), (187038647, 1), (126748382611, 1), (215034513373280501647, 1)]) 3 215 [(2, 3), (187038647, 1), (126748382611, 1), (215034513373280501647, 1)] ⟨s8, c946, c949, c952, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c954 : Nat.Prime 588126831869543828186727853097923111108921277280684493576281908162043677996269320587969 :=
  pock_of 588126831869543828186727853097923111108921277280684493576281908162043677996269320587969 ((588126831869543828186727853097923111108921277280684493576281908162043677996269320587969 - 1) / fprod [(2, 6), (11, 1), (53, 1), (1597, 1), (310893415276889, 1), (31747243632037917045274592704891678072928776014011065142366597033, 1)]) 3 289 [(2, 6), (11, 1), (53, 1), (1597, 1), (310893415276889, 1), (31747243632037917045274592704891678072928776014011065142366597033, 1)] ⟨s8, s1, s83, s940, c942, c953, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c955 : Nat.Prime 16080563836977067350281512959403413703940125563408475423362699932966598243773995763516248399 :=
  pock_of 16080563836977067350281512959403413703940125563408475423362699932966598243773995763516248399 ((16080563836977067350281512959403413703940125563408475423362699932966598243773995763516248399 - 1) / fprod [(2, 1), (3, 2), (7, 2), (31, 1), (588126831869543828186727853097923111108921277280684493576281908162043677996269320587969, 1)]) 3 303 [(2, 1), (3, 2), (7, 2), (31, 1), (588126831869543828186727853097923111108921277280684493576281908162043677996269320587969, 1)] ⟨s8, s9, s21, s2, c954, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c956 : Nat.Prime 1124154484220865724617077077733994441186324534672144416567985780890471176313736025798597603278420544161617 :=
  pock_of 1124154484220865724617077077733994441186324534672144416567985780890471176313736025798597603278420544161617 ((1124154484220865724617077077733994441186324534672144416567985780890471176313736025798597603278420544161617 - 1) / fprod [(2, 4), (7, 1), (1129, 1), (552856933, 1), (16080563836977067350281512959403413703940125563408475423362699932966598243773995763516248399, 1)]) 3 349 [(2, 4), (7, 1), (1129, 1), (552856933, 1), (16080563836977067350281512959403413703940125563408475423362699932966598243773995763516248399, 1)] ⟨s8, s21, s600, c939, c955, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c957 : Nat.Prime 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521704197 :=
  pock_of 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521704197 ((4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521704197 - 1) / fprod [(2, 2), (3, 1), (1122181, 1), (1805863, 1), (83704919069, 1), (1982838619168780442557, 1), (1124154484220865724617077077733994441186324534672144416567985780890471176313736025798597603278420544161617, 1)]) 2 501 [(2, 2), (3, 1), (1122181, 1), (1805863, 1), (83704919069, 1), (1982838619168780442557, 1), (1124154484220865724617077077733994441186324534672144416567985780890471176313736025798597603278420544161617, 1)] ⟨s8, s9, c929, c931, c933, c938, c956, trivial⟩ (by decide +kernel)

theorem s958 : Nat.Prime 96671 := by norm_num

set_option maxHeartbeats 0 in
theorem c959 : Nat.Prime 1459099 :=
  pock_of 1459099 ((1459099 - 1) / fprod [(2, 1), (3, 2), (103, 1)]) 2 21 [(2, 1), (3, 2), (103, 1)] ⟨s8, s9, s18, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c960 : Nat.Prime 17509189 :=
  pock_of 17509189 ((17509189 - 1) / fprod [(2, 2), (3, 1), (1459099, 1)]) 2 25 [(2, 2), (3, 1), (1459099, 1)] ⟨s8, s9, c959, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c961 : Nat.Prime 37092919 :=
  pock_of 37092919 ((37092919 - 1) / fprod [(2, 1), (3, 1), (43, 1), (109, 1)]) 6 26 [(2, 1), (3, 1), (43, 1), (109, 1)] ⟨s8, s9, s33, s405, trivial⟩ (by decide +kernel)

theorem s962 : Nat.Prime 797 := by norm_num

set_option maxHeartbeats 0 in
theorem c963 : Nat.Prime 49900171 :=
  pock_of 49900171 ((49900171 - 1) / fprod [(2, 1), (3, 1), (5, 1), (797, 1)]) 2 26 [(2, 1), (3, 1), (5, 1), (797, 1)] ⟨s8, s9, s0, s962, trivial⟩ (by decide +kernel)

theorem s964 : Nat.Prime 190759 := by norm_num

set_option maxHeartbeats 0 in
theorem c965 : Nat.Prime 17168311 :=
  pock_of 17168311 ((17168311 - 1) / fprod [(2, 1), (3, 2), (5, 1), (190759, 1)]) 17 25 [(2, 1), (3, 2), (5, 1), (190759, 1)] ⟨s8, s9, s0, s964, trivial⟩ (by decide +kernel)

theorem s966 : Nat.Prime 2711 := by norm_num

theorem s967 : Nat.Prime 3191 := by norm_num

set_option maxHeartbeats 0 in
theorem c968 : Nat.Prime 9560237 :=
  pock_of 9560237 ((9560237 - 1) / fprod [(2, 2), (7, 1), (107, 1), (3191, 1)]) 2 24 [(2, 2), (7, 1), (107, 1), (3191, 1)] ⟨s8, s21, s134, s967, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c969 : Nat.Prime 103671210029 :=
  pock_of 103671210029 ((103671210029 - 1) / fprod [(2, 2), (2711, 1), (9560237, 1)]) 2 37 [(2, 2), (2711, 1), (9560237, 1)] ⟨s8, s966, c968, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c970 : Nat.Prime 4073017742389 :=
  pock_of 4073017742389 ((4073017742389 - 1) / fprod [(2, 2), (3, 2), (7, 1), (17, 1), (487, 1)]) 2 42 [(2, 2), (3, 2), (7, 1), (17, 1), (487, 1)] ⟨s8, s9, s21, s87, s558, trivial⟩ (by decide +kernel)

theorem s971 : Nat.Prime 3593 := by norm_num

set_option maxHeartbeats 0 in
theorem c972 : Nat.Prime 20330738724119 :=
  pock_of 20330738724119 ((20330738724119 - 1) / fprod [(2, 1), (41, 1), (67, 1), (3593, 1)]) 13 45 [(2, 1), (41, 1), (67, 1), (3593, 1)] ⟨s8, s52, s302, s971, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c973 : Nat.Prime 40661477448239 :=
  pock_of 40661477448239 ((40661477448239 - 1) / fprod [(2, 1), (20330738724119, 1)]) 7 46 [(2, 1), (20330738724119, 1)] ⟨s8, c972, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c974 : Nat.Prime 569260684275347 :=
  pock_of 569260684275347 ((569260684275347 - 1) / fprod [(2, 1), (7, 1), (40661477448239, 1)]) 2 50 [(2, 1), (7, 1), (40661477448239, 1)] ⟨s8, s21, c973, trivial⟩ (by decide +kernel)

theorem s975 : Nat.Prime 53719 := by norm_num

theorem s976 : Nat.Prime 213887 := by norm_num

set_option maxHeartbeats 0 in
theorem c977 : Nat.Prime 1814617309 :=
  pock_of 1814617309 ((1814617309 - 1) / fprod [(2, 2), (3, 1), (7, 1), (101, 1), (213887, 1)]) 6 31 [(2, 2), (3, 1), (7, 1), (101, 1), (213887, 1)] ⟨s8, s9, s21, s32, s976, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c978 : Nat.Prime 68420098542886072051607801 :=
  pock_of 68420098542886072051607801 ((68420098542886072051607801 - 1) / fprod [(2, 3), (5, 2), (53719, 1), (1814617309, 1)]) 6 86 [(2, 3), (5, 2), (53719, 1), (1814617309, 1)] ⟨s8, s0, s975, c977, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c979 : Nat.Prime 19602849064083452525164858732735926000686101177095200819909996295147436031635292365232501093968961514399274423421346646675271 :=
  pock_of 19602849064083452525164858732735926000686101177095200819909996295147436031635292365232501093968961514399274423421346646675271 ((19602849064083452525164858732735926000686101177095200819909996295147436031635292365232501093968961514399274423421346646675271 - 1) / fprod [(2, 1), (5, 1), (41, 1), (271, 1), (17168311, 1), (103671210029, 1), (4073017742389, 1), (569260684275347, 1), (68420098542886072051607801, 1)]) 19 413 [(2, 1), (5, 1), (41, 1), (271, 1), (17168311, 1), (103671210029, 1), (4073017742389, 1), (569260684275347, 1), (68420098542886072051607801, 1)] ⟨s8, s0, s52, s199, c965, c969, c970, c974, c978, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c980 : Nat.Prime 1719620105458406433483340568317543019584575635895742560438771105058321655238562613083979651479555788009994557822024565226932906295208262756822275664687229 :=
  pock_of 1719620105458406433483340568317543019584575635895742560438771105058321655238562613083979651479555788009994557822024565226932906295208262756822275664687229 ((1719620105458406433483340568317543019584575635895742560438771105058321655238562613083979651479555788009994557822024565226932906295208262756822275664687229 - 1) / fprod [(2, 2), (7, 1), (96671, 1), (17509189, 1), (37092919, 1), (49900171, 1), (19602849064083452525164858732735926000686101177095200819909996295147436031635292365232501093968961514399274423421346646675271, 1)]) 2 510 [(2, 2), (7, 1), (96671, 1), (17509189, 1), (37092919, 1), (49900171, 1), (19602849064083452525164858732735926000686101177095200819909996295147436031635292365232501093968961514399274423421346646675271, 1)] ⟨s8, s21, s958, c960, c961, c963, c979, trivial⟩ (by decide +kernel)

theorem s981 : Nat.Prime 857 := by norm_num

set_option maxHeartbeats 0 in
theorem c982 : Nat.Prime 446407873 :=
  pock_of 446407873 ((446407873 - 1) / fprod [(2, 6), (3, 1), (857, 1)]) 5 29 [(2, 6), (3, 1), (857, 1)] ⟨s8, s9, s981, trivial⟩ (by decide +kernel)

theorem s983 : Nat.Prime 3257 := by norm_num

set_option maxHeartbeats 0 in
theorem c984 : Nat.Prime 269568797 :=
  pock_of 269568797 ((269568797 - 1) / fprod [(2, 2), (7, 2), (17, 2)]) 2 29 [(2, 2), (7, 2), (17, 2)] ⟨s8, s21, s87, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c985 : Nat.Prime 124673951199719 :=
  pock_of 124673951199719 ((124673951199719 - 1) / fprod [(2, 1), (71, 1), (3257, 1), (269568797, 1)]) 11 47 [(2, 1), (71, 1), (3257, 1), (269568797, 1)] ⟨s8, s15, s983, c984, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c986 : Nat.Prime 311934225901696939 :=
  pock_of 311934225901696939 ((311934225901696939 - 1) / fprod [(2, 1), (3, 2), (139, 1), (124673951199719, 1)]) 2 59 [(2, 1), (3, 2), (139, 1), (124673951199719, 1)] ⟨s8, s9, s54, c985, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c987 : Nat.Prime 6581812166525805412901 :=
  pock_of 6581812166525805412901 ((6581812166525805412901 - 1) / fprod [(2, 2), (5, 2), (211, 1), (311934225901696939, 1)]) 2 73 [(2, 2), (5, 2), (211, 1), (311934225901696939, 1)] ⟨s8, s0, s144, c986, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c988 : Nat.Prime 8924937297808992139893757 :=
  pock_of 8924937297808992139893757 ((8924937297808992139893757 - 1) / fprod [(2, 2), (3, 1), (113, 1), (6581812166525805412901, 1)]) 2 83 [(2, 2), (3, 1), (113, 1), (6581812166525805412901, 1)] ⟨s8, s9, s419, c987, trivial⟩ (by decide +kernel)

theorem s989 : Nat.Prime 8387 := by norm_num

theorem s990 : Nat.Prime 23537 := by norm_num

set_option maxHeartbeats 0 in
theorem c991 : Nat.Prime 1412221 :=
  pock_of 1412221 ((1412221 - 1) / fprod [(2, 2), (3, 1), (5, 1), (23537, 1)]) 2 21 [(2, 2), (3, 1), (5, 1), (23537, 1)] ⟨s8, s9, s0, s990, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c992 : Nat.Prime 28199228929 :=
  pock_of 28199228929 ((28199228929 - 1) / fprod [(2, 9), (3, 1), (13, 1), (1412221, 1)]) 31 35 [(2, 9), (3, 1), (13, 1), (1412221, 1)] ⟨s8, s9, s44, c991, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c993 : Nat.Prime 69818255347 :=
  pock_of 69818255347 ((69818255347 - 1) / fprod [(2, 1), (3, 1), (7, 2), (1427, 1)]) 5 37 [(2, 1), (3, 1), (7, 2), (1427, 1)] ⟨s8, s9, s21, s460, trivial⟩ (by decide +kernel)

theorem s994 : Nat.Prime 3089 := by norm_num

theorem s995 : Nat.Prime 1637 := by norm_num

set_option maxHeartbeats 0 in
theorem c996 : Nat.Prime 30252604693 :=
  pock_of 30252604693 ((30252604693 - 1) / fprod [(2, 2), (3, 1), (383, 1), (1637, 1)]) 2 35 [(2, 2), (3, 1), (383, 1), (1637, 1)] ⟨s8, s9, s145, s995, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c997 : Nat.Prime 1210181331861967151 :=
  pock_of 1210181331861967151 ((1210181331861967151 - 1) / fprod [(2, 1), (5, 2), (7, 1), (37, 1), (3089, 1), (30252604693, 1)]) 7 61 [(2, 1), (5, 2), (7, 1), (37, 1), (3089, 1), (30252604693, 1)] ⟨s8, s0, s21, s82, s994, c996, trivial⟩ (by decide +kernel)

theorem s998 : Nat.Prime 307 := by norm_num

set_option maxHeartbeats 0 in
theorem c999 : Nat.Prime 326044801 :=
  pock_of 326044801 ((326044801 - 1) / fprod [(2, 7), (3, 2), (5, 2)]) 7 29 [(2, 7), (3, 2), (5, 2)] ⟨s8, s9, s0, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1000 : Nat.Prime 53569371836145357649 :=
  pock_of 53569371836145357649 ((53569371836145357649 - 1) / fprod [(2, 4), (3, 2), (326044801, 1)]) 17 66 [(2, 4), (3, 2), (326044801, 1)] ⟨s8, s9, c999, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1001 : Nat.Prime 98674782922179748789459 :=
  pock_of 98674782922179748789459 ((98674782922179748789459 - 1) / fprod [(2, 1), (3, 1), (307, 1), (53569371836145357649, 1)]) 2 77 [(2, 1), (3, 1), (307, 1), (53569371836145357649, 1)] ⟨s8, s9, s998, c1000, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1002 : Nat.Prime 3061262061591197219831716485270298921130388751332868313695145892381932605823138268515445585036507883938789969201487568003 :=
  pock_of 3061262061591197219831716485270298921130388751332868313695145892381932605823138268515445585036507883938789969201487568003 ((3061262061591197219831716485270298921130388751332868313695145892381932605823138268515445585036507883938789969201487568003 - 1) / fprod [(2, 1), (8387, 1), (28199228929, 1), (69818255347, 1), (1210181331861967151, 1), (98674782922179748789459, 1)]) 2 401 [(2, 1), (8387, 1), (28199228929, 1), (69818255347, 1), (1210181331861967151, 1), (98674782922179748789459, 1)] ⟨s8, s989, c992, c993, c997, c1001, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1003 : Nat.Prime 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579195107483 :=
  pock_of 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579195107483 ((658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579195107483 - 1) / fprod [(2, 1), (3, 3), (446407873, 1), (8924937297808992139893757, 1), (3061262061591197219831716485270298921130388751332868313695145892381932605823138268515445585036507883938789969201487568003, 1)]) 2 518 [(2, 1), (3, 3), (446407873, 1), (8924937297808992139893757, 1), (3061262061591197219831716485270298921130388751332868313695145892381932605823138268515445585036507883938789969201487568003, 1)] ⟨s8, s9, c982, c988, c1002, trivial⟩ (by decide +kernel)

theorem s1004 : Nat.Prime 33479 := by norm_num

theorem s1005 : Nat.Prime 104393 := by norm_num

theorem s1006 : Nat.Prime 92761 := by norm_num

set_option maxHeartbeats 0 in
theorem c1007 : Nat.Prime 10945799 :=
  pock_of 10945799 ((10945799 - 1) / fprod [(2, 1), (59, 1), (92761, 1)]) 13 24 [(2, 1), (59, 1), (92761, 1)] ⟨s8, s147, s1006, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1008 : Nat.Prime 20567966310127 :=
  pock_of 20567966310127 ((20567966310127 - 1) / fprod [(2, 1), (3, 2), (104393, 1), (10945799, 1)]) 3 45 [(2, 1), (3, 2), (104393, 1), (10945799, 1)] ⟨s8, s9, s1005, c1007, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1009 : Nat.Prime 476241373 :=
  pock_of 476241373 ((476241373 - 1) / fprod [(2, 2), (3, 2), (863, 1)]) 2 29 [(2, 2), (3, 2), (863, 1)] ⟨s8, s9, s605, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1010 : Nat.Prime 727669195944367 :=
  pock_of 727669195944367 ((727669195944367 - 1) / fprod [(2, 1), (3, 1), (13, 1), (19, 1), (1031, 1), (476241373, 1)]) 6 50 [(2, 1), (3, 1), (13, 1), (19, 1), (1031, 1), (476241373, 1)] ⟨s8, s9, s44, s24, s777, c1009, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1011 : Nat.Prime 4366015175666203 :=
  pock_of 4366015175666203 ((4366015175666203 - 1) / fprod [(2, 1), (3, 1), (727669195944367, 1)]) 2 52 [(2, 1), (3, 1), (727669195944367, 1)] ⟨s8, s9, c1010, trivial⟩ (by decide +kernel)

theorem s1012 : Nat.Prime 1483 := by norm_num

set_option maxHeartbeats 0 in
theorem c1013 : Nat.Prime 1325803 :=
  pock_of 1325803 ((1325803 - 1) / fprod [(2, 1), (3, 1), (149, 1), (1483, 1)]) 2 21 [(2, 1), (3, 1), (149, 1), (1483, 1)] ⟨s8, s9, s121, s1012, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1014 : Nat.Prime 3064911823 :=
  pock_of 3064911823 ((3064911823 - 1) / fprod [(2, 1), (3, 2), (7, 1), (59, 1), (149, 1)]) 6 32 [(2, 1), (3, 2), (7, 1), (59, 1), (149, 1)] ⟨s8, s9, s21, s147, s121, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1015 : Nat.Prime 643631482831 :=
  pock_of 643631482831 ((643631482831 - 1) / fprod [(2, 1), (3, 1), (5, 1), (7, 1), (3064911823, 1)]) 6 40 [(2, 1), (3, 1), (5, 1), (7, 1), (3064911823, 1)] ⟨s8, s9, s0, s21, c1014, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1016 : Nat.Prime 3413314203327153173 :=
  pock_of 3413314203327153173 ((3413314203327153173 - 1) / fprod [(2, 2), (1325803, 1), (643631482831, 1)]) 2 62 [(2, 2), (1325803, 1), (643631482831, 1)] ⟨s8, c1013, c1015, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1017 : Nat.Prime 2443932969582241671869 :=
  pock_of 2443932969582241671869 ((2443932969582241671869 - 1) / fprod [(2, 2), (179, 1), (3413314203327153173, 1)]) 2 72 [(2, 2), (179, 1), (3413314203327153173, 1)] ⟨s8, s16, c1016, trivial⟩ (by decide +kernel)

theorem s1018 : Nat.Prime 4517 := by norm_num

set_option maxHeartbeats 0 in
theorem c1019 : Nat.Prime 171324451 :=
  pock_of 171324451 ((171324451 - 1) / fprod [(2, 1), (3, 3), (5, 2), (11, 1)]) 7 28 [(2, 1), (3, 3), (5, 2), (11, 1)] ⟨s8, s9, s0, s1, trivial⟩ (by decide +kernel)

theorem s1020 : Nat.Prime 65809 := by norm_num

theorem s1021 : Nat.Prime 42061 := by norm_num

set_option maxHeartbeats 0 in
theorem c1022 : Nat.Prime 10461007 :=
  pock_of 10461007 ((10461007 - 1) / fprod [(2, 1), (3, 2), (601, 1)]) 6 24 [(2, 1), (3, 2), (601, 1)] ⟨s8, s9, s155, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1023 : Nat.Prime 1760001661709 :=
  pock_of 1760001661709 ((1760001661709 - 1) / fprod [(2, 2), (42061, 1), (10461007, 1)]) 2 41 [(2, 2), (42061, 1), (10461007, 1)] ⟨s8, s1021, c1022, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1024 : Nat.Prime 132734245961297087827 :=
  pock_of 132734245961297087827 ((132734245961297087827 - 1) / fprod [(2, 1), (3, 1), (191, 1), (65809, 1), (1760001661709, 1)]) 2 67 [(2, 1), (3, 1), (191, 1), (65809, 1), (1760001661709, 1)] ⟨s8, s9, s227, s1020, c1023, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1025 : Nat.Prime 1327342459612970878271 :=
  pock_of 1327342459612970878271 ((1327342459612970878271 - 1) / fprod [(2, 1), (5, 1), (132734245961297087827, 1)]) 29 71 [(2, 1), (5, 1), (132734245961297087827, 1)] ⟨s8, s0, c1024, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1026 : Nat.Prime 5346713 :=
  pock_of 5346713 ((5346713 - 1) / fprod [(2, 3), (7, 1), (307, 1)]) 3 23 [(2, 3), (7, 1), (307, 1)] ⟨s8, s21, s998, trivial⟩ (by decide +kernel)

theorem s1027 : Nat.Prime 653 := by norm_num

set_option maxHeartbeats 0 in
theorem c1028 : Nat.Prime 333265081 :=
  pock_of 333265081 ((333265081 - 1) / fprod [(2, 3), (3, 1), (5, 1), (653, 1)]) 11 29 [(2, 3), (3, 1), (5, 1), (653, 1)] ⟨s8, s9, s0, s1027, trivial⟩ (by decide +kernel)

theorem s1029 : Nat.Prime 759623 := by norm_num

set_option maxHeartbeats 0 in
theorem c1030 : Nat.Prime 63808333 :=
  pock_of 63808333 ((63808333 - 1) / fprod [(2, 2), (3, 1), (7, 1), (759623, 1)]) 5 26 [(2, 2), (3, 1), (7, 1), (759623, 1)] ⟨s8, s9, s21, s1029, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1031 : Nat.Prime 578869196977 :=
  pock_of 578869196977 ((578869196977 - 1) / fprod [(2, 4), (3, 4), (7, 1), (63808333, 1)]) 10 40 [(2, 4), (3, 4), (7, 1), (63808333, 1)] ⟨s8, s9, s21, c1030, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1032 : Nat.Prime 26622530795014390698907 :=
  pock_of 26622530795014390698907 ((26622530795014390698907 - 1) / fprod [(2, 1), (3, 1), (23, 1), (333265081, 1), (578869196977, 1)]) 2 75 [(2, 1), (3, 1), (23, 1), (333265081, 1), (578869196977, 1)] ⟨s8, s9, s41, c1028, c1031, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1033 : Nat.Prime 7937864057590941222528486983457717460975489292090106258783161569 :=
  pock_of 7937864057590941222528486983457717460975489292090106258783161569 ((7937864057590941222528486983457717460975489292090106258783161569 - 1) / fprod [(2, 5), (3, 2), (23, 1), (269, 1), (5346713, 1), (26622530795014390698907, 1)]) 17 213 [(2, 5), (3, 2), (23, 1), (269, 1), (5346713, 1), (26622530795014390698907, 1)] ⟨s8, s9, s41, s659, c1026, c1032, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1034 : Nat.Prime 508023299685820238241823166941293917502431314693766800562122340417 :=
  pock_of 508023299685820238241823166941293917502431314693766800562122340417 ((508023299685820238241823166941293917502431314693766800562122340417 - 1) / fprod [(2, 6), (7937864057590941222528486983457717460975489292090106258783161569, 1)]) 3 219 [(2, 6), (7937864057590941222528486983457717460975489292090106258783161569, 1)] ⟨s8, c1033, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1035 : Nat.Prime 1043676856319090115947247909938694985943414248112364498828971927188150929676911611405712872472218339 :=
  pock_of 1043676856319090115947247909938694985943414248112364498828971927188150929676911611405712872472218339 ((1043676856319090115947247909938694985943414248112364498828971927188150929676911611405712872472218339 - 1) / fprod [(2, 1), (4517, 1), (171324451, 1), (1327342459612970878271, 1), (508023299685820238241823166941293917502431314693766800562122340417, 1)]) 2 329 [(2, 1), (4517, 1), (171324451, 1), (1327342459612970878271, 1), (508023299685820238241823166941293917502431314693766800562122340417, 1)] ⟨s8, s1018, c1019, c1025, c1034, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1036 : Nat.Prime 256201040651931599305382461251925781858847170265198996852091190629324168449027728035542876334984578188245059186229973899465052910204193443350680384306795435691 :=
  pock_of 256201040651931599305382461251925781858847170265198996852091190629324168449027728035542876334984578188245059186229973899465052910204193443350680384306795435691 ((256201040651931599305382461251925781858847170265198996852091190629324168449027728035542876334984578188245059186229973899465052910204193443350680384306795435691 - 1) / fprod [(2, 1), (5, 1), (13, 1), (257, 1), (33479, 1), (20567966310127, 1), (4366015175666203, 1), (2443932969582241671869, 1), (1043676856319090115947247909938694985943414248112364498828971927188150929676911611405712872472218339, 1)]) 2 527 [(2, 1), (5, 1), (13, 1), (257, 1), (33479, 1), (20567966310127, 1), (4366015175666203, 1), (2443932969582241671869, 1), (1043676856319090115947247909938694985943414248112364498828971927188150929676911611405712872472218339, 1)] ⟨s8, s0, s44, s23, s1004, c1008, c1011, c1017, c1035, trivial⟩ (by decide +kernel)

theorem s1037 : Nat.Prime 159521 := by norm_num

theorem s1038 : Nat.Prime 577867 := by norm_num

theorem s1039 : Nat.Prime 140627 := by norm_num

set_option maxHeartbeats 0 in
theorem c1040 : Nat.Prime 383349203 :=
  pock_of 383349203 ((383349203 - 1) / fprod [(2, 1), (29, 1), (47, 1), (140627, 1)]) 2 29 [(2, 1), (29, 1), (47, 1), (140627, 1)] ⟨s8, s22, s79, s1039, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1041 : Nat.Prime 7201125074641499 :=
  pock_of 7201125074641499 ((7201125074641499 - 1) / fprod [(2, 1), (7, 1), (11, 2), (13, 1), (853, 1), (383349203, 1)]) 2 53 [(2, 1), (7, 1), (11, 2), (13, 1), (853, 1), (383349203, 1)] ⟨s8, s21, s1, s44, s730, c1040, trivial⟩ (by decide +kernel)

theorem s1042 : Nat.Prime 379 := by norm_num

theorem s1043 : Nat.Prime 1217 := by norm_num

theorem s1044 : Nat.Prime 54449 := by norm_num

theorem s1045 : Nat.Prime 325309 := by norm_num

set_option maxHeartbeats 0 in
theorem c1046 : Nat.Prime 22761020597011465496756591 :=
  pock_of 22761020597011465496756591 ((22761020597011465496756591 - 1) / fprod [(2, 1), (5, 1), (379, 1), (1217, 1), (54449, 1), (325309, 1)]) 17 85 [(2, 1), (5, 1), (379, 1), (1217, 1), (54449, 1), (325309, 1)] ⟨s8, s0, s1042, s1043, s1044, s1045, trivial⟩ (by decide +kernel)

theorem s1047 : Nat.Prime 4001 := by norm_num

set_option maxHeartbeats 0 in
theorem c1048 : Nat.Prime 16445113 :=
  pock_of 16445113 ((16445113 - 1) / fprod [(2, 3), (3, 1), (47, 1), (61, 1)]) 5 24 [(2, 3), (3, 1), (47, 1), (61, 1)] ⟨s8, s9, s79, s234, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1049 : Nat.Prime 7895627653561 :=
  pock_of 7895627653561 ((7895627653561 - 1) / fprod [(2, 3), (3, 1), (5, 1), (4001, 1), (16445113, 1)]) 11 43 [(2, 3), (3, 1), (5, 1), (4001, 1), (16445113, 1)] ⟨s8, s9, s0, s1047, c1048, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1050 : Nat.Prime 1532505451 :=
  pock_of 1532505451 ((1532505451 - 1) / fprod [(2, 1), (3, 1), (5, 2), (7, 1), (379, 1)]) 2 31 [(2, 1), (3, 1), (5, 2), (7, 1), (379, 1)] ⟨s8, s9, s0, s21, s1042, trivial⟩ (by decide +kernel)

theorem s1051 : Nat.Prime 197 := by norm_num

theorem s1052 : Nat.Prime 21467 := by norm_num

set_option maxHeartbeats 0 in
theorem c1053 : Nat.Prime 246089874013 :=
  pock_of 246089874013 ((246089874013 - 1) / fprod [(2, 2), (3, 1), (37, 1), (21467, 1)]) 5 38 [(2, 2), (3, 1), (37, 1), (21467, 1)] ⟨s8, s9, s82, s1052, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1054 : Nat.Prime 84465427457481991 :=
  pock_of 84465427457481991 ((84465427457481991 - 1) / fprod [(2, 1), (3, 1), (5, 1), (17, 1), (673, 1), (246089874013, 1)]) 6 57 [(2, 1), (3, 1), (5, 1), (17, 1), (673, 1), (246089874013, 1)] ⟨s8, s9, s0, s87, s524, c1053, trivial⟩ (by decide +kernel)

theorem s1055 : Nat.Prime 265231 := by norm_num

set_option maxHeartbeats 0 in
theorem c1056 : Nat.Prime 1712197 :=
  pock_of 1712197 ((1712197 - 1) / fprod [(2, 2), (3, 2), (199, 1)]) 2 21 [(2, 2), (3, 2), (199, 1)] ⟨s8, s9, s391, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1057 : Nat.Prime 102469121 :=
  pock_of 102469121 ((102469121 - 1) / fprod [(2, 9), (5, 1), (13, 1)]) 3 27 [(2, 9), (5, 1), (13, 1)] ⟨s8, s0, s44, trivial⟩ (by decide +kernel)

theorem s1058 : Nat.Prime 378137 := by norm_num

set_option maxHeartbeats 0 in
theorem c1059 : Nat.Prime 100584443 :=
  pock_of 100584443 ((100584443 - 1) / fprod [(2, 1), (7, 1), (19, 1), (378137, 1)]) 2 27 [(2, 1), (7, 1), (19, 1), (378137, 1)] ⟨s8, s21, s24, s1058, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1060 : Nat.Prime 201168887 :=
  pock_of 201168887 ((201168887 - 1) / fprod [(2, 1), (100584443, 1)]) 5 28 [(2, 1), (100584443, 1)] ⟨s8, c1059, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1061 : Nat.Prime 5230391063 :=
  pock_of 5230391063 ((5230391063 - 1) / fprod [(2, 1), (13, 1), (201168887, 1)]) 5 33 [(2, 1), (13, 1), (201168887, 1)] ⟨s8, s44, c1060, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1062 : Nat.Prime 304946947416347020278310566994997272350040038334422017075929 :=
  pock_of 304946947416347020278310566994997272350040038334422017075929 ((304946947416347020278310566994997272350040038334422017075929 - 1) / fprod [(2, 3), (3, 1), (89, 1), (265231, 1), (1712197, 1), (102469121, 1), (5230391063, 1)]) 13 198 [(2, 3), (3, 1), (89, 1), (265231, 1), (1712197, 1), (102469121, 1), (5230391063, 1)] ⟨s8, s9, s182, s1055, c1056, c1057, c1061, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1063 : Nat.Prime 182672007490046836683842998598842983274226084628885888854918393810083959395179789 :=
  pock_of 182672007490046836683842998598842983274226084628885888854918393810083959395179789 ((182672007490046836683842998598842983274226084628885888854918393810083959395179789 - 1) / fprod [(2, 2), (3, 2), (197, 1), (84465427457481991, 1), (304946947416347020278310566994997272350040038334422017075929, 1)]) 2 267 [(2, 2), (3, 2), (197, 1), (84465427457481991, 1), (304946947416347020278310566994997272350040038334422017075929, 1)] ⟨s8, s9, s1051, c1054, c1062, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1064 : Nat.Prime 157889457834115817481299033665234500066721262610087384314108418884202736168997489028886829197 :=
  pock_of 157889457834115817481299033665234500066721262610087384314108418884202736168997489028886829197 ((157889457834115817481299033665234500066721262610087384314108418884202736168997489028886829197 - 1) / fprod [(2, 2), (3, 1), (47, 1), (1532505451, 1), (182672007490046836683842998598842983274226084628885888854918393810083959395179789, 1)]) 11 307 [(2, 2), (3, 1), (47, 1), (1532505451, 1), (182672007490046836683842998598842983274226084628885888854918393810083959395179789, 1)] ⟨s8, s9, s79, c1050, c1063, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1065 : Nat.Prime 74798182168847899269299066050584733280557878038682692199670313566946001092894255439291033345631589749231021 :=
  pock_of 74798182168847899269299066050584733280557878038682692199670313566946001092894255439291033345631589749231021 ((74798182168847899269299066050584733280557878038682692199670313566946001092894255439291033345631589749231021 - 1) / fprod [(2, 2), (3, 1), (5, 1), (7895627653561, 1), (157889457834115817481299033665234500066721262610087384314108418884202736168997489028886829197, 1)]) 2 356 [(2, 2), (3, 1), (5, 1), (7895627653561, 1), (157889457834115817481299033665234500066721262610087384314108418884202736168997489028886829197, 1)] ⟨s8, s9, s0, c1049, c1064, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1066 : Nat.Prime 101711813138816844924236837117014535397962326595284001750280202679841694874264008030110521904988877540733288496933299638087626005351064797010220112569797364483071 :=
  pock_of 101711813138816844924236837117014535397962326595284001750280202679841694874264008030110521904988877540733288496933299638087626005351064797010220112569797364483071 ((101711813138816844924236837117014535397962326595284001750280202679841694874264008030110521904988877540733288496933299638087626005351064797010220112569797364483071 - 1) / fprod [(2, 1), (3, 2), (5, 1), (159521, 1), (577867, 1), (7201125074641499, 1), (22761020597011465496756591, 1), (74798182168847899269299066050584733280557878038682692199670313566946001092894255439291033345631589749231021, 1)]) 11 535 [(2, 1), (3, 2), (5, 1), (159521, 1), (577867, 1), (7201125074641499, 1), (22761020597011465496756591, 1), (74798182168847899269299066050584733280557878038682692199670313566946001092894255439291033345631589749231021, 1)] ⟨s8, s9, s0, s1037, s1038, c1041, c1046, c1065, trivial⟩ (by decide +kernel)

theorem s1067 : Nat.Prime 22031 := by norm_num

theorem s1068 : Nat.Prime 42467 := by norm_num

theorem s1069 : Nat.Prime 284059 := by norm_num

set_option maxHeartbeats 0 in
theorem c1070 : Nat.Prime 24126267107 :=
  pock_of 24126267107 ((24126267107 - 1) / fprod [(2, 1), (42467, 1), (284059, 1)]) 2 35 [(2, 1), (42467, 1), (284059, 1)] ⟨s8, s1068, s1069, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1071 : Nat.Prime 7961668145311 :=
  pock_of 7961668145311 ((7961668145311 - 1) / fprod [(2, 1), (3, 1), (5, 1), (11, 1), (24126267107, 1)]) 6 43 [(2, 1), (3, 1), (5, 1), (11, 1), (24126267107, 1)] ⟨s8, s9, s0, s1, c1070, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1072 : Nat.Prime 15470029 :=
  pock_of 15470029 ((15470029 - 1) / fprod [(2, 2), (3, 4), (7, 1), (19, 1)]) 2 24 [(2, 2), (3, 4), (7, 1), (19, 1)] ⟨s8, s9, s21, s24, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1073 : Nat.Prime 3947239779467 :=
  pock_of 3947239779467 ((3947239779467 - 1) / fprod [(2, 1), (113, 1), (1129, 1), (15470029, 1)]) 2 42 [(2, 1), (113, 1), (1129, 1), (15470029, 1)] ⟨s8, s419, s600, c1072, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1074 : Nat.Prime 544719089566447 :=
  pock_of 544719089566447 ((544719089566447 - 1) / fprod [(2, 1), (3, 1), (23, 1), (3947239779467, 1)]) 3 49 [(2, 1), (3, 1), (23, 1), (3947239779467, 1)] ⟨s8, s9, s41, c1073, trivial⟩ (by decide +kernel)

theorem s1075 : Nat.Prime 521 := by norm_num

theorem s1076 : Nat.Prime 1019 := by norm_num

set_option maxHeartbeats 0 in
theorem c1077 : Nat.Prime 659240892069541 :=
  pock_of 659240892069541 ((659240892069541 - 1) / fprod [(2, 2), (3, 1), (5, 1), (11, 1), (521, 1), (1019, 1)]) 6 50 [(2, 2), (3, 1), (5, 1), (11, 1), (521, 1), (1019, 1)] ⟨s8, s9, s0, s1, s1075, s1076, trivial⟩ (by decide +kernel)

theorem s1078 : Nat.Prime 564233 := by norm_num

set_option maxHeartbeats 0 in
theorem c1079 : Nat.Prime 3302477 :=
  pock_of 3302477 ((3302477 - 1) / fprod [(2, 2), (569, 1)]) 2 22 [(2, 2), (569, 1)] ⟨s8, s293, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1080 : Nat.Prime 920459784487 :=
  pock_of 920459784487 ((920459784487 - 1) / fprod [(2, 1), (3, 1), (11, 1), (41, 1), (103, 1), (3302477, 1)]) 5 40 [(2, 1), (3, 1), (11, 1), (41, 1), (103, 1), (3302477, 1)] ⟨s8, s9, s1, s52, s18, c1079, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1081 : Nat.Prime 48735615036701 :=
  pock_of 48735615036701 ((48735615036701 - 1) / fprod [(2, 2), (5, 2), (131, 1), (1709, 1)]) 2 46 [(2, 2), (5, 2), (131, 1), (1709, 1)] ⟨s8, s0, s19, s148, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1082 : Nat.Prime 20263921 :=
  pock_of 20263921 ((20263921 - 1) / fprod [(2, 4), (3, 1), (5, 1), (23, 1)]) 11 25 [(2, 4), (3, 1), (5, 1), (23, 1)] ⟨s8, s9, s0, s41, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1083 : Nat.Prime 9148127551 :=
  pock_of 9148127551 ((9148127551 - 1) / fprod [(2, 1), (3, 1), (5, 2), (17, 1), (89, 1)]) 3 34 [(2, 1), (3, 1), (5, 2), (17, 1), (89, 1)] ⟨s8, s9, s0, s87, s182, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1084 : Nat.Prime 164666295919 :=
  pock_of 164666295919 ((164666295919 - 1) / fprod [(2, 1), (3, 2), (9148127551, 1)]) 6 38 [(2, 1), (3, 2), (9148127551, 1)] ⟨s8, s9, c1083, trivial⟩ (by decide +kernel)

theorem s1085 : Nat.Prime 10267 := by norm_num

theorem s1086 : Nat.Prime 2039 := by norm_num

set_option maxHeartbeats 0 in
theorem c1087 : Nat.Prime 14840291 :=
  pock_of 14840291 ((14840291 - 1) / fprod [(2, 1), (5, 1), (23, 1), (113, 1)]) 6 24 [(2, 1), (5, 1), (23, 1), (113, 1)] ⟨s8, s0, s41, s419, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1088 : Nat.Prime 18276649422797 :=
  pock_of 18276649422797 ((18276649422797 - 1) / fprod [(2, 2), (151, 1), (2039, 1), (14840291, 1)]) 2 45 [(2, 2), (151, 1), (2039, 1), (14840291, 1)] ⟨s8, s171, s1086, c1087, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1089 : Nat.Prime 42671157471184283806199 :=
  pock_of 42671157471184283806199 ((42671157471184283806199 - 1) / fprod [(2, 1), (7, 1), (37, 1), (439, 1), (10267, 1), (18276649422797, 1)]) 13 76 [(2, 1), (7, 1), (37, 1), (439, 1), (10267, 1), (18276649422797, 1)] ⟨s8, s21, s82, s835, s1085, c1088, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1090 : Nat.Prime 261417768404156752884884001435662681339294111672947968070631875326817 :=
  pock_of 261417768404156752884884001435662681339294111672947968070631875326817 ((261417768404156752884884001435662681339294111672947968070631875326817 - 1) / fprod [(2, 5), (3, 1), (7, 2), (257, 1), (164666295919, 1), (42671157471184283806199, 1)]) 10 228 [(2, 5), (3, 1), (7, 2), (257, 1), (164666295919, 1), (42671157471184283806199, 1)] ⟨s8, s9, s21, s23, c1084, c1089, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1091 : Nat.Prime 3244922918293992248843110788738353378539732648041483245078333882471522632799102093 :=
  pock_of 3244922918293992248843110788738353378539732648041483245078333882471522632799102093 ((3244922918293992248843110788738353378539732648041483245078333882471522632799102093 - 1) / fprod [(2, 2), (7, 1), (131, 1), (167, 1), (20263921, 1), (261417768404156752884884001435662681339294111672947968070631875326817, 1)]) 2 271 [(2, 2), (7, 1), (131, 1), (167, 1), (20263921, 1), (261417768404156752884884001435662681339294111672947968070631875326817, 1)] ⟨s8, s21, s19, s100, c1082, c1090, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1092 : Nat.Prime 164264657756591422762679091855594423338311207745476102765451045511600677061738849983539181398734274326625586969807 :=
  pock_of 164264657756591422762679091855594423338311207745476102765451045511600677061738849983539181398734274326625586969807 ((164264657756591422762679091855594423338311207745476102765451045511600677061738849983539181398734274326625586969807 - 1) / fprod [(2, 1), (564233, 1), (920459784487, 1), (48735615036701, 1), (3244922918293992248843110788738353378539732648041483245078333882471522632799102093, 1)]) 5 377 [(2, 1), (564233, 1), (920459784487, 1), (48735615036701, 1), (3244922918293992248843110788738353378539732648041483245078333882471522632799102093, 1)] ⟨s8, s1078, c1080, c1081, c1091, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1093 : Nat.Prime 40786437068665554814618971683922828694582892964708884701862361274616519644579867220074319283900539893834048687270253154873138028145776983601098265140488742775801759 :=
  pock_of 40786437068665554814618971683922828694582892964708884701862361274616519644579867220074319283900539893834048687270253154873138028145776983601098265140488742775801759 ((40786437068665554814618971683922828694582892964708884701862361274616519644579867220074319283900539893834048687270253154873138028145776983601098265140488742775801759 - 1) / fprod [(2, 1), (3, 3), (73, 1), (22031, 1), (7961668145311, 1), (544719089566447, 1), (659240892069541, 1), (164264657756591422762679091855594423338311207745476102765451045511600677061738849983539181398734274326625586969807, 1)]) 3 544 [(2, 1), (3, 3), (73, 1), (22031, 1), (7961668145311, 1), (544719089566447, 1), (659240892069541, 1), (164264657756591422762679091855594423338311207745476102765451045511600677061738849983539181398734274326625586969807, 1)] ⟨s8, s9, s88, s1067, c1071, c1074, c1077, c1092, trivial⟩ (by decide +kernel)

theorem s1094 : Nat.Prime 2333 := by norm_num

theorem s1095 : Nat.Prime 37253 := by norm_num

set_option maxHeartbeats 0 in
theorem c1096 : Nat.Prime 4693879 :=
  pock_of 4693879 ((4693879 - 1) / fprod [(2, 1), (3, 2), (7, 1), (37253, 1)]) 6 23 [(2, 1), (3, 2), (7, 1), (37253, 1)] ⟨s8, s9, s21, s1095, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1097 : Nat.Prime 615671585099 :=
  pock_of 615671585099 ((615671585099 - 1) / fprod [(2, 1), (17, 1), (179, 1), (223, 1)]) 2 40 [(2, 1), (17, 1), (179, 1), (223, 1)] ⟨s8, s87, s16, s872, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1098 : Nat.Prime 1231343170199 :=
  pock_of 1231343170199 ((1231343170199 - 1) / fprod [(2, 1), (615671585099, 1)]) 7 41 [(2, 1), (615671585099, 1)] ⟨s8, c1097, trivial⟩ (by decide +kernel)

theorem s1099 : Nat.Prime 349 := by norm_num

theorem s1100 : Nat.Prime 13147 := by norm_num

theorem s1101 : Nat.Prime 394367 := by norm_num

set_option maxHeartbeats 0 in
theorem c1102 : Nat.Prime 68713219 :=
  pock_of 68713219 ((68713219 - 1) / fprod [(2, 1), (3, 3), (7, 1), (17, 3)]) 3 27 [(2, 1), (3, 3), (7, 1), (17, 3)] ⟨s8, s9, s21, s87, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1103 : Nat.Prime 687132191 :=
  pock_of 687132191 ((687132191 - 1) / fprod [(2, 1), (5, 1), (68713219, 1)]) 7 30 [(2, 1), (5, 1), (68713219, 1)] ⟨s8, s0, c1102, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1104 : Nat.Prime 3316099953767 :=
  pock_of 3316099953767 ((3316099953767 - 1) / fprod [(2, 1), (19, 1), (127, 1), (687132191, 1)]) 10 42 [(2, 1), (19, 1), (127, 1), (687132191, 1)] ⟨s8, s24, s72, c1103, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1105 : Nat.Prime 275090013655562867822129 :=
  pock_of 275090013655562867822129 ((275090013655562867822129 - 1) / fprod [(2, 4), (13147, 1), (394367, 1), (3316099953767, 1)]) 3 78 [(2, 4), (13147, 1), (394367, 1), (3316099953767, 1)] ⟨s8, s1100, s1101, c1104, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1106 : Nat.Prime 192012829531582881739846043 :=
  pock_of 192012829531582881739846043 ((192012829531582881739846043 - 1) / fprod [(2, 1), (349, 1), (275090013655562867822129, 1)]) 2 88 [(2, 1), (349, 1), (275090013655562867822129, 1)] ⟨s8, s1099, c1105, trivial⟩ (by decide +kernel)

theorem s1107 : Nat.Prime 1279 := by norm_num

set_option maxHeartbeats 0 in
theorem c1108 : Nat.Prime 1250863 :=
  pock_of 1250863 ((1250863 - 1) / fprod [(2, 1), (3, 1), (163, 1), (1279, 1)]) 6 21 [(2, 1), (3, 1), (163, 1), (1279, 1)] ⟨s8, s9, s185, s1107, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1109 : Nat.Prime 20013809 :=
  pock_of 20013809 ((20013809 - 1) / fprod [(2, 4), (1250863, 1)]) 3 25 [(2, 4), (1250863, 1)] ⟨s8, c1108, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1110 : Nat.Prime 40027619 :=
  pock_of 40027619 ((40027619 - 1) / fprod [(2, 1), (20013809, 1)]) 2 26 [(2, 1), (20013809, 1)] ⟨s8, c1109, trivial⟩ (by decide +kernel)

theorem s1111 : Nat.Prime 761153 := by norm_num

set_option maxHeartbeats 0 in
theorem c1112 : Nat.Prime 45669181 :=
  pock_of 45669181 ((45669181 - 1) / fprod [(2, 2), (3, 1), (5, 1), (761153, 1)]) 2 26 [(2, 2), (3, 1), (5, 1), (761153, 1)] ⟨s8, s9, s0, s1111, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1113 : Nat.Prime 274015087 :=
  pock_of 274015087 ((274015087 - 1) / fprod [(2, 1), (3, 1), (45669181, 1)]) 3 29 [(2, 1), (3, 1), (45669181, 1)] ⟨s8, s9, c1112, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1114 : Nat.Prime 1367335284131 :=
  pock_of 1367335284131 ((1367335284131 - 1) / fprod [(2, 1), (5, 1), (499, 1), (274015087, 1)]) 2 41 [(2, 1), (5, 1), (499, 1), (274015087, 1)] ⟨s8, s0, s551, c1113, trivial⟩ (by decide +kernel)

theorem s1115 : Nat.Prime 1657 := by norm_num

theorem s1116 : Nat.Prime 499151 := by norm_num

set_option maxHeartbeats 0 in
theorem c1117 : Nat.Prime 17969437 :=
  pock_of 17969437 ((17969437 - 1) / fprod [(2, 2), (3, 2), (499151, 1)]) 2 25 [(2, 2), (3, 2), (499151, 1)] ⟨s8, s9, s1116, trivial⟩ (by decide +kernel)

theorem s1118 : Nat.Prime 20173 := by norm_num

set_option maxHeartbeats 0 in
theorem c1119 : Nat.Prime 1975117450081 :=
  pock_of 1975117450081 ((1975117450081 - 1) / fprod [(2, 5), (3, 1), (5, 1), (20173, 1)]) 14 41 [(2, 5), (3, 1), (5, 1), (20173, 1)] ⟨s8, s9, s0, s1118, trivial⟩ (by decide +kernel)

theorem s1120 : Nat.Prime 613 := by norm_num

theorem s1121 : Nat.Prime 122869 := by norm_num

set_option maxHeartbeats 0 in
theorem c1122 : Nat.Prime 753186971 :=
  pock_of 753186971 ((753186971 - 1) / fprod [(2, 1), (5, 1), (613, 1), (122869, 1)]) 2 30 [(2, 1), (5, 1), (613, 1), (122869, 1)] ⟨s8, s0, s1120, s1121, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1123 : Nat.Prime 99420680173 :=
  pock_of 99420680173 ((99420680173 - 1) / fprod [(2, 2), (3, 1), (11, 1), (753186971, 1)]) 5 37 [(2, 2), (3, 1), (11, 1), (753186971, 1)] ⟨s8, s9, s1, c1122, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1124 : Nat.Prime 2187254963807 :=
  pock_of 2187254963807 ((2187254963807 - 1) / fprod [(2, 1), (11, 1), (99420680173, 1)]) 5 41 [(2, 1), (11, 1), (99420680173, 1)] ⟨s8, s1, c1123, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1125 : Nat.Prime 708670608273469 :=
  pock_of 708670608273469 ((708670608273469 - 1) / fprod [(2, 2), (3, 4), (2187254963807, 1)]) 6 50 [(2, 2), (3, 4), (2187254963807, 1)] ⟨s8, s9, c1124, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1126 : Nat.Prime 331657844671983493 :=
  pock_of 331657844671983493 ((331657844671983493 - 1) / fprod [(2, 2), (3, 2), (13, 1), (708670608273469, 1)]) 2 59 [(2, 2), (3, 2), (13, 1), (708670608273469, 1)] ⟨s8, s9, s44, c1125, trivial⟩ (by decide +kernel)

theorem s1127 : Nat.Prime 3259 := by norm_num

set_option maxHeartbeats 0 in
theorem c1128 : Nat.Prime 51238819 :=
  pock_of 51238819 ((51238819 - 1) / fprod [(2, 1), (3, 4), (211, 1)]) 2 26 [(2, 1), (3, 4), (211, 1)] ⟨s8, s9, s144, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1129 : Nat.Prime 4586827657 :=
  pock_of 4586827657 ((4586827657 - 1) / fprod [(2, 3), (3, 1), (61, 1), (367, 1)]) 7 33 [(2, 3), (3, 1), (61, 1), (367, 1)] ⟨s8, s9, s234, s188, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1130 : Nat.Prime 5170519906226775827 :=
  pock_of 5170519906226775827 ((5170519906226775827 - 1) / fprod [(2, 1), (11, 1), (51238819, 1), (4586827657, 1)]) 2 63 [(2, 1), (11, 1), (51238819, 1), (4586827657, 1)] ⟨s8, s1, c1128, c1129, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1131 : Nat.Prime 1011043462463583745211581 :=
  pock_of 1011043462463583745211581 ((1011043462463583745211581 - 1) / fprod [(2, 2), (3, 1), (5, 1), (3259, 1), (5170519906226775827, 1)]) 2 80 [(2, 2), (3, 1), (5, 1), (3259, 1), (5170519906226775827, 1)] ⟨s8, s9, s0, s1127, c1130, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1132 : Nat.Prime 23638031083904879971753325885442891595029318268192987512033239824436205139631747187866101837 :=
  pock_of 23638031083904879971753325885442891595029318268192987512033239824436205139631747187866101837 ((23638031083904879971753325885442891595029318268192987512033239824436205139631747187866101837 - 1) / fprod [(2, 2), (3, 1), (7, 1), (13, 1), (1657, 1), (17969437, 1), (1975117450081, 1), (331657844671983493, 1), (1011043462463583745211581, 1)]) 5 304 [(2, 2), (3, 1), (7, 1), (13, 1), (1657, 1), (17969437, 1), (1975117450081, 1), (331657844671983493, 1), (1011043462463583745211581, 1)] ⟨s8, s9, s21, s44, s1115, c1117, c1119, c1126, c1131, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1133 : Nat.Prime 222522804382586672202944238691938654130112508905245332249494942108011089048163544297351123093950653181721624016797 :=
  pock_of 222522804382586672202944238691938654130112508905245332249494942108011089048163544297351123093950653181721624016797 ((222522804382586672202944238691938654130112508905245332249494942108011089048163544297351123093950653181721624016797 - 1) / fprod [(2, 2), (43, 1), (40027619, 1), (1367335284131, 1), (23638031083904879971753325885442891595029318268192987512033239824436205139631747187866101837, 1)]) 2 377 [(2, 2), (43, 1), (40027619, 1), (1367335284131, 1), (23638031083904879971753325885442891595029318268192987512033239824436205139631747187866101837, 1)] ⟨s8, s33, c1110, c1114, c1132, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1134 : Nat.Prime 16681652761084211919179159418724436936084403222565933843061705761318156534633165693010396587115320816578125913093533540343113453511622786292849190442459895794911770063 :=
  pock_of 16681652761084211919179159418724436936084403222565933843061705761318156534633165693010396587115320816578125913093533540343113453511622786292849190442459895794911770063 ((16681652761084211919179159418724436936084403222565933843061705761318156534633165693010396587115320816578125913093533540343113453511622786292849190442459895794911770063 - 1) / fprod [(2, 1), (31, 1), (467, 1), (2333, 1), (4693879, 1), (1231343170199, 1), (192012829531582881739846043, 1), (222522804382586672202944238691938654130112508905245332249494942108011089048163544297351123093950653181721624016797, 1)]) 5 553 [(2, 1), (31, 1), (467, 1), (2333, 1), (4693879, 1), (1231343170199, 1), (192012829531582881739846043, 1), (222522804382586672202944238691938654130112508905245332249494942108011089048163544297351123093950653181721624016797, 1)] ⟨s8, s2, s73, s1094, c1096, c1098, c1106, c1133, trivial⟩ (by decide +kernel)

theorem s1135 : Nat.Prime 12689 := by norm_num

theorem s1136 : Nat.Prime 464809 := by norm_num

set_option maxHeartbeats 0 in
theorem c1137 : Nat.Prime 5577709 :=
  pock_of 5577709 ((5577709 - 1) / fprod [(2, 2), (3, 1), (464809, 1)]) 2 23 [(2, 2), (3, 1), (464809, 1)] ⟨s8, s9, s1136, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1138 : Nat.Prime 4015950481 :=
  pock_of 4015950481 ((4015950481 - 1) / fprod [(2, 4), (3, 2), (5, 1), (5577709, 1)]) 19 32 [(2, 4), (3, 2), (5, 1), (5577709, 1)] ⟨s8, s9, s0, c1137, trivial⟩ (by decide +kernel)

theorem s1139 : Nat.Prime 1033 := by norm_num

set_option maxHeartbeats 0 in
theorem c1140 : Nat.Prime 3721558783517 :=
  pock_of 3721558783517 ((3721558783517 - 1) / fprod [(2, 2), (7, 1), (281, 1), (1033, 1)]) 2 42 [(2, 2), (7, 1), (281, 1), (1033, 1)] ⟨s8, s21, s12, s1139, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1141 : Nat.Prime 1548168453943073 :=
  pock_of 1548168453943073 ((1548168453943073 - 1) / fprod [(2, 5), (13, 1), (3721558783517, 1)]) 3 51 [(2, 5), (13, 1), (3721558783517, 1)] ⟨s8, s44, c1140, trivial⟩ (by decide +kernel)

theorem s1142 : Nat.Prime 1721 := by norm_num

theorem s1143 : Nat.Prime 929 := by norm_num

set_option maxHeartbeats 0 in
theorem c1144 : Nat.Prime 24319363 :=
  pock_of 24319363 ((24319363 - 1) / fprod [(2, 1), (3, 1), (929, 1)]) 3 25 [(2, 1), (3, 1), (929, 1)] ⟨s8, s9, s1143, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1145 : Nat.Prime 147959004493 :=
  pock_of 147959004493 ((147959004493 - 1) / fprod [(2, 2), (3, 2), (13, 2), (24319363, 1)]) 7 38 [(2, 2), (3, 2), (13, 2), (24319363, 1)] ⟨s8, s9, s44, c1144, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1146 : Nat.Prime 11244884341469 :=
  pock_of 11244884341469 ((11244884341469 - 1) / fprod [(2, 2), (19, 1), (147959004493, 1)]) 2 44 [(2, 2), (19, 1), (147959004493, 1)] ⟨s8, s24, c1145, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1147 : Nat.Prime 1354671216616770431 :=
  pock_of 1354671216616770431 ((1354671216616770431 - 1) / fprod [(2, 1), (5, 1), (7, 1), (1721, 1), (11244884341469, 1)]) 11 61 [(2, 1), (5, 1), (7, 1), (1721, 1), (11244884341469, 1)] ⟨s8, s0, s21, s1142, c1146, trivial⟩ (by decide +kernel)

theorem s1148 : Nat.Prime 541 := by norm_num

set_option maxHeartbeats 0 in
theorem c1149 : Nat.Prime 72089131 :=
  pock_of 72089131 ((72089131 - 1) / fprod [(2, 1), (3, 1), (5, 1), (23, 1), (191, 1)]) 7 27 [(2, 1), (3, 1), (5, 1), (23, 1), (191, 1)] ⟨s8, s9, s0, s41, s227, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1150 : Nat.Prime 1569736524131884846051 :=
  pock_of 1569736524131884846051 ((1569736524131884846051 - 1) / fprod [(2, 1), (3, 1), (5, 2), (541, 1), (72089131, 1)]) 2 71 [(2, 1), (3, 1), (5, 2), (541, 1), (72089131, 1)] ⟨s8, s9, s0, s1148, c1149, trivial⟩ (by decide +kernel)

theorem s1151 : Nat.Prime 4937 := by norm_num

theorem s1152 : Nat.Prime 28069 := by norm_num

theorem s1153 : Nat.Prime 997 := by norm_num

theorem s1154 : Nat.Prime 502501 := by norm_num

set_option maxHeartbeats 0 in
theorem c1155 : Nat.Prime 65446505934713669 :=
  pock_of 65446505934713669 ((65446505934713669 - 1) / fprod [(2, 2), (997, 1), (502501, 1)]) 2 56 [(2, 2), (997, 1), (502501, 1)] ⟨s8, s1153, s1154, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1156 : Nat.Prime 3674035950162955950323 :=
  pock_of 3674035950162955950323 ((3674035950162955950323 - 1) / fprod [(2, 1), (28069, 1), (65446505934713669, 1)]) 2 72 [(2, 1), (28069, 1), (65446505934713669, 1)] ⟨s8, s1152, c1155, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1157 : Nat.Prime 399051740690999297588382323 :=
  pock_of 399051740690999297588382323 ((399051740690999297588382323 - 1) / fprod [(2, 1), (11, 1), (4937, 1), (3674035950162955950323, 1)]) 2 89 [(2, 1), (11, 1), (4937, 1), (3674035950162955950323, 1)] ⟨s8, s1, s1151, c1156, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1158 : Nat.Prime 499258036206734628152576271174681362587097496446794734303061050999450542000806887526525440714379958724731054113299325243126038358669281961193129342527906881290560097447 :=
  pock_of 499258036206734628152576271174681362587097496446794734303061050999450542000806887526525440714379958724731054113299325243126038358669281961193129342527906881290560097447 ((499258036206734628152576271174681362587097496446794734303061050999450542000806887526525440714379958724731054113299325243126038358669281961193129342527906881290560097447 - 1) / fprod [(2, 1), (83, 1), (12689, 1), (4015950481, 1), (1548168453943073, 1), (1354671216616770431, 1), (1569736524131884846051, 1), (399051740690999297588382323, 1)]) 5 558 [(2, 1), (83, 1), (12689, 1), (4015950481, 1), (1548168453943073, 1), (1354671216616770431, 1), (1569736524131884846051, 1), (399051740690999297588382323, 1)] ⟨s8, s489, s1135, c1138, c1141, c1147, c1150, c1157, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1159 : Nat.Prime 6989612506894284794136067796445539076219364950255126280242854713992307588011296425371356170001319422146234757586190553403764537021369947456703810795390696338067841364259 :=
  pock_of 6989612506894284794136067796445539076219364950255126280242854713992307588011296425371356170001319422146234757586190553403764537021369947456703810795390696338067841364259 ((6989612506894284794136067796445539076219364950255126280242854713992307588011296425371356170001319422146234757586190553403764537021369947456703810795390696338067841364259 - 1) / fprod [(2, 1), (7, 1), (499258036206734628152576271174681362587097496446794734303061050999450542000806887526525440714379958724731054113299325243126038358669281961193129342527906881290560097447, 1)]) 2 561 [(2, 1), (7, 1), (499258036206734628152576271174681362587097496446794734303061050999450542000806887526525440714379958724731054113299325243126038358669281961193129342527906881290560097447, 1)] ⟨s8, s21, c1158, trivial⟩ (by decide +kernel)

theorem s1160 : Nat.Prime 1447 := by norm_num

theorem s1161 : Nat.Prime 5273 := by norm_num

theorem s1162 : Nat.Prime 84653 := by norm_num

set_option maxHeartbeats 0 in
theorem c1163 : Nat.Prime 21155891461 :=
  pock_of 21155891461 ((21155891461 - 1) / fprod [(2, 2), (3, 1), (5, 1), (11, 1), (1237, 1)]) 2 35 [(2, 2), (3, 1), (5, 1), (11, 1), (1237, 1)] ⟨s8, s9, s0, s1, s180, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1164 : Nat.Prime 2507273551787246201 :=
  pock_of 2507273551787246201 ((2507273551787246201 - 1) / fprod [(2, 3), (5, 2), (7, 1), (84653, 1), (21155891461, 1)]) 3 62 [(2, 3), (5, 2), (7, 1), (84653, 1), (21155891461, 1)] ⟨s8, s0, s21, s1162, c1163, trivial⟩ (by decide +kernel)

theorem s1165 : Nat.Prime 89759 := by norm_num

theorem s1166 : Nat.Prime 101197 := by norm_num

theorem s1167 : Nat.Prime 313 := by norm_num

theorem s1168 : Nat.Prime 28537 := by norm_num

set_option maxHeartbeats 0 in
theorem c1169 : Nat.Prime 197112341756549 :=
  pock_of 197112341756549 ((197112341756549 - 1) / fprod [(2, 2), (31, 1), (313, 1), (28537, 1)]) 2 48 [(2, 2), (31, 1), (313, 1), (28537, 1)] ⟨s8, s2, s1167, s1168, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1170 : Nat.Prime 32227896934314509199914287 :=
  pock_of 32227896934314509199914287 ((32227896934314509199914287 - 1) / fprod [(2, 1), (3, 2), (89759, 1), (101197, 1), (197112341756549, 1)]) 3 85 [(2, 1), (3, 2), (89759, 1), (101197, 1), (197112341756549, 1)] ⟨s8, s9, s1165, s1166, c1169, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1171 : Nat.Prime 3480612868905966993590742997 :=
  pock_of 3480612868905966993590742997 ((3480612868905966993590742997 - 1) / fprod [(2, 2), (3, 3), (32227896934314509199914287, 1)]) 17 92 [(2, 2), (3, 3), (32227896934314509199914287, 1)] ⟨s8, s9, c1170, trivial⟩ (by decide +kernel)

theorem s1172 : Nat.Prime 159191 := by norm_num

set_option maxHeartbeats 0 in
theorem c1173 : Nat.Prime 413896601 :=
  pock_of 413896601 ((413896601 - 1) / fprod [(2, 3), (5, 2), (13, 1), (159191, 1)]) 6 29 [(2, 3), (5, 2), (13, 1), (159191, 1)] ⟨s8, s0, s44, s1172, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1174 : Nat.Prime 35595107687 :=
  pock_of 35595107687 ((35595107687 - 1) / fprod [(2, 1), (43, 1), (413896601, 1)]) 5 36 [(2, 1), (43, 1), (413896601, 1)] ⟨s8, s33, c1173, trivial⟩ (by decide +kernel)

theorem s1175 : Nat.Prime 1163 := by norm_num

set_option maxHeartbeats 0 in
theorem c1176 : Nat.Prime 408682853 :=
  pock_of 408682853 ((408682853 - 1) / fprod [(2, 2), (59, 1), (1163, 1)]) 2 29 [(2, 2), (59, 1), (1163, 1)] ⟨s8, s147, s1175, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1177 : Nat.Prime 102988078957 :=
  pock_of 102988078957 ((102988078957 - 1) / fprod [(2, 2), (3, 2), (7, 1), (408682853, 1)]) 5 37 [(2, 2), (3, 2), (7, 1), (408682853, 1)] ⟨s8, s9, s21, c1176, trivial⟩ (by decide +kernel)

theorem s1178 : Nat.Prime 192557 := by norm_num

set_option maxHeartbeats 0 in
theorem c1179 : Nat.Prime 58711693782053981 :=
  pock_of 58711693782053981 ((58711693782053981 - 1) / fprod [(2, 2), (5, 1), (83, 1), (521, 1), (192557, 1)]) 2 56 [(2, 2), (5, 1), (83, 1), (521, 1), (192557, 1)] ⟨s8, s0, s489, s1075, s1178, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1180 : Nat.Prime 199750279 :=
  pock_of 199750279 ((199750279 - 1) / fprod [(2, 1), (3, 1), (7, 1), (13, 1), (41, 1)]) 3 28 [(2, 1), (3, 1), (7, 1), (13, 1), (41, 1)] ⟨s8, s9, s21, s44, s52, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1181 : Nat.Prime 445443122171 :=
  pock_of 445443122171 ((445443122171 - 1) / fprod [(2, 1), (5, 1), (223, 1), (199750279, 1)]) 2 39 [(2, 1), (5, 1), (223, 1), (199750279, 1)] ⟨s8, s0, s872, c1180, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1182 : Nat.Prime 890886244343 :=
  pock_of 890886244343 ((890886244343 - 1) / fprod [(2, 1), (445443122171, 1)]) 5 40 [(2, 1), (445443122171, 1)] ⟨s8, c1181, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1183 : Nat.Prime 208677961 :=
  pock_of 208677961 ((208677961 - 1) / fprod [(2, 3), (3, 2), (5, 1), (53, 1)]) 13 28 [(2, 3), (3, 2), (5, 1), (53, 1)] ⟨s8, s9, s0, s83, trivial⟩ (by decide +kernel)

theorem s1184 : Nat.Prime 462571 := by norm_num

theorem s1185 : Nat.Prime 4363 := by norm_num

theorem s1186 : Nat.Prime 128399 := by norm_num

set_option maxHeartbeats 0 in
theorem c1187 : Nat.Prime 83459351 :=
  pock_of 83459351 ((83459351 - 1) / fprod [(2, 1), (5, 2), (13, 1), (128399, 1)]) 17 27 [(2, 1), (5, 2), (13, 1), (128399, 1)] ⟨s8, s0, s44, s1186, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1188 : Nat.Prime 92306042207 :=
  pock_of 92306042207 ((92306042207 - 1) / fprod [(2, 1), (7, 1), (79, 1), (83459351, 1)]) 5 37 [(2, 1), (7, 1), (79, 1), (83459351, 1)] ⟨s8, s21, s3, c1187, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1189 : Nat.Prime 805462524298283 :=
  pock_of 805462524298283 ((805462524298283 - 1) / fprod [(2, 1), (4363, 1), (92306042207, 1)]) 2 50 [(2, 1), (4363, 1), (92306042207, 1)] ⟨s8, s1185, c1188, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1190 : Nat.Prime 5216170474580534918303 :=
  pock_of 5216170474580534918303 ((5216170474580534918303 - 1) / fprod [(2, 1), (7, 1), (462571, 1), (805462524298283, 1)]) 7 73 [(2, 1), (7, 1), (462571, 1), (805462524298283, 1)] ⟨s8, s21, s1184, c1189, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1191 : Nat.Prime 744777001959211878389743715248139593694065859594297469305503 :=
  pock_of 744777001959211878389743715248139593694065859594297469305503 ((744777001959211878389743715248139593694065859594297469305503 - 1) / fprod [(2, 1), (3, 1), (11, 1), (208677961, 1), (5216170474580534918303, 1)]) 6 199 [(2, 1), (3, 1), (11, 1), (208677961, 1), (5216170474580534918303, 1)] ⟨s8, s9, s1, c1183, c1190, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1192 : Nat.Prime 81221780283607907978084516235305463517593213095662894148822445458974460583949 :=
  pock_of 81221780283607907978084516235305463517593213095662894148822445458974460583949 ((81221780283607907978084516235305463517593213095662894148822445458974460583949 - 1) / fprod [(2, 2), (3, 1), (101, 2), (890886244343, 1), (744777001959211878389743715248139593694065859594297469305503, 1)]) 2 256 [(2, 2), (3, 1), (101, 2), (890886244343, 1), (744777001959211878389743715248139593694065859594297469305503, 1)] ⟨s8, s9, s32, c1182, c1191, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1193 : Nat.Prime 279701222889884357696979238733080555468593915164779480982742335744563869148556283977543778952950463518157283654284337 :=
  pock_of 279701222889884357696979238733080555468593915164779480982742335744563869148556283977543778952950463518157283654284337 ((279701222889884357696979238733080555468593915164779480982742335744563869148556283977543778952950463518157283654284337 - 1) / fprod [(2, 4), (35595107687, 1), (102988078957, 1), (58711693782053981, 1), (81221780283607907978084516235305463517593213095662894148822445458974460583949, 1)]) 3 387 [(2, 4), (35595107687, 1), (102988078957, 1), (58711693782053981, 1), (81221780283607907978084516235305463517593213095662894148822445458974460583949, 1)] ⟨s8, c1174, c1177, c1179, c1192, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c1194 : Nat.Prime 2942626865402493898331284542303571951088352644057408163982241834590761494552755795081340947570555476723564832943786222982984870085996747879272304344859483158326560986166523 :=
  pock_of 2942626865402493898331284542303571951088352644057408163982241834590761494552755795081340947570555476723564832943786222982984870085996747879272304344859483158326560986166523 ((2942626865402493898331284542303571951088352644057408163982241834590761494552755795081340947570555476723564832943786222982984870085996747879272304344859483158326560986166523 - 1) / fprod [(2, 1), (79, 1), (1447, 1), (5273, 1), (2507273551787246201, 1), (3480612868905966993590742997, 1), (279701222889884357696979238733080555468593915164779480982742335744563869148556283977543778952950463518157283654284337, 1)]) 2 570 [(2, 1), (79, 1), (1447, 1), (5273, 1), (2507273551787246201, 1), (3480612868905966993590742997, 1), (279701222889884357696979238733080555468593915164779480982742335744563869148556283977543778952950463518157283654284337, 1)] ⟨s8, s3, s1160, s1161, c1164, c1171, c1193, trivial⟩ (by decide +kernel)


-- The primes p_0 ⋯ p_(n-1) + c

set_option maxHeartbeats 0 in
theorem top0 : (Qf 0 + Wc.getD 0 0).Prime := by
  rw [Qf_eq 0 (by norm_num), show Ql P 0 1 + Wc.getD 0 0 = 5 by decide +kernel]
  exact s0

set_option maxHeartbeats 0 in
theorem top1 : (Qf 1 + Wc.getD 1 0).Prime := by
  rw [Qf_eq 1 (by norm_num), show Ql P 1 1 + Wc.getD 1 0 = 11 by decide +kernel]
  exact s1

set_option maxHeartbeats 0 in
theorem top2 : (Qf 2 + Wc.getD 2 0).Prime := by
  rw [Qf_eq 2 (by norm_num), show Ql P 2 1 + Wc.getD 2 0 = 31 by decide +kernel]
  exact s2

set_option maxHeartbeats 0 in
theorem top3 : (Qf 3 + Wc.getD 3 0).Prime := by
  rw [Qf_eq 3 (by norm_num), show Ql P 3 1 + Wc.getD 3 0 = 79 by decide +kernel]
  exact s3

set_option maxHeartbeats 0 in
theorem top4 : (Qf 4 + Wc.getD 4 0).Prime := by
  rw [Qf_eq 4 (by norm_num), show Ql P 4 1 + Wc.getD 4 0 = 331 by decide +kernel]
  exact s4

set_option maxHeartbeats 0 in
theorem top5 : (Qf 5 + Wc.getD 5 0).Prime := by
  rw [Qf_eq 5 (by norm_num), show Ql P 5 1 + Wc.getD 5 0 = 2531 by decide +kernel]
  exact s5

set_option maxHeartbeats 0 in
theorem top6 : (Qf 6 + Wc.getD 6 0).Prime := by
  rw [Qf_eq 6 (by norm_num), show Ql P 6 1 + Wc.getD 6 0 = 30319 by decide +kernel]
  exact s6

set_option maxHeartbeats 0 in
theorem top7 : (Qf 7 + Wc.getD 7 0).Prime := by
  rw [Qf_eq 7 (by norm_num), show Ql P 7 1 + Wc.getD 7 0 = 511061 by decide +kernel]
  exact s7

set_option maxHeartbeats 0 in
theorem top8 : (Qf 8 + Wc.getD 8 0).Prime := by
  rw [Qf_eq 8 (by norm_num), show Ql P 8 1 + Wc.getD 8 0 = 9700357 by decide +kernel]
  exact c11

set_option maxHeartbeats 0 in
theorem top9 : (Qf 9 + Wc.getD 9 0).Prime := by
  rw [Qf_eq 9 (by norm_num), show Ql P 9 1 + Wc.getD 9 0 = 223093769 by decide +kernel]
  exact c14

set_option maxHeartbeats 0 in
theorem top10 : (Qf 10 + Wc.getD 10 0).Prime := by
  rw [Qf_eq 10 (by norm_num), show Ql P 10 1 + Wc.getD 10 0 = 6469694377 by decide +kernel]
  exact c17

set_option maxHeartbeats 0 in
theorem top11 : (Qf 11 + Wc.getD 11 0).Prime := by
  rw [Qf_eq 11 (by norm_num), show Ql P 11 1 + Wc.getD 11 0 = 200560491721 by decide +kernel]
  exact c20

set_option maxHeartbeats 0 in
theorem top12 : (Qf 12 + Wc.getD 12 0).Prime := by
  rw [Qf_eq 12 (by norm_num), show Ql P 12 1 + Wc.getD 12 0 = 7420738139279 by decide +kernel]
  exact c28

set_option maxHeartbeats 0 in
theorem top13 : (Qf 13 + Wc.getD 13 0).Prime := by
  rw [Qf_eq 13 (by norm_num), show Ql P 13 1 + Wc.getD 13 0 = 304250263529059 by decide +kernel]
  exact c31

set_option maxHeartbeats 0 in
theorem top14 : (Qf 14 + Wc.getD 14 0).Prime := by
  rw [Qf_eq 14 (by norm_num), show Ql P 14 1 + Wc.getD 14 0 = 13082761331672803 by decide +kernel]
  exact c37

set_option maxHeartbeats 0 in
theorem top15 : (Qf 15 + Wc.getD 15 0).Prime := by
  rw [Qf_eq 15 (by norm_num), show Ql P 15 1 + Wc.getD 15 0 = 614889782588494961 by decide +kernel]
  exact c40

set_option maxHeartbeats 0 in
theorem top16 : (Qf 16 + Wc.getD 16 0).Prime := by
  rw [Qf_eq 16 (by norm_num), show Ql P 16 1 + Wc.getD 16 0 = 32589158477190052459 by decide +kernel]
  exact c43

set_option maxHeartbeats 0 in
theorem top17 : (Qf 17 + Wc.getD 17 0).Prime := by
  rw [Qf_eq 17 (by norm_num), show Ql P 17 1 + Wc.getD 17 0 = 1922760350154212643889 by decide +kernel]
  exact c51

set_option maxHeartbeats 0 in
theorem top18 : (Qf 18 + Wc.getD 18 0).Prime := by
  rw [Qf_eq 18 (by norm_num), show Ql P 18 1 + Wc.getD 18 0 = 117288381359406970988027 by decide +kernel]
  exact c58

set_option maxHeartbeats 0 in
theorem top19 : (Qf 19 + Wc.getD 19 0).Prime := by
  rw [Qf_eq 19 (by norm_num), show Ql P 19 1 + Wc.getD 19 0 = 7858321551080267055884131 by decide +kernel]
  exact c63

set_option maxHeartbeats 0 in
theorem top20 : (Qf 20 + Wc.getD 20 0).Prime := by
  rw [Qf_eq 20 (by norm_num), show Ql P 20 1 + Wc.getD 20 0 = 557940830126698960967422909 by decide +kernel]
  exact c67

set_option maxHeartbeats 0 in
theorem top21 : (Qf 21 + Wc.getD 21 0).Prime := by
  rw [Qf_eq 21 (by norm_num), show Ql P 21 1 + Wc.getD 21 0 = 40729680599249024150621331133 by decide +kernel]
  exact c78

set_option maxHeartbeats 0 in
theorem top22 : (Qf 22 + Wc.getD 22 0).Prime := by
  rw [Qf_eq 22 (by norm_num), show Ql P 22 1 + Wc.getD 22 0 = 3217644767340672907899084562679 by decide +kernel]
  exact c86

set_option maxHeartbeats 0 in
theorem top23 : (Qf 23 + Wc.getD 23 0).Prime := by
  rw [Qf_eq 23 (by norm_num), show Ql P 23 1 + Wc.getD 23 0 = 267064515689275851355624018015129 by decide +kernel]
  exact c94

set_option maxHeartbeats 0 in
theorem top24 : (Qf 24 + Wc.getD 24 0).Prime := by
  rw [Qf_eq 24 (by norm_num), show Ql P 24 1 + Wc.getD 24 0 = 23768741896345550770650537601368689 by decide +kernel]
  exact c99

set_option maxHeartbeats 0 in
theorem top25 : (Qf 25 + Wc.getD 25 0).Prime := by
  rw [Qf_eq 25 (by norm_num), show Ql P 25 1 + Wc.getD 25 0 = 2305567963945518424753102147331769301 by decide +kernel]
  exact c104

set_option maxHeartbeats 0 in
theorem top26 : (Qf 26 + Wc.getD 26 0).Prime := by
  rw [Qf_eq 26 (by norm_num), show Ql P 26 1 + Wc.getD 26 0 = 232862364358497360900063316880507374297 by decide +kernel]
  exact c112

set_option maxHeartbeats 0 in
theorem top27 : (Qf 27 + Wc.getD 27 0).Prime := by
  rw [Qf_eq 27 (by norm_num), show Ql P 27 1 + Wc.getD 27 0 = 23984823528925228172706521638692258410869 by decide +kernel]
  exact c119

set_option maxHeartbeats 0 in
theorem top28 : (Qf 28 + Wc.getD 28 0).Prime := by
  rw [Qf_eq 28 (by norm_num), show Ql P 28 1 + Wc.getD 28 0 = 2566376117594999414479597815340071648406351 by decide +kernel]
  exact c126

set_option maxHeartbeats 0 in
theorem top29 : (Qf 29 + Wc.getD 29 0).Prime := by
  rw [Qf_eq 29 (by norm_num), show Ql P 29 1 + Wc.getD 29 0 = 279734996817854936178276161872067809675026271 by decide +kernel]
  exact c131

set_option maxHeartbeats 0 in
theorem top30 : (Qf 30 + Wc.getD 30 0).Prime := by
  rw [Qf_eq 30 (by norm_num), show Ql P 30 1 + Wc.getD 30 0 = 31610054640417607788145206291543662493274719629 by decide +kernel]
  exact c139

set_option maxHeartbeats 0 in
theorem top31 : (Qf 31 + Wc.getD 31 0).Prime := by
  rw [Qf_eq 31 (by norm_num), show Ql P 31 1 + Wc.getD 31 0 = 4014476939333036189094441199026045136645885265939 by decide +kernel]
  exact c152

set_option maxHeartbeats 0 in
theorem top32 : (Qf 32 + Wc.getD 32 0).Prime := by
  rw [Qf_eq 32 (by norm_num), show Ql P 32 1 + Wc.getD 32 0 = 525896479052627740771371797072411912900610967474961 by decide +kernel]
  exact c164

set_option maxHeartbeats 0 in
theorem top33 : (Qf 33 + Wc.getD 33 0).Prime := by
  rw [Qf_eq 33 (by norm_num), show Ql P 33 1 + Wc.getD 33 0 = 72047817630210000485677936198920432067383702541031299 by decide +kernel]
  exact c178

set_option maxHeartbeats 0 in
theorem top34 : (Qf 34 + Wc.getD 34 0).Prime := by
  rw [Qf_eq 34 (by norm_num), show Ql P 34 1 + Wc.getD 34 0 = 10014646650599190067509233131649940057366334653200455589 by decide +kernel]
  exact c187

set_option maxHeartbeats 0 in
theorem top35 : (Qf 35 + Wc.getD 35 0).Prime := by
  rw [Qf_eq 35 (by norm_num), show Ql P 35 1 + Wc.getD 35 0 = 1492182350939279320058875736615841068547583863326864557741 by decide +kernel]
  exact c196

set_option maxHeartbeats 0 in
theorem top36 : (Qf 36 + Wc.getD 36 0).Prime := by
  rw [Qf_eq 36 (by norm_num), show Ql P 36 1 + Wc.getD 36 0 = 225319534991831177328890236228992001350685163362356544134457 by decide +kernel]
  exact c205

set_option maxHeartbeats 0 in
theorem top37 : (Qf 37 + Wc.getD 37 0).Prime := by
  rw [Qf_eq 37 (by norm_num), show Ql P 37 1 + Wc.getD 37 0 = 35375166993717494840635767087951744212057570647889977422459373 by decide +kernel]
  exact c217

set_option maxHeartbeats 0 in
theorem top38 : (Qf 38 + Wc.getD 38 0).Prime := by
  rw [Qf_eq 38 (by norm_num), show Ql P 38 1 + Wc.getD 38 0 = 5766152219975951659023630035336134306565384015606066319856109057 by decide +kernel]
  exact c225

set_option maxHeartbeats 0 in
theorem top39 : (Qf 39 + Wc.getD 39 0).Prime := by
  rw [Qf_eq 39 (by norm_num), show Ql P 39 1 + Wc.getD 39 0 = 962947420735983927056946215901134429196419130606213075415963595243 by decide +kernel]
  exact c239

set_option maxHeartbeats 0 in
theorem top40 : (Qf 40 + Wc.getD 40 0).Prime := by
  rw [Qf_eq 40 (by norm_num), show Ql P 40 1 + Wc.getD 40 0 = 166589903787325219380851695350896256250980509594874862046961684062921 by decide +kernel]
  exact c258

set_option maxHeartbeats 0 in
theorem top41 : (Qf 41 + Wc.getD 41 0).Prime := by
  rw [Qf_eq 41 (by norm_num), show Ql P 41 1 + Wc.getD 41 0 = 29819592777931214269172453467810429868925511217482600306406141434190851 by decide +kernel]
  exact c267

set_option maxHeartbeats 0 in
theorem top42 : (Qf 42 + Wc.getD 42 0).Prime := by
  rw [Qf_eq 42 (by norm_num), show Ql P 42 1 + Wc.getD 42 0 = 5397346292805549782720214077673687806275517530364350655459511599582654591 by decide +kernel]
  exact c285

set_option maxHeartbeats 0 in
theorem top43 : (Qf 43 + Wc.getD 43 0).Prime := by
  rw [Qf_eq 43 (by norm_num), show Ql P 43 1 + Wc.getD 43 0 = 1030893141925860008499560888835674370998623848299590975192766715520279388641 by decide +kernel]
  exact c301

set_option maxHeartbeats 0 in
theorem top44 : (Qf 44 + Wc.getD 44 0).Prime := by
  rw [Qf_eq 44 (by norm_num), show Ql P 44 1 + Wc.getD 44 0 = 198962376391690981640415251545285153602734402721821058212203976095413910621717 by decide +kernel]
  exact c313

set_option maxHeartbeats 0 in
theorem top45 : (Qf 45 + Wc.getD 45 0).Prime := by
  rw [Qf_eq 45 (by norm_num), show Ql P 45 1 + Wc.getD 45 0 = 39195588149163123383161804554421175259738677336198748467804183290796540382837287 by decide +kernel]
  exact c324

set_option maxHeartbeats 0 in
theorem top46 : (Qf 46 + Wc.getD 46 0).Prime := by
  rw [Qf_eq 46 (by norm_num), show Ql P 46 1 + Wc.getD 46 0 = 7799922041683461553249199106329813876687996789903550945093032474868511536164765587 by decide +kernel]
  exact c346

set_option maxHeartbeats 0 in
theorem top47 : (Qf 47 + Wc.getD 47 0).Prime := by
  rw [Qf_eq 47 (by norm_num), show Ql P 47 1 + Wc.getD 47 0 = 1645783550795210387735581011435590727981167322669649249414629852197255934130751921531 by decide +kernel]
  exact c368

set_option maxHeartbeats 0 in
theorem top48 : (Qf 48 + Wc.getD 48 0).Prime := by
  rw [Qf_eq 48 (by norm_num), show Ql P 48 1 + Wc.getD 48 0 = 367009731827331916465034565550136732339800312955331782619462457039988073311157667274447 by decide +kernel]
  exact c377

set_option maxHeartbeats 0 in
theorem top49 : (Qf 49 + Wc.getD 49 0).Prime := by
  rw [Qf_eq 49 (by norm_num), show Ql P 49 1 + Wc.getD 49 0 = 83311209124804345037562846379881038241134671040860314654617977748077292641632790457397169 by decide +kernel]
  exact c400

set_option maxHeartbeats 0 in
theorem top50 : (Qf 50 + Wc.getD 50 0).Prime := by
  rw [Qf_eq 50 (by norm_num), show Ql P 50 1 + Wc.getD 50 0 = 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729803333 by decide +kernel]
  exact c418

set_option maxHeartbeats 0 in
theorem top51 : (Qf 51 + Wc.getD 51 0).Prime := by
  rw [Qf_eq 51 (by norm_num), show Ql P 51 1 + Wc.getD 51 0 = 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029521869 by decide +kernel]
  exact c435

set_option maxHeartbeats 0 in
theorem top52 : (Qf 52 + Wc.getD 52 0).Prime := by
  rw [Qf_eq 52 (by norm_num), show Ql P 52 1 + Wc.getD 52 0 = 1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255042028251 by decide +kernel]
  exact c452

set_option maxHeartbeats 0 in
theorem top53 : (Qf 53 + Wc.getD 53 0).Prime := by
  rw [Qf_eq 53 (by norm_num), show Ql P 53 1 + Wc.getD 53 0 = 256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112567297 by decide +kernel]
  exact c469

set_option maxHeartbeats 0 in
theorem top54 : (Qf 54 + Wc.getD 54 0).Prime := by
  rw [Qf_eq 54 (by norm_num), show Ql P 54 1 + Wc.getD 54 0 = 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234548473 by decide +kernel]
  exact c486

set_option maxHeartbeats 0 in
theorem top55 : (Qf 55 + Wc.getD 55 0).Prime := by
  rw [Qf_eq 55 (by norm_num), show Ql P 55 1 + Wc.getD 55 0 = 16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011246190311 by decide +kernel]
  exact c506

set_option maxHeartbeats 0 in
theorem top56 : (Qf 56 + Wc.getD 56 0).Prime := by
  rw [Qf_eq 56 (by norm_num), show Ql P 56 1 + Wc.getD 56 0 = 4343825573072363215565699965702960859395702691913457985649917484000586881515424606782330843435957697980323 by decide +kernel]
  exact c534

set_option maxHeartbeats 0 in
theorem top57 : (Qf 57 + Wc.getD 57 0).Prime := by
  rw [Qf_eq 57 (by norm_num), show Ql P 57 1 + Wc.getD 57 0 = 1168489079156465704987173290774096471177444024124720198139827803196157871127649219224446996884272620699121077 by decide +kernel]
  exact c564

set_option maxHeartbeats 0 in
theorem top58 : (Qf 58 + Wc.getD 58 0).Prime := by
  rw [Qf_eq 58 (by norm_num), show Ql P 58 1 + Wc.getD 58 0 = 316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438776769 by decide +kernel]
  exact c585

set_option maxHeartbeats 0 in
theorem top59 : (Qf 59 + Wc.getD 59 0).Prime := by
  rw [Qf_eq 59 (by norm_num), show Ql P 59 1 + Wc.getD 59 0 = 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473243237 by decide +kernel]
  exact c604

set_option maxHeartbeats 0 in
theorem top60 : (Qf 60 + Wc.getD 60 0).Prime := by
  rw [Qf_eq 60 (by norm_num), show Ql P 60 1 + Wc.getD 60 0 = 24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066943039637 by decide +kernel]
  exact c615

set_option maxHeartbeats 0 in
theorem top61 : (Qf 61 + Wc.getD 61 0).Prime := by
  rw [Qf_eq 61 (by norm_num), show Ql P 61 1 + Wc.getD 61 0 = 6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839605209 by decide +kernel]
  exact c641

set_option maxHeartbeats 0 in
theorem top62 : (Qf 62 + Wc.getD 62 0).Prime := by
  rw [Qf_eq 62 (by norm_num), show Ql P 62 1 + Wc.getD 62 0 = 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959731447 by decide +kernel]
  exact c676

set_option maxHeartbeats 0 in
theorem top63 : (Qf 63 + Wc.getD 63 0).Prime := by
  rw [Qf_eq 63 (by norm_num), show Ql P 63 1 + Wc.getD 63 0 = 627440385707582426053018125484090845262177494922473844946893937672054123806336803541937264773086545786776463753253544356553 by decide +kernel]
  exact c689

set_option maxHeartbeats 0 in
theorem top64 : (Qf 64 + Wc.getD 64 0).Prime := by
  rw [Qf_eq 64 (by norm_num), show Ql P 64 1 + Wc.getD 64 0 = 195133959955058134502488637025552252876537200920889365778484014616008832503770745901542489344429915739687480227261852231907893 by decide +kernel]
  exact c705

set_option maxHeartbeats 0 in
theorem top65 : (Qf 65 + Wc.getD 65 0).Prime := by
  rw [Qf_eq 65 (by norm_num), show Ql P 65 1 + Wc.getD 65 0 = 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531460669 by decide +kernel]
  exact c729

set_option maxHeartbeats 0 in
theorem top66 : (Qf 66 + Wc.getD 66 0).Prime := by
  rw [Qf_eq 66 (by norm_num), show Ql P 66 1 + Wc.getD 66 0 = 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284400135119 by decide +kernel]
  exact c750

set_option maxHeartbeats 0 in
theorem top67 : (Qf 67 + Wc.getD 67 0).Prime := by
  rw [Qf_eq 67 (by norm_num), show Ql P 67 1 + Wc.getD 67 0 = 6408618978071972467109041692977377947361419109761187605191204559105169094422546906281089567965658301640092918433248067534136392521347 by decide +kernel]
  exact c769

set_option maxHeartbeats 0 in
theorem top68 : (Qf 68 + Wc.getD 68 0).Prime := by
  rw [Qf_eq 68 (by norm_num), show Ql P 68 1 + Wc.getD 68 0 = 2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186654009 by decide +kernel]
  exact c787

set_option maxHeartbeats 0 in
theorem top69 : (Qf 69 + Wc.getD 69 0).Prime := by
  rw [Qf_eq 69 (by norm_num), show Ql P 69 1 + Wc.getD 69 0 = 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699659523 by decide +kernel]
  exact c815

set_option maxHeartbeats 0 in
theorem top70 : (Qf 70 + Wc.getD 70 0).Prime := by
  rw [Qf_eq 70 (by norm_num), show Ql P 70 1 + Wc.getD 70 0 = 261546705642188677527611215060743478325487449257450867559845540208082579687704696223087912212929304531286298200244292923511657074872113523461 by decide +kernel]
  exact c848

set_option maxHeartbeats 0 in
theorem top71 : (Qf 71 + Wc.getD 71 0).Prime := by
  rw [Qf_eq 71 (by norm_num), show Ql P 71 1 + Wc.getD 71 0 = 92325987091692603167246758916442447848897069587880156248625475693453150629759757766750033011164044499544063264686235401999614947429856005781801 by decide +kernel]
  exact c879

set_option maxHeartbeats 0 in
theorem top72 : (Qf 72 + Wc.getD 72 0).Prime := by
  rw [Qf_eq 72 (by norm_num), show Ql P 72 1 + Wc.getD 72 0 = 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017953497 by decide +kernel]
  exact c901

set_option maxHeartbeats 0 in
theorem top73 : (Qf 73 + Wc.getD 73 0).Prime := by
  rw [Qf_eq 73 (by norm_num), show Ql P 73 1 + Wc.getD 73 0 = 12164225777291775545094262227518041831435735609411974226225152299039532954922737365042617099319896354948428967312205572919655268168725818308532804869 by decide +kernel]
  exact c928

set_option maxHeartbeats 0 in
theorem top74 : (Qf 74 + Wc.getD 74 0).Prime := by
  rw [Qf_eq 74 (by norm_num), show Ql P 74 1 + Wc.getD 74 0 = 4537256214929832278320159810864229603125529382310666386381981807541745792186181037160896178046321340395764004807452678699031415026934730229082521704197 by decide +kernel]
  exact c957

set_option maxHeartbeats 0 in
theorem top75 : (Qf 75 + Wc.getD 75 0).Prime := by
  rw [Qf_eq 75 (by norm_num), show Ql P 75 1 + Wc.getD 75 0 = 1719620105458406433483340568317543019584575635895742560438771105058321655238562613083979651479555788009994557822024565226932906295208262756822275664687229 by decide +kernel]
  exact c980

set_option maxHeartbeats 0 in
theorem top76 : (Qf 76 + Wc.getD 76 0).Prime := by
  rw [Qf_eq 76 (by norm_num), show Ql P 76 1 + Wc.getD 76 0 = 658614500390569664024119437665618976500892468548069400648049333237337193956369480811164206516669866807827915645835408481915303111064764635862931579195107483 by decide +kernel]
  exact c1003

set_option maxHeartbeats 0 in
theorem top77 : (Qf 77 + Wc.getD 77 0).Prime := by
  rw [Qf_eq 77 (by norm_num), show Ql P 77 1 + Wc.getD 77 0 = 256201040651931599305382461251925781858847170265198996852091190629324168449027728035542876334984578188245059186229973899465052910204193443350680384306795435691 by decide +kernel]
  exact c1036

set_option maxHeartbeats 0 in
theorem top78 : (Qf 78 + Wc.getD 78 0).Prime := by
  rw [Qf_eq 78 (by norm_num), show Ql P 78 1 + Wc.getD 78 0 = 101711813138816844924236837117014535397962326595284001750280202679841694874264008030110521904988877540733288496933299638087626005351064797010220112569797364483071 by decide +kernel]
  exact c1066

set_option maxHeartbeats 0 in
theorem top79 : (Qf 79 + Wc.getD 79 0).Prime := by
  rw [Qf_eq 79 (by norm_num), show Ql P 79 1 + Wc.getD 79 0 = 40786437068665554814618971683922828694582892964708884701862361274616519644579867220074319283900539893834048687270253154873138028145776983601098265140488742775801759 by decide +kernel]
  exact c1093

set_option maxHeartbeats 0 in
theorem top80 : (Qf 80 + Wc.getD 80 0).Prime := by
  rw [Qf_eq 80 (by norm_num), show Ql P 80 1 + Wc.getD 80 0 = 16681652761084211919179159418724436936084403222565933843061705761318156534633165693010396587115320816578125913093533540343113453511622786292849190442459895794911770063 by decide +kernel]
  exact c1134

set_option maxHeartbeats 0 in
theorem top81 : (Qf 81 + Wc.getD 81 0).Prime := by
  rw [Qf_eq 81 (by norm_num), show Ql P 81 1 + Wc.getD 81 0 = 6989612506894284794136067796445539076219364950255126280242854713992307588011296425371356170001319422146234757586190553403764537021369947456703810795390696338067841364259 by decide +kernel]
  exact c1159

set_option maxHeartbeats 0 in
theorem top82 : (Qf 82 + Wc.getD 82 0).Prime := by
  rw [Qf_eq 82 (by norm_num), show Ql P 82 1 + Wc.getD 82 0 = 2942626865402493898331284542303571951088352644057408163982241834590761494552755795081340947570555476723564832943786222982984870085996747879272304344859483158326560986166523 by decide +kernel]
  exact c1194


theorem top (n : ℕ) (hn : n ≤ 82) : (Qf n + Wc.getD n 0).Prime :=
  match n, hn with
  | 0, _ => top0
  | 1, _ => top1
  | 2, _ => top2
  | 3, _ => top3
  | 4, _ => top4
  | 5, _ => top5
  | 6, _ => top6
  | 7, _ => top7
  | 8, _ => top8
  | 9, _ => top9
  | 10, _ => top10
  | 11, _ => top11
  | 12, _ => top12
  | 13, _ => top13
  | 14, _ => top14
  | 15, _ => top15
  | 16, _ => top16
  | 17, _ => top17
  | 18, _ => top18
  | 19, _ => top19
  | 20, _ => top20
  | 21, _ => top21
  | 22, _ => top22
  | 23, _ => top23
  | 24, _ => top24
  | 25, _ => top25
  | 26, _ => top26
  | 27, _ => top27
  | 28, _ => top28
  | 29, _ => top29
  | 30, _ => top30
  | 31, _ => top31
  | 32, _ => top32
  | 33, _ => top33
  | 34, _ => top34
  | 35, _ => top35
  | 36, _ => top36
  | 37, _ => top37
  | 38, _ => top38
  | 39, _ => top39
  | 40, _ => top40
  | 41, _ => top41
  | 42, _ => top42
  | 43, _ => top43
  | 44, _ => top44
  | 45, _ => top45
  | 46, _ => top46
  | 47, _ => top47
  | 48, _ => top48
  | 49, _ => top49
  | 50, _ => top50
  | 51, _ => top51
  | 52, _ => top52
  | 53, _ => top53
  | 54, _ => top54
  | 55, _ => top55
  | 56, _ => top56
  | 57, _ => top57
  | 58, _ => top58
  | 59, _ => top59
  | 60, _ => top60
  | 61, _ => top61
  | 62, _ => top62
  | 63, _ => top63
  | 64, _ => top64
  | 65, _ => top65
  | 66, _ => top66
  | 67, _ => top67
  | 68, _ => top68
  | 69, _ => top69
  | 70, _ => top70
  | 71, _ => top71
  | 72, _ => top72
  | 73, _ => top73
  | 74, _ => top74
  | 75, _ => top75
  | 76, _ => top76
  | 77, _ => top77
  | 78, _ => top78
  | 79, _ => top79
  | 80, _ => top80
  | 81, _ => top81
  | 82, _ => top82
  | n + 83, h => absurd h (by omega)

end PfA38771

theorem OMA.solution : OMA.R_OeisA38771_conjecture2_R1_H1_R1.H1 := by
  intro n hn
  have hw := PfA38771.wB_ok
  simp only [PfA38771.wB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, List.all_eq_true,
    List.mem_range] at hw
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw n (by omega)
  refine ⟨PfA38771.Wc.getD n 0, h1,
    Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h4) h2 h3, ?_, ?_⟩
  · rw [PfA38771.prod_nth n hn]
    exact PfA38771.top n hn
  · rw [PfA38771.nth_P n (by omega)]
    exact h5
