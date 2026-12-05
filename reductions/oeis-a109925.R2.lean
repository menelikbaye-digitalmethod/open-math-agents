import OMAStatements.S_oeis_a109925

/-!
# A prime-divisor sieve for the Erdős prime-difference conjecture

For each candidate n, every positive power of two below n must leave a prime
difference. If the powers through 2^e cover every nonzero residue modulo p,
then p divides n whenever n exceeds 2^e + p.

The proof first forces divisibility by 3, 5, 11 and 13. A finite check of the
odd multiples of their product rules out candidates up to the cutoff for 19.
Repeating with 19, 29 and 37 proves the seven-term list through one trillion.
Each exclusion exhibits a proper divisor of a particular difference, or a
difference below two. Known numerical searches extend well past this bound.

Above the bound, a candidate is an odd multiple of 43,730,115 and cannot be a
perfect power. Modulo 7 it is either zero or a quadratic nonresidue, giving
the two remaining hypotheses.
-/

namespace OMA.R_oeis_a109925_R2

private theorem dvd_difference {p a b : Nat} (hab : a % p = b % p) : p ∣ a - b := by
  have ha := Nat.mod_add_div a p
  have hb := Nat.mod_add_div b p
  refine ⟨a / p - b / p, ?_⟩
  rw [Nat.mul_sub]
  omega

section Sieve

variable {n : Nat}
variable (hc : ∀ k : Nat, 1 ≤ k → 2 ^ k < n →
  2 ≤ n - 2 ^ k ∧ ∀ d : Nat, d ∣ n - 2 ^ k → 1 < d → d = n - 2 ^ k)

include hc

/-- If the first e powers cover every nonzero residue, their primality
differences force the modulus to divide n once the differences exceed it. -/
theorem forced_divisor {p e : Nat} (hp : 1 < p)
    (hlarge : 2 ^ e + p < n)
    (hcover : ∀ r : Fin p, r.val = 0 ∨
      ((List.range e).any fun j => 2 ^ (j + 1) % p == r.val) = true) : p ∣ n := by
  have hr := hcover ⟨n % p, Nat.mod_lt _ (by omega)⟩
  rcases hr with hz | hr
  · exact Nat.dvd_of_mod_eq_zero hz
  · obtain ⟨j, hj, hpow⟩ := List.any_eq_true.mp hr
    have hj' := List.mem_range.mp hj
    have hsmall := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ e by omega)
    have hd : p ∣ n - 2 ^ (j + 1) := dvd_difference (beq_iff_eq.mp hpow).symm
    have := (hc (j + 1) (by omega) (by omega)).2 p hd hp
    omega

/-- The factor (a-2) in a^k - 2^k excludes every base a ≥ 4. -/
theorem no_large_base_power {a k : Nat} (ha : 4 ≤ a) (hk : 2 ≤ k) :
    n ≠ a ^ k := by
  rintro rfl
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
  have factor (j : Nat) : ∃ t, (2+s)^j = 2^j + s*t ∧ (2 ≤ j → 2 ≤ t) := by
    induction j with
    | zero => exact ⟨0, by simp, by omega⟩
    | succ j ih =>
      obtain ⟨t, ht, _⟩ := ih
      refine ⟨2^j + (2+s)*t, ?_, ?_⟩
      · simp only [Nat.pow_succ, ht]
        grind
      · intro hj
        have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j by omega)
        omega
  obtain ⟨t, h, ht⟩ := factor k
  have ht' := ht hk
  have hs : 1 < s := by omega
  have hst : s < s*t := by
    have := Nat.mul_lt_mul_of_pos_left (show 1 < t by omega) (show 0<s by omega)
    simpa using this
  have hgap : (2+s)^k - 2^k = s*t := by omega
  have hdiv : s ∣ (2+s)^k - 2^k := ⟨t,hgap⟩
  have := (hc k (by omega) (by omega)).2 s hdiv hs
  omega


theorem seven_cases (hn : 4200 < n) :
    n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
  have avoid (k : Nat) (hk : 1 ≤ k) (hmax : k ≤ 3) (he : n % 7 = 2^k % 7) : False := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hmax
    have := (hc k hk (by omega)).2 7 (dvd_difference he) (by decide)
    omega
  have hlt := Nat.mod_lt n (by decide : 0 < 7)
  have h1 : n % 7 ≠ 2 := avoid 1 (by decide) (by decide)
  have h2 : n % 7 ≠ 4 := avoid 2 (by decide) (by decide)
  have h3 : n % 7 ≠ 1 := avoid 3 (by decide) (by decide)
  omega

set_option maxHeartbeats 6000000 in
/-- A balanced enumeration checks a chain of four progressively sparser sets of
odd multiples. An accepted index always comes with a divisor certificate. -/
theorem certified_sieve (hn : 2 < n) :
    n ∈ ([4, 7, 15, 21, 45, 75, 105] : List Nat) ∨
      (1000000000000 < n ∧ n % 2 = 1 ∧ 43730115 ∣ n) := by
  let block (f : Nat → Bool) (h start : Nat) : Bool :=
    Nat.rec (motive := fun _ => Nat → Bool) f
      (fun j child a => child a && child (a + 2 ^ j)) h start
  have sound {f : Nat → Bool} {h start i : Nat}
      (ok : block f h start = true) (lo : start ≤ i) (hi : i < start + 2^h) :
      f i = true := by
    induction h generalizing start with
    | zero =>
      simp only [Nat.pow_zero] at hi
      have eq : i = start := by omega
      subst i
      exact ok
    | succ h ih =>
      have hs := Bool.and_eq_true_iff.mp ok
      simp only [Nat.pow_succ] at hi
      by_cases mid : i < start + 2^h
      · exact ih hs.1 lo mid
      · exact ih hs.2 (by omega) (by omega)
  by_cases hsm : n ≤ 4200
  · left
    let small (v : Nat) : Bool := (List.range 13).any fun j =>
      let u := 2^(j+1)
      let m := v-u
      decide (u < v) && (decide (m < 2) ||
        (List.range 64).any fun z => decide (z+2 < m) && (m % (z+2) == 0))
    let test (v : Nat) : Bool :=
      decide (v ≤ 2 ∨ 4200 < v) || [4,7,15,21,45,75,105].contains v || small v
    have table : block test 13 0 = true := by decide +kernel
    have h := sound (f := test) (h := 13) (start := 0) (i := n) table (Nat.zero_le n) (by omega)
    change (decide (n ≤ 2 ∨ 4200 < n) || _ || small n) = true at h
    simp only [show ¬ (n ≤ 2 ∨ 4200 < n) by omega, decide_false, Bool.false_or] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact List.contains_iff_mem.mp h
    · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
      have hh := Bool.and_eq_true_iff.mp hj
      have hp := hc (j+1) (by omega) (of_decide_eq_true hh.1)
      rcases Bool.or_eq_true_iff.mp hh.2 with hshort | hproper
      · exact False.elim ((Nat.not_lt_of_ge hp.1) (of_decide_eq_true hshort))
      · obtain ⟨z, _, hz⟩ := List.any_eq_true.mp hproper
        have hz' := Bool.and_eq_true_iff.mp hz
        have hlt := of_decide_eq_true hz'.1
        have heq := hp.2 (z+2) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hz'.2)) (by omega)
        omega
  right
  have hlarge : 4200 < n := by omega
  have hodd : n % 2 = 1 := by
    have hp := (hc 1 (by decide) (by omega)).2
    by_cases he : n % 2 = 0
    · have hd : 2 ∣ n-2^1 := Nat.dvd_of_mod_eq_zero (by omega)
      have := hp 2 hd (by decide)
      omega
    · omega
  let proper (v p : Nat) : Bool := decide (1 < Nat.gcd v p ∧ Nat.gcd v p < v)
  let witness (v : Nat) : Bool := (List.range 26).any fun j =>
    let u := 2 ^ (j+1)
    let m := v-u
    decide (u < v) && (proper m 8588854936155173142485788311 ||
      proper m 86867362531521533478367907155)
  have excluded (hw : witness n = true) : False := by
    have cert {v p : Nat} (h : proper v p = true) :
        ∃ d, d ∣ v ∧ 1 < d ∧ d < v :=
      ⟨_, Nat.gcd_dvd_left v p, of_decide_eq_true h⟩
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hw
    have hh := Bool.and_eq_true_iff.mp hj
    have hp := (hc (j+1) (by omega) (of_decide_eq_true hh.1)).2
    have hd : ∃ d, d ∣ n-2^(j+1) ∧ 1 < d ∧ d < n-2^(j+1) := by
      rcases Bool.or_eq_true_iff.mp hh.2 with h | h <;> exact cert h
    obtain ⟨d, hdiv, h1, hlt⟩ := hd
    have := hp d hdiv h1
    omega
  have bound {m h : Nat} (hm : m ∣ n)
      (wheel : block (fun i => witness (m*(2*i+1))) h 0 = true) :
      m * (2 * 2^h) ≤ n := by
    obtain ⟨u, hu⟩ := hm
    have huOdd : u % 2 = 1 := by
      have hn2 := hodd
      rw [hu,Nat.mul_mod] at hn2
      have := Nat.mod_lt u (by decide : 0 < 2)
      by_cases hz : u%2 = 0
      · simp [hz] at hn2
      · omega
    have heq : u = 2*(u/2)+1 := by omega
    by_cases hi : u/2 < 2^h
    · have hw := sound (f := fun i => witness (m*(2*i+1))) (h := h) (start := 0)
        (i := u/2) wheel (Nat.zero_le (u/2)) (by omega)
      change witness (m*(2*(u/2)+1)) = true at hw
      exact False.elim (excluded (by simpa only [←heq,←hu] using hw))
    · rw [hu]
      exact Nat.mul_le_mul_left m (by omega)
  have h3 : 3 ∣ n :=
    forced_divisor (p := 3) (e := 2) hc (by decide)
      (Nat.lt_trans (by decide : 2^2+3 < 4200) hlarge) (by decide +kernel)
  have h5 : 5 ∣ n :=
    forced_divisor (p := 5) (e := 4) hc (by decide)
      (Nat.lt_trans (by decide : 2^4+5 < 4200) hlarge) (by decide +kernel)
  have h11 : 11 ∣ n :=
    forced_divisor (p := 11) (e := 10) hc (by decide)
      (Nat.lt_trans (by decide : 2^10+11 < 4200) hlarge) (by decide +kernel)
  have h13 : 13 ∣ n :=
    forced_divisor (p := 13) (e := 12) hc (by decide)
      (Nat.lt_trans (by decide : 2^12+13 < 4200) hlarge) (by decide +kernel)
  have hbase : 2145 ∣ n := Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd h3 h5) h11) h13
  have b19 := bound (h := 6) hbase (by decide +kernel)
  have h19 : 19 ∣ n :=
    forced_divisor (p := 19) (e := 18) hc (by decide)
      (Nat.lt_of_lt_of_le (by decide : 2^18+19 < 2145*(2*2^6)) b19) (by decide +kernel)
  have m19 : 40755 ∣ n := Nat.lcm_dvd hbase h19
  have b29 := bound (h := 12) m19 (by decide +kernel)
  have h29 : 29 ∣ n :=
    forced_divisor (p := 29) (e := 28) hc (by decide)
      (Nat.lt_of_lt_of_le (by decide : 2^28+29 < 40755*(2*2^12)) b29) (by decide +kernel)
  have m29 : 1181895 ∣ n := Nat.lcm_dvd m19 h29
  have b37 := bound (h := 15) m29 (by decide +kernel)
  have h37 : 37 ∣ n :=
    forced_divisor (p := 37) (e := 36) hc (by decide)
      (Nat.lt_of_lt_of_le (by decide : 2^36+37 < 1181895*(2*2^15)) b37) (by decide +kernel)
  have m37 : 43730115 ∣ n := Nat.lcm_dvd m29 h37
  have b := bound (h := 14) m37 (by decide +kernel)
  exact ⟨Nat.lt_of_lt_of_le (by decide : 1000000000000 < 43730115*(2*2^14)) b, hodd, m37⟩

end Sieve

open OMA.S_oeis_a109925

private theorem candidate_properties {n : Nat} (h : n ∈ erdosSet) :
    ∀ k : Nat, 1 ≤ k → 2 ^ k < n →
      2 ≤ n - 2 ^ k ∧ ∀ d : Nat, d ∣ n - 2 ^ k → 1 < d → d = n - 2 ^ k := by
  intro k hk hsmall
  have hp := h.2 k hk hsmall
  exact ⟨hp.two_le, fun _ hd h1 => (Nat.dvd_prime_two_le hp (by omega)).mp hd⟩

private theorem not_perfect_power {n : Nat} (h : n ∈ erdosSet) (hn : 4200 < n)
    (hm : 43730115 ∣ n) : ∀ a k : Nat, 2 ≤ k → n ≠ a^k := by
  intro a k hk heq
  have h5 : 5 ∣ n := Nat.dvd_trans (by decide : 5 ∣ 43730115) hm
  have ha5 : 5 ∣ a := Nat.prime_five.dvd_of_dvd_pow (heq ▸ h5)
  have ha : 0 < a := by
    by_contra! hz
    have ha0 : a = 0 := by omega
    rw [ha0, zero_pow (by omega : k ≠ 0)] at heq
    omega
  exact no_large_base_power (candidate_properties h) (Nat.le_trans (by decide : 4 ≤ 5) (Nat.le_of_dvd ha ha5)) hk heq

private theorem listed_iff (n : Nat) :
    n ∈ ([4, 7, 15, 21, 45, 75, 105] : List Nat) ↔
      n ∈ ({4, 7, 15, 21, 45, 75, 105} : Set Nat) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem checked_members {n : Nat} (h : n ∈ ({4, 7, 15, 21, 45, 75, 105} : Set Nat)) :
    n ∈ erdosSet := by
  have check (m : Nat) (h2 : 2 < m) (h128 : m < 128)
      (ht : ∀ k : Nat, 1 ≤ k → k < 7 → 2^k < m → (m-2^k).Prime) : m ∈ erdosSet := by
    refine ⟨h2, fun k hk hpow => ht k hk ?_ hpow⟩
    by_contra! hbig
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hbig
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine check _ (by decide) (by decide) (fun k hk h7 hpow => ?_) <;>
    interval_cases k <;> norm_num at *

/-- Multiples of seven must also be multiples of the seven forced primes. -/
def H1 : Prop := ∀ n : Nat, 1000000000000 < n → n % 2 = 1 → 306110805 ∣ n →
  (∀ a k : Nat, 2 ≤ k → n ≠ a^k) → n ∉ erdosSet

/-- The remaining prime-difference candidates are quadratic nonresidues modulo seven. -/
def H2 : Prop := ∀ n : Nat, 1000000000000 < n → n % 2 = 1 → 43730115 ∣ n →
  (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) →
  (∀ a k : Nat, 2 ≤ k → n ≠ a^k) → n ∉ erdosSet

section Assembly

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109925.main := by
  intro h1 h2
  ext n
  constructor
  · intro hn
    have hc := candidate_properties hn
    rcases certified_sieve hc hn.1 with hsmall | ⟨hlim, hodd, hm⟩
    · exact (listed_iff n).mp hsmall
    have hlarge : 4200 < n := Nat.lt_trans (by decide : 4200 < 1000000000000) hlim
    have hp := not_perfect_power hn hlarge hm
    rcases seven_cases (n := n) hc hlarge with hz | hnr
    · have hm7 : 306110805 ∣ n := Nat.lcm_dvd hm (Nat.dvd_of_mod_eq_zero hz : 7 ∣ n)
      exact False.elim (h1 n hlim hodd hm7 hp hn)
    · exact False.elim (h2 n hlim hodd hm hnr hp hn)
  · exact checked_members

end Assembly

end OMA.R_oeis_a109925_R2
