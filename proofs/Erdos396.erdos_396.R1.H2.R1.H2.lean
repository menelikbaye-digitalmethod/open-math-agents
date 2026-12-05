import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2: an explicit n with n (n-1) ... (n-17) dividing C(2n, n).
-- Credit: @Salofe
/-!
We use @Salofe's length-18 witness and original Lucas primality certificates.
The least common multiple of the certified prime powers from Kummer's theorem
is divisible by the whole descending factorial. This avoids a second table
giving the multiplicity of each prime in the window.
-/

namespace OMA.Helpers

-- Binary modular exponentiation with fuel: erdos396_pm m a f e = a ^ e % m when e < 2 ^ f.
private def erdos396_pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else
      ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m

private lemma erdos396_pm_eq (m a : ℕ) : ∀ f e : ℕ, e < 2 ^ f → erdos396_pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [erdos396_pm]
  | succ f ih =>
    intro e he
    have he2 : e / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [erdos396_pm]
    · have hstep : erdos396_pm m a (f + 1) e =
          ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m := by
        simp [erdos396_pm, h0]
      rw [hstep, ih _ he2, ← Nat.pow_mod]
      by_cases h1 : e % 2 = 1
      · have hk : e = 2 * (e / 2) + 1 := by omega
        rw [if_pos h1, Nat.mod_mul_mod]
        conv_rhs => rw [hk, pow_succ, pow_mul']
      · have hk : e = 2 * (e / 2) := by omega
        rw [if_neg h1, mul_one, Nat.mod_mod]
        conv_rhs => rw [hk, pow_mul']

private lemma erdos396_lucas (p a : ℕ) (hp1 : 1 < p) (hp2 : p - 1 < 2 ^ 64)
    (ha : erdos396_pm p a 64 (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → erdos396_pm p a 64 ((p - 1) / q) ≠ 1) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp1
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have h : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← erdos396_pm_eq p a 64 (p - 1) hp2, ha, h1]
    simpa using h
  · intro q hq hqd h
    apply hd q hq hqd
    have h3 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', h1] at h3
    rw [erdos396_pm_eq p a 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp2), h3]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
    41, 43, 47, 71, 79, 89, 107, 127, 137, 151,
    157, 163, 191, 293, 347, 379, 563, 829, 1373, 4201,
    5009, 5351, 5503, 6481, 7129, 8963, 10301, 11489, 12583, 22907,
    35083, 40639, 41023, 51383, 53309, 95717, 140729, 144103, 150077, 184157,
    227719, 230203, 390809, 407707, 667103, 1051277, 1183993, 2279447, 4036171, 4814779,
    9531773, 11461433, 15754457, 97, 49549, 242621, 9811, 83, 245321, 37,
    81551, 72019, 463, 4861, 2407469, 1447, 19157, 3085547, 421, 18553,
    15236357, 2081, 3719, 149, 5153, 18077, 3541, 1627, 30941, 853,
    877, 2699, 2630399, 6011, 223, 92413, 733, 1519423]

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  simp only [smallPrimes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals norm_num

/-- Each row gives a candidate, a Lucas witness, and the factorization of the candidate minus one. -/
private def lucasRows : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(28837519, 7, [(2, 1), (3, 1), (97, 1), (49549, 1)]),
    (31055489, 3, [(2, 7), (242621, 1)]),
    (56040433, 5, [(2, 4), (3, 1), (7, 1), (17, 1), (9811, 1)]),
    (203616431, 7, [(2, 1), (5, 1), (83, 1), (245321, 1)]),
    (416399407, 3, [(2, 1), (3, 1), (23, 1), (37, 1), (81551, 1)]),
    (489009011, 7, [(2, 1), (5, 1), (7, 1), (97, 1), (72019, 1)]),
    (499642747, 3, [(2, 1), (3, 1), (37, 1), (463, 1), (4861, 1)]),
    (1040026609, 7, [(2, 4), (3, 3), (2407469, 1)]),
    (221761433, 3, [(2, 3), (1447, 1), (19157, 1)]),
    (1330568599, 3, [(2, 1), (3, 1), (221761433, 1)]),
    (2579517293, 2, [(2, 2), (11, 1), (19, 1), (3085547, 1)]),
    (31243253, 2, [(2, 2), (421, 1), (18553, 1)]),
    (2811892771, 2, [(2, 1), (3, 2), (5, 1), (31243253, 1)]),
    (4205234533, 2, [(2, 2), (3, 1), (23, 1), (15236357, 1)]),
    (216698693, 2, [(2, 2), (7, 1), (2081, 1), (3719, 1)]),
    (5634166019, 2, [(2, 1), (13, 1), (216698693, 1)]),
    (428523481, 17, [(2, 3), (3, 3), (5, 1), (7, 1), (11, 1), (5153, 1)]),
    (127699997339, 2, [(2, 1), (149, 1), (428523481, 1)]),
    (152601406289, 3, [(2, 4), (149, 1), (3541, 1), (18077, 1)]),
    (341614073503, 3, [(2, 1), (3, 2), (13, 1), (29, 1), (1627, 1), (30941, 1)]),
    (3416140735031, 13, [(2, 1), (5, 1), (341614073503, 1)]),
    (3759509492579, 6, [(2, 1), (7, 2), (19, 1), (853, 1), (877, 1), (2699, 1)]),
    (3763096156583, 5, [(2, 1), (7, 1), (17, 1), (6011, 1), (2630399, 1)]),
    (82432397, 2, [(2, 2), (223, 1), (92413, 1)]),
    (93478338199, 12, [(2, 1), (3, 4), (7, 1), (82432397, 1)]),
    (6543483673931, 2, [(2, 1), (5, 1), (7, 1), (93478338199, 1)]),
    (6832281470059, 2, [(2, 1), (3, 3), (11, 1), (19, 1), (4201, 1), (144103, 1)]),
    (10228561149857, 3, [(2, 5), (7, 1), (41, 1), (733, 1), (1519423, 1)])]

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (p, e) => p^e).prod

private def lucasCheck (known : List ℕ) (p a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  decide (1 < p ∧ p - 1 < 2 ^ 64 ∧ p - 1 = factorProduct factors ∧
    erdos396_pm p a 64 (p - 1) = 1) &&
  factors.all (fun (q, _) => decide (q ∈ known ∧ erdos396_pm p a 64 ((p - 1) / q) ≠ 1))

private theorem lucasCheck_prime {known : List ℕ} (hk : ∀ p ∈ known, p.Prime)
    {p a : ℕ} {factors : List (ℕ × ℕ)} (h : lucasCheck known p a factors = true) : p.Prime := by
  obtain ⟨conditions, tests⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp, size, factor, full⟩ := of_decide_eq_true conditions
  refine erdos396_lucas p a hp size full (fun q hq hdiv => ?_)
  rw [factor] at hdiv
  obtain ⟨_, hm, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hm
  obtain ⟨mem, remainder⟩ := of_decide_eq_true (List.all_eq_true.mp tests (r, e) hr)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hk r mem)).mp (hq.dvd_of_dvd_pow hd)
  exact remainder

private def extendPrimes (known : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ
  | [] => known
  | (p, a, factors) :: rest =>
    extendPrimes (if lucasCheck known p a factors then p :: known else known) rest

private theorem extendPrimes_prime (rows : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ)
    (hk : ∀ p ∈ known, p.Prime) : ∀ p ∈ extendPrimes known rows, p.Prime := by
  induction rows generalizing known with
  | nil => exact hk
  | cons row rest ih =>
    obtain ⟨p, a, factors⟩ := row
    unfold extendPrimes
    apply ih
    split
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact lucasCheck_prime hk ‹_›
      · exact hk q hq
    · exact hk

private def witness : ℕ := 70020105129170771310930252

private def carries (p : ℕ) : ℕ :=
  ((Finset.Ico 1 90).filter fun j => p ^ j ≤ witness % p ^ j + witness % p ^ j).card

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem witness_dvd : witness.descFactorial 18 ∣ witness.centralBinom := by
  let primes := (extendPrimes smallPrimes lucasRows).toFinset
  have covered : witness.descFactorial 18 ∣ primes.lcm (fun p => p ^ carries p) := by
    decide +kernel
  refine covered.trans (Finset.lcm_dvd ?_)
  intro p hp
  have prime := extendPrimes_prime lucasRows smallPrimes smallPrimes_prime p
    (List.mem_toFinset.mp hp)
  have hlog : Nat.log p (witness + witness) < 90 :=
    (Nat.log_anti_left (by decide : 1 < 2) prime.two_le).trans_lt (by decide +kernel)
  apply (prime.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero witness)).mpr
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' prime hlog, carries]

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1.H2 :=
  ⟨OMA.Helpers.witness, OMA.Helpers.witness_dvd⟩
