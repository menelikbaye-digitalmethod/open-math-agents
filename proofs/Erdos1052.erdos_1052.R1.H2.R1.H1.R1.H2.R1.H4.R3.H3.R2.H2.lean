import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2

-- Adapted from the CI-passing PR #40109
-- (z = 5, e = 2) to z = 17 with variable exponent e.  Certificate data: cert_h2n3.lean.txt.

/-!
# H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R2

No unitary perfect number has `17` as unique repeated odd prime, `4 ∣ e₁₇`, `a = v₂(n) ≥ 17`,
`a ≡ 4 (mod 8)`, `61 ∤ n` and `{3, 7, 11, 13, 31, 43, 67} ∣ n`; hence `H2` holds with `A = 16`.

Branch-and-bound over the set `P` of simple odd primes (states `X ⊆ P`, threshold `N`, every prime
of `P` below `N` lies in `X`), starting from `X = [3, 7, 11, 13, 31, 43, 67]`, `N = 3`:
- `extend` advances `N` to `N' < 2N` by ruling out every `2^i 17^j d - 1` in `[N, N')`
  (`d` a product of distinct open primes of `X`, `j ≤ 2`) via explicit small factors, or `= 61`;
- `low_kill` kills when `(1 + 2⁻²⁰)(1 + 17⁻⁴) · W(X) · Π_open B(max N (2c-1)) · Z(N) · Mersenne(N) < 2`,
  where `Z(N)` bounds the 17-leaves `q ≥ N`, `q + 1 = 2^k 17^j`: fibers `j = 1, 2` (`fiber_bound`)
  and `j ≥ 3` (`zleaf_bound`, `17³/(17³-3)`).
-/

namespace OMA.P_Erdos1052_z17_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le
  B_step B_anti B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq prime_dvd_prime_pow fiber_bound zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. Computable checks and certificate tree.

def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def nextMersenne (N : ℕ) : ℕ :=
  if N ≤ 3 then 3
  else if N ≤ 7 then 7
  else if N ≤ 31 then 31
  else if N ≤ 127 then 127
  else if N ≤ 8191 then 8191
  else if N ≤ 131071 then 131071
  else if N ≤ 524287 then 524287
  else if N ≤ 2147483647 then 2147483647
  else N

def openNum (X : List ℕ) (N : ℕ) : ℕ :=
  ((opens X).map (fun c => max N (2 * c - 1) + 1)).prod

def openDen (X : List ℕ) (N : ℕ) : ℕ :=
  ((opens X).map (fun c => max N (2 * c - 1) - 1)).prod

/-- least `k ≥ start` (searching with fuel) with `N + 1 ≤ 2 ^ k * 17 ^ j`. -/
def zkAux (j N : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if N + 1 ≤ 2 ^ k * 17 ^ j then k else zkAux j N fuel (k + 1)

/-- fiber base `u_j(N) = 2 ^ (k_j - 1) * 17 ^ j`. -/
def zu (j N : ℕ) : ℕ := 2 ^ (zkAux j N 64 1 - 1) * 17 ^ j

def candOk (X F : List ℕ) (N N' v : ℕ) : Bool :=
  decide (v < N) || decide (N' ≤ v) || decide (v ∈ X) || decide (v = 61) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

def checkDoubles (X F : List ℕ) (N N' : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, cur =>
    if N' < cur then true
    else candOk X F N N' (cur - 1) && checkDoubles X F N N' fuel (2 * cur)

def winOk (X F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) && decide (N' < 9826) &&
    (subProds (opens X)).all (fun d => [0, 1, 2].all (fun j =>
      checkDoubles X F N N' 20 (2 * (17 ^ j * d))))

def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  let M := nextMersenne N
  let u1 := zu 1 N
  let u2 := zu 2 N
  decide (5 ≤ N) &&
    decide ((2 ^ 20 + 1) * (17 ^ 4 + 1) * succProd X * openNum X N * (u1 * u2 * 4913) * (M + 1) <
      2 * 2 ^ 20 * 17 ^ 4 * X.prod * openDen X N * ((u1 - 2) * (u2 - 2) * 4910) * (M - 3))

inductive ProofTree where
  | low
  | ext (N' : ℕ) (F : List ℕ) (t : ProofTree)
  | br (p : ℕ) (F : List ℕ) (t1 t2 : ProofTree)

def checkTree (X : List ℕ) (N : ℕ) : ProofTree → Bool
  | .low => lowOk X N
  | .ext N' F t => winOk X F N N' && checkTree X N' t
  | .br p F t1 t2 =>
    decide (N ≤ p) && decide (p ∉ X) && winOk X F N p &&
      checkTree (p :: X) (p + 1) t1 && checkTree X (p + 1) t2

-- Section 2. Context and state.

structure Ctx (P : Finset ℕ) (m e : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  h61 : 61 ∉ P
  hm : 20 ≤ m
  he : 4 ≤ e

def St (P : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl_step {P : Finset ℕ} {X : List ℕ} {p : ℕ} (h : St P X p) (hp : p ∈ P) (hpX : p ∉ X) :
    St P (p :: X) (p + 1) := by
  obtain ⟨hXP, hXn, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hpX, hXn⟩, fun q hq hqp => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact hXP x hx
  · by_cases hlt : q < p
    · exact List.mem_cons_of_mem _ (hcl q hq hlt)
    · have : q = p := by omega
      subst this
      exact List.mem_cons_self

theorem excl_step {P : Finset ℕ} {X : List ℕ} {p : ℕ} (h : St P X p) (hp : p ∉ P) :
    St P X (p + 1) := by
  obtain ⟨hXP, hXn, hcl⟩ := h
  refine ⟨hXP, hXn, fun q hq hqp => ?_⟩
  have hne : q ≠ p := fun e => hp (e ▸ hq)
  exact hcl q hq (by omega)

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [bne_iff_ne, ne_eq, List.all_eq_true]
  exact fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)

theorem checkDoubles_spec (X F : List ℕ) (N N' : ℕ) :
    ∀ fuel cur, checkDoubles X F N N' fuel cur = true →
      ∀ k < fuel, 2 ^ k * cur ≤ N' → candOk X F N N' (2 ^ k * cur - 1) = true
  | 0, _, _, _, hk, _ => by omega
  | fuel + 1, cur, hchk, k, hk, hle => by
    unfold checkDoubles at hchk
    split_ifs at hchk with hgt
    · have h1 : cur ≤ 2 ^ k * cur := Nat.le_mul_of_pos_left cur (by positivity)
      omega
    · rw [Bool.and_eq_true] at hchk
      rcases k with _ | k
      · simpa using hchk.1
      · have hle' : 2 ^ k * (2 * cur) ≤ N' := by
          have : 2 ^ (k + 1) * cur = 2 ^ k * (2 * cur) := by rw [pow_succ]; ring
          omega
        have := checkDoubles_spec X F N N' fuel (2 * cur) hchk.2 k (by omega) hle'
        rwa [show 2 ^ (k + 1) * cur = 2 ^ k * (2 * cur) by rw [pow_succ]; ring]

private lemma not_prime_of_dvd_between {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega

-- `mersenne_ge` and `nextMersenne_ge_five`: copy verbatim from PR #40109 (lines 217-267 there).
theorem mersenne_ge {q N : ℕ} (hq : q.Prime) (hpow : ∃ k, q + 1 = 2 ^ k) (hN : N ≤ q) :
    nextMersenne N ≤ q := by
  by_cases hbig : 2147483647 ≤ q
  · unfold nextMersenne
    split_ifs <;> omega
  · obtain ⟨k, hk⟩ := hpow
    have hk31 : k < 31 := by
      by_contra hge
      have h1 : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1
      omega
    have hq_eq : q = 2 ^ k - 1 := by omega
    have hcases : q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
      interval_cases k
      · norm_num at hq_eq; subst hq_eq; norm_num at hq
      · norm_num at hq_eq; subst hq_eq; norm_num at hq
      · omega
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 7) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 23) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 7) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · omega
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 7) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 47) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 31) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 7) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 233) (by norm_num) (by norm_num) (by norm_num))
      · exact absurd hq (hq_eq ▸ not_prime_of_dvd_between (d := 3) (by norm_num) (by norm_num) (by norm_num))
    unfold nextMersenne
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega

theorem nextMersenne_ge_five {N : ℕ} (hN : 5 ≤ N) : 5 ≤ nextMersenne N := by
  unfold nextMersenne
  split_ifs <;> omega

theorem zkAux_le (j N : ℕ) : ∀ fuel k, (∀ k', k' < k → 1 ≤ k' → 2 ^ k' * 17 ^ j < N + 1) →
    ∀ k', 1 ≤ k' → N + 1 ≤ 2 ^ k' * 17 ^ j → zkAux j N fuel k ≤ k'
  | 0, k, hlt, k', hk', hge => by
    unfold zkAux
    by_contra hcon
    have := hlt k' (by omega) hk'
    omega
  | fuel + 1, k, hlt, k', hk', hge => by
    unfold zkAux
    split_ifs with hc
    · by_contra hcon
      have := hlt k' (by omega) hk'
      omega
    · refine zkAux_le j N fuel (k + 1) (fun k'' hk'' h1 => ?_) k' hk' hge
      by_cases hlt' : k'' < k
      · exact hlt k'' hlt' h1
      · have hkk : k'' = k := by omega
        subst hkk
        omega

theorem zkAux_pos (j N : ℕ) : ∀ fuel k, 1 ≤ k → 1 ≤ zkAux j N fuel k
  | 0, k, hk => by unfold zkAux; exact hk
  | fuel + 1, k, hk => by
    unfold zkAux
    split_ifs
    · exact hk
    · exact zkAux_pos j N fuel (k + 1) (by omega)

theorem zu_ge {j N : ℕ} (hj : 1 ≤ j) : 17 ≤ zu j N := by
  unfold zu
  have h1 : 1 ≤ 2 ^ (zkAux j N 64 1 - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 17 ≤ 17 ^ j := by
    calc 17 = 17 ^ 1 := by norm_num
      _ ≤ 17 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  calc 17 ≤ 17 ^ j := h2
    _ = 1 * 17 ^ j := (one_mul _).symm
    _ ≤ 2 ^ (zkAux j N 64 1 - 1) * 17 ^ j := Nat.mul_le_mul_right _ h1

/-- One 17-fiber `q + 1 = 2^k 17^j`, `q ≥ N`: product of `B(q)` is at most `u/(u-2)`, `u = zu j N`. -/
theorem zfiber {N j : ℕ} (hj : 1 ≤ j) (S : Finset ℕ)
    (hS : ∀ q ∈ S, N ≤ q ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * 17 ^ j) :
    ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (zu j N : ℚ) / ((zu j N : ℚ) - 2) := by
  have hk0 : 1 ≤ zkAux j N 64 1 := zkAux_pos j N 64 1 le_rfl
  refine fiber_bound (by have := zu_ge (N := N) hj; omega) S (fun q hq => ?_)
  obtain ⟨hNq, k, hk1, hkq⟩ := hS q hq
  have hle : zkAux j N 64 1 ≤ k :=
    zkAux_le j N 64 1 (fun k' hk' h1 => by omega) k hk1 (by omega)
  refine ⟨k - zkAux j N 64 1 + 1, by omega, ?_⟩
  rw [hkq, zu, ← mul_assoc, ← pow_add,
    show k - zkAux j N 64 1 + 1 + (zkAux j N 64 1 - 1) = k by omega]

/-- 17-leaves with `17³ ∣ q + 1`. -/
theorem zbox (S : Finset ℕ) (hS : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 3 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j) :
    ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 4913 / 4910 := by
  have h := zleaf_bound (z := 17) (by norm_num) 3 (by norm_num) S hS
  refine h.trans (le_of_eq ?_)
  norm_num

/-- All 17-leaves `q ≥ N`. -/
theorem zleaf_tail {N : ℕ} (B : Finset ℕ)
    (hB : ∀ q ∈ B, 2 ≤ q ∧ N ≤ q ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j) :
    ∏ q ∈ B, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (zu 1 N : ℚ) / ((zu 1 N : ℚ) - 2) * ((zu 2 N : ℚ) / ((zu 2 N : ℚ) - 2)) * (4913 / 4910) := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hv : ∀ q ∈ B, ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * 17 ^ padicValNat 17 (q + 1) ∧
      1 ≤ padicValNat 17 (q + 1) := by
    intro q hq
    obtain ⟨-, -, k, j, hk, hj, hkj⟩ := hB q hq
    have hvj : padicValNat 17 (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 17) Nat.prime_two).mp
            ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow hd)
          omega), zero_add, padicValNat.prime_pow]
    exact ⟨k, hk, by rw [hvj]; exact hkj, by omega⟩
  have hf0 : ∀ q ∈ B, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (by have := (hB q hq).1; omega)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not B (fun q => padicValNat 17 (q + 1) = 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not
    (B.filter (fun q => ¬ padicValNat 17 (q + 1) = 1)) (fun q => padicValNat 17 (q + 1) = 2)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have h1 := zfiber (N := N) (j := 1) le_rfl (B.filter (fun q => padicValNat 17 (q + 1) = 1))
    (fun q hq => by
      obtain ⟨hqB, hv1⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hN, -⟩ := hB q hqB
      obtain ⟨k, hk, hkq, -⟩ := hv q hqB
      exact ⟨hN, k, hk, by rw [hv1] at hkq; exact hkq⟩)
  have h2 := zfiber (N := N) (j := 2) (by norm_num)
    ((B.filter (fun q => ¬ padicValNat 17 (q + 1) = 1)).filter (fun q => padicValNat 17 (q + 1) = 2))
    (fun q hq => by
      obtain ⟨hq1, hv2⟩ := Finset.mem_filter.mp hq
      have hqB := (Finset.mem_filter.mp hq1).1
      obtain ⟨-, hN, -⟩ := hB q hqB
      obtain ⟨k, hk, hkq, -⟩ := hv q hqB
      exact ⟨hN, k, hk, by rw [hv2] at hkq; exact hkq⟩)
  have h3 := zbox
    ((B.filter (fun q => ¬ padicValNat 17 (q + 1) = 1)).filter (fun q => ¬ padicValNat 17 (q + 1) = 2))
    (fun q hq => by
      obtain ⟨hq1, hv2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqB, hv1⟩ := Finset.mem_filter.mp hq1
      obtain ⟨k, hk, hkq, hv0⟩ := hv q hqB
      exact ⟨k, padicValNat 17 (q + 1), hk, by omega, hkq⟩)
  have hz1 : (0 : ℚ) ≤ (zu 1 N : ℚ) / ((zu 1 N : ℚ) - 2) := by
    have : (17 : ℚ) ≤ zu 1 N := by exact_mod_cast zu_ge le_rfl
    exact div_nonneg (by linarith) (by linarith)
  have hz2 : (0 : ℚ) ≤ (zu 2 N : ℚ) / ((zu 2 N : ℚ) - 2) := by
    have : (17 : ℚ) ≤ zu 2 N := by exact_mod_cast zu_ge (by norm_num)
    exact div_nonneg (by linarith) (by linarith)
  have hp2 : (0 : ℚ) ≤ ∏ q ∈ (B.filter (fun q => ¬ padicValNat 17 (q + 1) = 1)).filter
      (fun q => padicValNat 17 (q + 1) = 2), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => hf0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hp3 : (0 : ℚ) ≤ ∏ q ∈ (B.filter (fun q => ¬ padicValNat 17 (q + 1) = 1)).filter
      (fun q => ¬ padicValNat 17 (q + 1) = 2), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => hf0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have key := mul_le_mul h1 (mul_le_mul h2 h3 hp3 hz2) (mul_nonneg hp2 hp3) hz1
  rw [← hsplit1, ← hsplit2]
  exact key.trans (le_of_eq (by ring))

-- Section 4. Window extension and the low kill.

theorem extend {m e : ℕ} {P : Finset ℕ} (C : Ctx P m e) {X F : List ℕ} {N N' : ℕ}
    (h : St P X N) (hchk : winOk X F N N' = true) : St P X N' := by
  obtain ⟨hXP, hXn, hcl⟩ := h
  refine ⟨hXP, hXn, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hN2, hN9826⟩, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 17 (by norm_num)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hjd; exact hu0 hjd)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 17 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 17 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun h17 => hd (h17 ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hc17⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hc17 p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hc17 p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hc17⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hc17 p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hi20 : i ≤ 20 := by
    by_contra hi
    have h1 : 2 ^ 21 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ i ≤ p + 1 := by
      rw [hiu]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu0)
    norm_num at h1
    omega
  have hle1 : 2 * 17 ^ j ≤ p + 1 := by
    have h2i : 2 ≤ 2 ^ i := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
    have h17d : 17 ^ j ≤ 17 ^ j * d := Nat.le_mul_of_pos_right _ hd0
    rw [hiu, hjd]
    calc 2 * 17 ^ j ≤ 2 ^ i * 17 ^ j := Nat.mul_le_mul_right _ h2i
      _ ≤ 2 ^ i * (17 ^ j * d) := Nat.mul_le_mul_left _ h17d
  have hj3 : j < 3 := by
    by_contra hj
    have : 4913 ≤ 17 ^ j := by
      calc 4913 = 17 ^ 3 := by norm_num
        _ ≤ 17 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h1 := hall d hmem j (by interval_cases j <;> decide)
  have hcur : 2 ^ (i - 1) * (2 * (17 ^ j * d)) = p + 1 := by
    have : 2 ^ (i - 1) * 2 = 2 ^ i := by
      rw [← pow_succ, Nat.sub_add_cancel hi1]
    calc 2 ^ (i - 1) * (2 * (17 ^ j * d)) = (2 ^ (i - 1) * 2) * (17 ^ j * d) := by ring
      _ = 2 ^ i * (17 ^ j * d) := by rw [this]
      _ = p + 1 := by rw [← hjd, ← hiu]
  have h2 := checkDoubles_spec X F N N' 20 (2 * (17 ^ j * d)) h1 (i - 1) (by omega) (by omega)
  rw [hcur, show p + 1 - 1 = p by omega] at h2
  simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h2
  rcases h2 with ((((h2 | h2) | h2) | h2) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩)
  · exact hpN h2
  · omega
  · exact hpX h2
  · exact C.h61 (h2 ▸ hp)
  · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

theorem balance_q {m e : ℕ} {P : Finset ℕ} (C : Ctx P m e) :
    (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (17 : ℚ) ^ e) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have hw : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have h17 : (0 : ℚ) < (17 : ℚ) ^ e := by positivity
  rw [hw]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem open_prod_eq {N : ℕ} (hN : 5 ≤ N) : ∀ l : List ℕ,
    (l.map (fun c => (((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1))).prod =
      (((l.map (fun c => max N (2 * c - 1) + 1)).prod : ℕ) : ℚ) /
        (((l.map (fun c => max N (2 * c - 1) - 1)).prod : ℕ) : ℚ)
  | [] => by simp
  | c :: t => by
    have ih := open_prod_eq hN t
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    set m := max N (2 * c - 1)
    have hm : 5 ≤ m := le_trans hN (le_max_left _ _)
    have hsub : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hm1 : (0 : ℚ) < (m : ℚ) - 1 := by
      have : (5 : ℚ) ≤ m := by exact_mod_cast hm
      linarith
    have hdt : (0 : ℚ) < (((t.map (fun c => max N (2 * c - 1) - 1)).prod : ℕ) : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
        have : 5 ≤ max N (2 * x - 1) := le_trans hN (le_max_left _ _)
        omega)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub]
    field_simp

theorem final_ineq {S Pi ON OD M u1 u2 : ℕ} (hM : 5 ≤ M) (hPi : 0 < Pi) (hOD : 0 < OD)
    (hu1 : 17 ≤ u1) (hu2 : 17 ≤ u2)
    (h : (2 ^ 20 + 1) * (17 ^ 4 + 1) * S * ON * (u1 * u2 * 4913) * (M + 1) <
      2 * 2 ^ 20 * 17 ^ 4 * Pi * OD * ((u1 - 2) * (u2 - 2) * 4910) * (M - 3)) :
    (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 4) * ((S : ℚ) / Pi) *
      (((ON : ℚ) / OD) * ((u1 : ℚ) / ((u1 : ℚ) - 2) * ((u2 : ℚ) / ((u2 : ℚ) - 2)) * (4913 / 4910)) *
        (((M : ℚ) + 1) / ((M : ℚ) - 3))) < 2 := by
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hu1' : ((u1 - 2 : ℕ) : ℚ) = (u1 : ℚ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ u1)]; norm_num
  have hu2' : ((u2 - 2 : ℕ) : ℚ) = (u2 : ℚ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ u2)]; norm_num
  have hM3 : ((M - 3 : ℕ) : ℚ) = (M : ℚ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ M)]; norm_num
  rw [hu1', hu2', hM3] at hq
  have hu1q : (17 : ℚ) ≤ u1 := by exact_mod_cast hu1
  have hu2q : (17 : ℚ) ≤ u2 := by exact_mod_cast hu2
  have hMq : (5 : ℚ) ≤ M := by exact_mod_cast hM
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hODq : (0 : ℚ) < OD := by exact_mod_cast hOD
  have hd1 : (0 : ℚ) < (u1 : ℚ) - 2 := by linarith
  have hd2 : (0 : ℚ) < (u2 : ℚ) - 2 := by linarith
  have hd3 : (0 : ℚ) < (M : ℚ) - 3 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 4) * ((S : ℚ) / Pi) *
      (((ON : ℚ) / OD) * ((u1 : ℚ) / ((u1 : ℚ) - 2) * ((u2 : ℚ) / ((u2 : ℚ) - 2)) * (4913 / 4910)) *
        (((M : ℚ) + 1) / ((M : ℚ) - 3))) =
      (((2 : ℚ) ^ 20 + 1) * (17 ^ 4 + 1) * S * ON * (u1 * u2 * 4913) * ((M : ℚ) + 1)) /
        (2 ^ 20 * 17 ^ 4 * Pi * OD * (((u1 : ℚ) - 2) * ((u2 : ℚ) - 2) * 4910) * ((M : ℚ) - 3)) := by
    field_simp <;> ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m e : ℕ} {P : Finset ℕ} (C : Ctx P m e) {X : List ℕ} {N : ℕ}
    (h : St P X N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({17} : Finset ℕ)
  have hn17 : ∀ {c : ℕ}, c ∉ ({17} : Finset ℕ) → c ≠ 17 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 17 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hn17 hcN, C.s1 _ hc hc2 (hn17 hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hc17, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hc17 q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hc17, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hc17 q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  -- class A: per-open lower bound max N (2 * c - 1)   [verbatim from PR #40109]
  have hAinj : Set.InjOn g (R.filter (fun q => g q ≠ 1) : Set ℕ) := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc, hc2, hc17, -, -⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hc17 q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hAimg : (R.filter (fun q => g q ≠ 1)).image g ⊆ (opens X).toFinset := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hqR h1)
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (openNum X N : ℚ) / (openDen X N : ℚ) := by
    have hstep1 : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ∏ q ∈ R.filter (fun q => g q ≠ 1),
          ((((max N (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max N (2 * g q - 1) : ℕ) : ℚ) - 1)) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) fun q hq => ?_
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, -, -, -, h2⟩ := hgp q (hRP q hqR) h1
      have hqN := hQN q (hRQ q hqR)
      exact B_anti (by omega) (max_le hqN (by omega))
    have hstep2 : ∏ q ∈ R.filter (fun q => g q ≠ 1),
          ((((max N (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max N (2 * g q - 1) : ℕ) : ℚ) - 1)) =
        ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) :=
      (Finset.prod_image (f := fun c => ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)))
        (fun x hx y hy he => hAinj hx hy he)).symm
    have hge1 : ∀ c ∈ (opens X).toFinset,
        (1 : ℚ) ≤ (((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1) := by
      intro c _
      have hm : (5 : ℚ) ≤ (max N (2 * c - 1) : ℕ) := by exact_mod_cast (le_trans hN5 (le_max_left _ _))
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hstep3 : ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) ≤
        ∏ c ∈ (opens X).toFinset,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) := by
      rw [← Finset.prod_sdiff hAimg]
      have h1 : (1 : ℚ) ≤ ∏ c ∈ (opens X).toFinset \ (R.filter (fun q => g q ≠ 1)).image g,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) :=
        Finset.one_le_prod fun c hc => hge1 c (Finset.mem_sdiff.mp hc).1
      have h0 : (0 : ℚ) ≤ ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) :=
        Finset.prod_nonneg fun c hc => le_trans zero_le_one (hge1 c (hAimg hc))
      nlinarith
    have hstep4 : ∏ c ∈ (opens X).toFinset,
          ((((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1)) =
        (openNum X N : ℚ) / (openDen X N : ℚ) := by
      have hop_nd : (opens X).Nodup := hXn.filter _
      rw [List.prod_toFinset _ hop_nd]
      exact open_prod_eq hN5 (opens X)
    exact (hstep1.trans (hstep2.le.trans hstep3)).trans hstep4.le
  -- class B: 17-leaves (g q = 1, 17 ∣ q + 1)
  have hLsub : ∀ q ∈ R.filter (fun q => ¬ g q ≠ 1), q ∈ P := fun q hq => hRP q (Finset.mem_filter.mp hq).1
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 17 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (zu 1 N : ℚ) / ((zu 1 N : ℚ) - 2) * ((zu 2 N : ℚ) / ((zu 2 N : ℚ) - 2)) * (4913 / 4910) := by
    refine zleaf_tail _ fun q hq => ?_
    obtain ⟨hq1, h17⟩ := Finset.mem_filter.mp hq
    have hqP := hLsub q hq1
    have hqR := (Finset.mem_filter.mp hq1).1
    have hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 17 := fun c hc hc2 hcd =>
      Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq1).2) c hc hc2 hcd)
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 17) (by omega) hleaf
    have hqodd : q % 2 = 1 := by
      rcases (C.hP q hqP).1.eq_two_or_odd with h2 | h2
      · exact absurd h2 (C.hP q hqP).2
      · exact h2
    have hk1 : 1 ≤ k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at hkj
      have : (17 ^ j) % 2 = 1 :=
        Nat.odd_iff.mp (Odd.pow ((by norm_num : Nat.Prime 17).odd_of_ne_two (by norm_num)))
      omega
    have hj1 : 1 ≤ j := by
      by_contra hj
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have h17' : 17 ∣ 2 ^ k := hkj ▸ h17
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 17) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow h17')
      omega
    exact ⟨(C.hP q hqP).1.two_le, hQN q (hRQ q hqR), k, j, hk1, hj1, hkj⟩
  -- class C: Mersenne leaves, bounded using nextMersenne N   [as in PR #40109, 5 -> 17]
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 17 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, h17⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact h17 (this ▸ hcd)
  have hM5 : 5 ≤ nextMersenne N := nextMersenne_ge_five hN5
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 17 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((nextMersenne N : ℚ) + 1) / ((nextMersenne N : ℚ) - 3) := by
    refine tail_bound _ _ (nextMersenne N) rfl (by omega)
      (fun q hq => by
        have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact mersenne_ge (C.hP q (hRP q hqR)).1 (hpow q hq) (hQN q (hRQ q hqR)))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1))
    (fun q => 17 ∣ q + 1) (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hODpos : 0 < openDen X N := by
    unfold openDen
    exact List.prod_pos fun a ha => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
      have : 5 ≤ max N (2 * c - 1) := le_trans hN5 (le_max_left _ _)
      omega
  have hu1 : (17 : ℚ) ≤ zu 1 N := by exact_mod_cast zu_ge le_rfl
  have hu2 : (17 : ℚ) ≤ zu 2 N := by exact_mod_cast zu_ge (by norm_num)
  have hZ0 : (0 : ℚ) ≤ (zu 1 N : ℚ) / ((zu 1 N : ℚ) - 2) * ((zu 2 N : ℚ) / ((zu 2 N : ℚ) - 2)) * (4913 / 4910) :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith))) (by norm_num)
  have hON0 : (0 : ℚ) ≤ (openNum X N : ℚ) / (openDen X N : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((openNum X N : ℚ) / (openDen X N : ℚ)) *
        ((zu 1 N : ℚ) / ((zu 1 N : ℚ) - 2) * ((zu 2 N : ℚ) / ((zu 2 N : ℚ) - 2)) * (4913 / 4910)) *
        (((nextMersenne N : ℚ) + 1) / ((nextMersenne N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2]
    have hAB := mul_le_mul hprodA hprodB
      (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) hON0
    have hABC := mul_le_mul hAB hprodC
      (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (mul_nonneg hON0 hZ0)
    exact (le_of_eq (mul_assoc _ _ _).symm).trans hABC
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hM5 hPipos hODpos (zu_ge le_rfl) (zu_ge (by norm_num)) hnum
  have hm20 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have he4 : (1 : ℚ) / 17 ^ e ≤ 1 / 17 ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.he)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (17 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 4) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hQle hSq
  have hchain := mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
  -- hbal: L = 2, hchain: L <= R, hfin: R < 2 (same monomials after ring normalisation)
  linarith

theorem checkTree_sound {m e : ℕ} {P : Finset ℕ} (C : Ctx P m e) :
    ∀ (t : ProofTree) (X : List ℕ) (N : ℕ), St P X N → checkTree X N t = true → False
  | .low, X, N, h, hchk => low_kill C h hchk
  | .ext N' F t, X, N, h, hchk => by
    simp only [checkTree, Bool.and_eq_true] at hchk
    exact checkTree_sound C t X N' (extend C h hchk.1) hchk.2
  | .br p F t1 t2, X, N, h, hchk => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨-, hpX⟩, hwin⟩, ht1⟩, ht2⟩ := hchk
    have hp := extend C h hwin
    by_cases hmem : p ∈ P
    · exact checkTree_sound C t1 (p :: X) (p + 1) (incl_step hp hmem hpX) ht1
    · exact checkTree_sound C t2 X (p + 1) (excl_step hp hmem) ht2

-- Section 5. Certificate data (generated by gen_cert.py; text in cert_h2n3.lean.txt).

def certH2 : ProofTree :=
  (.ext 5 [] (.ext 9 [] (.ext 17 [3] (.ext 33 [5] (.ext 65 [3] (.br 103 [5] (.br 127 [3] (.ext 255 [3,5,7,11,13] (.br 271 [3] (.br 541 [3,5,7] (.br 577 [3] (.br 823 [3] (.br 991 [] (.br 1087 [3,5,23] (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low)) (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low))) (.br 1087 [3,5,23] (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low)) (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low)))) (.br 991 [] (.br 1087 [3,5,23] (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low)) (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low))) (.br 1087 [3,5,23] (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low)) (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low))))) (.br 823 [3] (.br 991 [] (.br 1087 [3,5,23] (.br 2143 [3,5,7,23] .low .low) .low) (.br 1087 [3,5,23] (.br 2143 [3,5,7,23] .low .low) .low)) (.br 991 [] (.br 1087 [3,5,23] (.br 2143 [3,5,7,23] .low .low) .low) (.br 1087 [3,5,23] (.br 2143 [3,5,7,23] .low .low) .low)))) (.br 577 [3] (.br 823 [3] (.br 991 [] (.br 1087 [3,5] (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low)) (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low))) (.br 1087 [3,5] (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low)) (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low)))) (.br 991 [] (.br 1087 [3,5] (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low)) (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low))) (.br 1087 [3,5] (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low)) (.br 1153 [] (.br 2143 [3,5,7,23] .low .low) (.br 2143 [3,5,7,23] .low .low))))) (.br 823 [3] (.br 991 [] (.br 1087 [3,5] .low .low) (.br 1087 [3,5] .low .low)) (.br 991 [] (.br 1087 [3,5] .low .low) (.br 1087 [3,5] .low .low))))) (.ext 543 [3,5,7] (.br 577 [3] (.br 823 [3] (.br 991 [] .low .low) (.br 991 [] .low .low)) (.br 823 [3] .low .low))))) (.ext 255 [3,5,7,13] (.br 271 [3] (.br 541 [3,5,7] (.br 577 [3] (.br 823 [3] .low .low) .low) (.br 577 [3] (.br 823 [3] .low .low) .low)) (.ext 543 [3,5,7] .low)))) (.br 127 [3] (.ext 255 [3,7,11,13] (.br 271 [3] (.br 541 [3,5,7] (.br 577 [3] (.br 883 [3,5] .low .low) .low) (.br 577 [3] (.br 883 [3,5] .low .low) .low)) (.ext 543 [3,5,7] (.br 577 [3] .low .low)))) (.ext 255 [3,7,13] (.br 271 [3] (.br 541 [3,5,7] .low .low) (.ext 543 [3,5,7] .low))))))))))

-- start state: checkTree [3, 7, 11, 13, 31, 43, 67] 3 certH2 = true

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem okH2 : checkTree [3, 7, 11, 13, 31, 43, 67] 3 certH2 = true := by decide +kernel

-- Section 6. Entry point.

theorem kill_H2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (h4e : 4 ∣ n.factorization 17) (hmod : padicValNat 2 n % 8 = 4) (hm17 : 17 ≤ padicValNat 2 n)
    (h61n : ¬ 61 ∣ n) (hX : ∀ p ∈ ({3, 7, 11, 13, 31, 43, 67} : Finset ℕ), p ∣ n) : False := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have he2 : 2 ≤ n.factorization 17 :=
    ((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 17).mpr rfl).2.2
  have hmem_P : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → (q ∈ P ↔ q ∣ n) := by
    intro q hq hq2 hqz
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨fun h => h.1.2.2.1, fun hd => ⟨⟨hq2, hq, hd, hn.2.ne'⟩, hqz⟩⟩
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 17)) E
  have hnz : ∀ {c : ℕ}, c ≠ 17 → c ∉ ({17} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have C : Ctx P (padicValNat 2 n) (n.factorization 17) :=
    ⟨hP, E,
      fun c hc hc2 hc17 => S1 c hc hc2 (hnz hc17),
      fun c hc hc2 hc17 => S3 c hc hc2 (hnz hc17),
      fun c hc hc2 hc17 => S6 c hc hc2 (hnz hc17),
      fun h => h61n ((hmem_P 61 (by norm_num) (by norm_num) (by norm_num)).mp h),
      by omega, by omega⟩
  have h0 : St P [3, 7, 11, 13, 31, 43, 67] 3 := by
    refine ⟨fun x hx => ?_, by decide, fun p hp hlt => ?_⟩
    · have hx' : x ∈ ({3, 7, 11, 13, 31, 43, 67} : Finset ℕ) := by simpa using hx
      have hxp : x.Prime ∧ x ≠ 2 ∧ x ≠ 17 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      exact (hmem_P x hxp.1 hxp.2.1 hxp.2.2).mpr (hX x hx')
    · have h2 := (hP p hp).1.two_le
      have h2' := (hP p hp).2
      exfalso
      omega
  exact checkTree_sound C certH2 _ 3 h0 okH2

end OMA.P_Erdos1052_z17_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2.H2 := by
  refine ⟨16, fun n hn hs h4e hmod _ h61 hX => ?_⟩
  by_contra hgt
  exact OMA.P_Erdos1052_z17_H2.kill_H2 hn hs h4e hmod (by omega) h61 hX
