import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2

Hypothesis H2 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1` (unitary perfect numbers
`n = 2 ^ a * 5 ^ 2 * (simple odd primes)` with `a = 2 mod 4`): then `a ≤ 63`. Of the hypotheses of the step only
`a = 2 mod 4` is used.

Credit: @aroth01. The base lemmas (`facts`, `path_bound`, `tail_bound`, `exists_child`, `kernel_balance_one`, ...)
are those of reductions `...R1.H2.R1.H1.R1` and `...R1.H2.R1.H1.R1.H2.R1`.

Setting. `P` is the set of simple odd primes (5 is not one of them). `13 ∣ 1 + 5 ^ 2` is a simple prime that
divides no `p + 1`, and `7` divides only `13 + 1`. Every simple prime `p` has `p + 1 = 2 ^ i * 5 ^ j * d` with `d` a
product of distinct simple primes, each dividing only this `p + 1`. Ledger: `5 ∣ 2 ^ a + 1`, so `5 ^ 2` does not
divide the product of the `p + 1`. Balance: the product of the `1 + 1 / p` times `(1 + 1 / 2 ^ a) * (26 / 25)` is `2`.

Proof. A search tree over statements `St P X Y N`: the members of the list `X` are simple primes, those of `Y`
are not, and every simple prime below `N` is in `X`.
* `extend` moves `N` to `N' < 2 * N`: a simple prime `p < N'` outside `X` has all the odd prime factors of `p + 1`
  below `N`, hence in `X` and open (dividing no `x + 1` with `x` in `X`), so `p` is one of finitely many
  numbers `2 ^ i * 5 ^ j * d - 1`; the computable check `winOk` finds a proper factor of each of them.
* `up_kill`: the weight of `X` alone is at least `2`.
* `low_kill`: the unknown simple primes are at least `N` and lie on disjoint paths (`path_bound`) that start at a
  parent of an open member of `X`, at a prime `q` with `5 ∣ q + 1` (the ledger bounds their number) or at a
  Mersenne prime (`tail_bound`); so their weight is at most
  `((N + 1) / (N - 1)) ^ (opens + ledger) * (N + 1) / (N - 3)`, which is too small.
The tree is a term of the type `T` (Section 7); `sound` reduces the step to one evaluation of the checker `chk`,
which the kernel performs (`decide +kernel`). The tree was found by an exact search; nothing about the search is
trusted.
-/

namespace OMA.P_Erdos1052_z5_e2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 13 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The window check: for `d` a product of distinct open members of `X` and `5 ^ j` allowed by the ledger, the
only number `2 ^ i * 5 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 2).all (fun j =>
      (5 ^ j * succProd X) % 5 ^ 2 == 0 || decide (N < 5 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 25 * X.prod ≤ 26 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 2 == 0 then 0 else 1

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 64 + 1) * 26 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 64 * 25 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 26 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc13 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  led : ¬ 5 ^ 2 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h13 : c ≠ 13)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h13, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 2 ∣ 5 ^ a * s) : 5 ^ 2 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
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
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc13 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 2 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 2 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 5 ^ 2 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 25 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 26 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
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

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 26 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 25 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 26 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 25 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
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
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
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
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc13 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 2 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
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
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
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
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Search trees as data, and their checker.

/-- A search tree: `U` and `L` are the two contradictions, `W N' F t` moves the closure to `N'` (with the factors
`F`) and goes on with `t`, `B y t1 t2` splits on whether `y` is a simple prime. -/
inductive T where
  | U : T
  | L : T
  | W : ℕ → List ℕ → T → T
  | B : ℕ → T → T → T

/-- The checker of a tree at the state `X`, `Y`, `N`. -/
def chk : T → List ℕ → List ℕ → ℕ → Bool
  | T.U, X, _, _ => upOk X
  | T.L, X, _, N => lowOk X N
  | T.W N' F t, X, Y, N => winOk X Y F N N' && chk t X Y N'
  | T.B y t1 t2, X, Y, N => decide (y ∉ X) && chk t1 (y :: X) Y N && chk t2 X (y :: Y) N

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : T) (X Y : List ℕ) (N : ℕ), chk t X Y N = true → St P X Y N → False
  | T.U, _, _, _, h, hs => up_kill C hs h
  | T.L, _, _, _, h, hs => low_kill C hs h
  | T.W N' F t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y N' h.2 (extend C hs h.1)
  | T.B y t1 t2, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : y ∈ P
    · exact sound C t1 (y :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C t2 X (y :: Y) N h.2 (excl hs hy)

-- Section 7. The search tree (found by an exact search; the kernel runs the checker on it).

set_option maxRecDepth 1000000 in
/-- The search tree: 2227 nodes (1113 splits, 82 upper and 1032 lower contradictions), 2353 windows. -/
def tree : T :=
  let a : List ℕ := [3, 7];
  let b : List ℕ := [3, 5, 7];
  let c : List ℕ := [3, 5];
  let d : List ℕ := [3];
  let e : List ℕ := [3, 11];
  let f : List ℕ := [];
  let g : List ℕ := [3, 5, 47];
  let h : List ℕ := [3, 5, 7, 47];
  let i : List ℕ := [3, 5, 11];
  let j : List ℕ := [3, 5, 7, 97];
  let k : List ℕ := [3, 5, 23];
  let l : List ℕ := [3, 7, 11];
  let m : List ℕ := [3, 23];
  let n : List ℕ := [3, 7, 97];
  let o : List ℕ := [3, 5, 19];
  let p : List ℕ := [3, 5, 17];
  let q : List ℕ := [3, 5, 7, 19];
  let r : List ℕ := [3, 5, 31];
  let s : List ℕ := [3, 11, 13];
  let t : List ℕ := [3, 7, 19];
  let u : List ℕ := [3, 5, 89, 139];
  let v : List ℕ := [3, 7, 181];
  let w : List ℕ := [3, 7, 233];
  let x : List ℕ := [3, 5, 7, 13];
  let y : List ℕ := [3, 7, 13];
  let z : List ℕ := [3, 5, 13];
  let a1 : List ℕ := [3, 5, 7, 23];
  let b1 : List ℕ := [3, 19];
  let c1 : List ℕ := [3, 5, 7, 11];
  let d1 : List ℕ := [3, 13];
  let e1 : List ℕ := [3, 7, 17];
  let f1 : List ℕ := [3, 5, 29];
  let g1 : List ℕ := [3, 5, 7, 17];
  let h1 : List ℕ := [3, 19, 23];
  let i1 : List ℕ := [3, 47];
  let j1 : List ℕ := [3, 31];
  let k1 : List ℕ := [3, 5, 41];
  let l1 : List ℕ := [3, 5, 13, 17, 29];
  let m1 : List ℕ := [3, 5, 7, 113];
  let n1 : List ℕ := [3, 5, 7, 47, 113];
  let o1 : List ℕ := [3, 5, 7, 47, 541];
  let p1 : List ℕ := [3, 11, 23];
  let q1 : List ℕ := [3, 5, 7, 13, 17];
  let r1 : List ℕ := [5];
  let s1 : List ℕ := [3, 5, 7, 71];
  let t1 : List ℕ := [3, 5, 7, 43];
  let u1 : List ℕ := [3, 5, 7, 11, 71, 1249];
  let v1 : List ℕ := [3, 7, 31];
  let w1 : List ℕ := [3, 5, 43];
  let x1 : List ℕ := [5, 7, 47];
  let y1 : List ℕ := [3, 31, 257];
  let z1 : List ℕ := [3, 5, 31, 317];
  let a2 : List ℕ := [3, 5, 31, 257];
  let b2 : List ℕ := [3, 5, 47, 541];
  let c2 : List ℕ := [3,
  5];
  let d2 : List ℕ := [3, 5, 11, 13];
  let e2 : List ℕ := [3, 5, 23, 29];
  let f2 : List ℕ := [3, 139];
  let g2 : List ℕ := [5, 7, 13, 17];
  let h2 : List ℕ := [3, 5, 7, 11, 1249];
  let i2 : List ℕ := [3, 7, 23];
  let j2 : List ℕ := [3, 5, 7, 11, 181];
  let k2 : List ℕ := [3, 233];
  let l2 : List ℕ := [3, 41];
  let m2 : List ℕ := [7, 11];
  let n2 : List ℕ := [3, 131];
  let o2 : List ℕ := [7, 181];
  let p2 : List ℕ := [3, 37];
  let q2 : List ℕ := [3, 7, 113, 1531];
  let r2 : List ℕ := [3, 5, 11, 29, 31, 41, 61, 317];
  let s2 : List ℕ := [3, 7, 17, 9241];
  let t2 : List ℕ := [5, 7];
  let u2 : List ℕ := [7];
  let v2 : List ℕ := [3, 17, 23];
  let w2 : List ℕ := [3, 5,
  7];
  let x2 : List ℕ := [3, 17];
  let y2 : List ℕ := [3, 7, 47];
  let z2 : List ℕ := [3, 5, 11, 31];
  let a3 : List ℕ := [3, 5, 7, 181];
  let b3 : List ℕ := [3, 5, 7, 233];
  let c3 : List ℕ := [3, 5, 13, 19];
  let d3 : List ℕ := [3, 7, 11, 13];
  let e3 : List ℕ := [3, 5, 7, 73];
  let f3 : List ℕ := [3, 5, 7, 31];
  let g3 : List ℕ := [3, 19, 1531];
  let h3 : List ℕ := [3, 7, 11, 31, 37, 233];
  let i3 : List ℕ := [3, 5, 7, 31, 79, 2731];
  let j3 : List ℕ := [31, 257];
  let k3 : List ℕ := [5, 11];
  let l3 : List ℕ := [3, 37, 233];
  let m3 : List ℕ := [3, 5, 7, 29, 89, 139];
  let n3 : List ℕ := [3, 11, 19];
  let o3 : List ℕ := [3, 5, 139];
  let p3 : List ℕ := [3, 7, 53, 71, 1249];
  let q3 : T := .B 131071 .L .L;
  let r3 : T := .W 12304381 g .L;
  let s3 : T := .B 262111 .L .L;
  let t3 : T := .B 4194271 (.W 6152191 d (.B 6152191 (.W 12304381 h .L) (.W 12304381 o1 .L))) (.W 6152191 d (.B 6152191 r3 (.W 12304381 b2 .L)));
  let u3 : T := .W 2096893 f (.B 2096893 (.W 4193785 j .L) (.W 4193785 j .L));
  let v3 : T := .B 6152191 .L .L;
  let w3 : T := .W 49217527 j3 (.B 49217527 .L .L);
  let x3 : T := .B 524287 .L .L;
  let y3 : T := .W 6152191 d (.B 6152191 (.W 12304381 h .L) (.W 12304381 [3, 5, 7, 47, 647] .L));
  let z3 : T := .B 15607 .L .L;
  let a4 : T := .W 157 f (.B 157 .L .L);
  let b4 : T := .B 1994623 .L .L;
  let c4 : T := .W 3901 k .L;
  let d4 : T := .W 1310719 d (.B 1310719 (.W 2621437 a .L) (.W 2621437 [3, 7, 311] .L));
  let e4 : T := .B 67108351 .L .L;
  let f4 : T := .B 33548287 .L .L;
  let g4 : T := .B 31231 .L .L;
  let h4 : T := .W 131071 n q3;
  let i4 : T := .W 9621943 g (.B 9621943 (.W 19243885 a .L) (.W 19243885 a .L));
  let j4 : T := .W 625 a .L;
  let k4 : T := .B 153976831 .L .L;
  let l4 : T := .W 196870105 [3, 5, 7, 19, 31] (.W 393740209 b .L);
  let m4 : T := .W 150343 f (.B 150343 (.W 262111 m s3) (.W 262111 m s3));
  let n4 : T := .B 98435053 (.W 196870105 b .L) (.W 196870105 b .L);
  let o4 : T := .W 196870105 q .L;
  let p4 : T := .B 49211527 .L .L;
  let q4 : T := .W 31231 d (.B 31231 (.W 62461 a .L) (.W 62461 a .L));
  let r4 : T := .W 20023 d (.B 20023 (.W 40045 a .L) (.W 40045 a .L));
  let s4 : T := .W 62461 v .L;
  let t4 : T := .W 12304381 h .L;
  let u4 : T := .W 3989245 n (.W 6152191 k1 (.B 6152191 r3 r3));
  let v4 : T := .B 131071 (.W 262141 d .L) (.W 262141 d .L);
  let w4 : T := .W 444517 [3, 11, 47] (.B 444517 .L .L);
  let x4 : T := .W 751 a (.B 751 (.W 1501 a .L) (.W 1501 a .L));
  let y4 : T := .B 15583 .L .L;
  let z4 : T := .B 15493 .L .L;
  .W 3 f (.B 3 (.W 5 f (.W 9 f (.W 11 d (.B 11 (.W 19 d (.B 19 (.W 31 d (.B 31 .U (.W 37 f (.B 37 .U (.W 43 f (.B 43 .U (.W 85 d (.W 127 d (.B 127 (.W 151 f (.B 151 (.W 301 i (.W 601 a (.W 1201 o (.W 2401 v2 .L)))) (.W 301 i (.W 601 a (.W 607 f (.B 607 (.W 1213 o .L) (.W 1213 o .L))))))) (.W 151 f (.B 151 (.W 301 c (.W 601 a .L)) (.W 301 c (.W 601 a .L))))))))))))) (.W 31 d (.B 31 (.W 43 d (.B 43 (.W 61 f (.B 61 (.W 79 d (.B 79 .U (.W 127 k3 (.B 127 .U (.W 253 d (.W 487 l (.B 487 .U (.W 859 a (.B 859 .U (.W 1279 m (.B 1279 .U (.W 1951 c (.B 1951 (.W 3901 h1 (.W 5119 i1 (.B 5119 .U (.W 5503 f (.B 5503 .U (.W 8191 d (.B 8191 .U (.W 13759 d (.B 13759 (.W 15607 f (.B 15607 .U (.W 31213 a (.W 62425 a (.W 124849 [3, 13, 149] (.W 131071 d (.B 131071 (.W 249727 d (.B 249727 .U (.W 499453 n3 (.W 524287 d (.B 524287 (.W 1048573 [3, 13, 967] (.W 1048573 f (.B 1048573 .U (.W 2097145 a (.W 3995647 a (.B 3995647 (.W 4194271 f (.B 4194271 .U (.W 8388541 [3, 5, 929, 2647] (.W 16777081 i1 (.W 16777183 [71] (.B 16777183 .U (.W 33554365 [3, 5, 79] (.W 67108351 j1 (.B 67108351 (.W 134216701 a1 (.W 268433401 v1 (.W 536866801 x (.W 536866807 f (.B 536866807 (.W 1073733613 k2 (.W 2147467225 [3, 5, 29, 311, 659] .L)) (.W 1073733613 k2 (.W 2147467225 [3, 5, 311, 659] .L))))))) (.W 134216701 a1 (.W 268433401 a (.W 536866801 [3, 5,
  7, 11, 13] .L)))))))))))) (.W 4194271 f (.B 4194271 (.W 8388541 [3, 5, 929] (.W 16777081 [3, 7, 19, 47] (.W 16777183 d (.B 16777183 .U (.W 33554167 [3, 79] (.B 33554167 (.W 67108333 [3, 31, 103, 3109] (.W 134216665 g1 (.W 255721471 y (.B 255721471 (.W 511442941 x (.W 511442941 f (.B 511442941 (.W 1022885881 k2 (.W 1073733343 [19] (.B 1073733343 (.W 2147466685 [3, 5, 311] (.W 2147483647 c (.B 2147483647 (.W 4294967293 [3, 17, 59] (.W 8589934585 s2 (.W 17179869169 b (.W 34359738337 w1 (.W 68719476673 [3, 31, 797, 20897, 23039] (.W 137438953345 [3, 7, 17,
  19] .L)))))) (.W 4294967293 [3, 17, 59] (.W 8589934585 e1 (.W 17179869169 b (.W 34359738337 w1 .L))))))) (.W 2147466685 [3, 5, 311] (.W 2147483647 d (.B 2147483647 (.W 4294967293 [3, 5, 17,
  59] (.W 8589934585 [3, 7, 9241] (.W 17179869169 g1 .L))) (.W 4294967293 [3, 5, 17, 59] (.W 8589934585 a .L)))))))) (.W 1022885881 k2 (.W 1073733343 d (.B 1073733343 (.W 2147466685 [3,
  5, 13, 311] (.W 2147483647 c (.B 2147483647 (.W 4294967293 [3, 59] (.W 8589934585 s2 .L)) (.W 4294967293 [3, 59] (.W 8589934585 e1 .L))))) (.W 2147466685 [3, 5, 13, 311] (.W 2147483647 d (.B 2147483647 (.W 4294967293 [3, 5, 59] (.W 8589934585 s2 .L)) (.W 4294967293 [3, 5, 59] .L)))))))))) (.W 511442941 x (.W 1022885881 [3, 233, 659] (.W 1073733343 [7417] (.B 1073733343 (.W 2147466685 [3, 5, 307, 311] .L) (.W 2147466685 [3, 5, 307, 311] .L))))))))) (.W 67108333 [3, 31, 103,
  3109] (.W 134216665 b (.W 255721471 [3, 7, 13, 229] (.B 255721471 (.W 511442941 y .L) (.W 511442941 y .L))))))))))) (.W 8388541 [3, 5, 929] (.W 16777081 [3, 19, 47] (.W 16777183 [71] (.B 16777183 (.W 33554365 [3, 79] (.W 67108351 [3, 5, 31, 103, 3109] e4)) (.W 33554365 [3, 79] (.W 67108351 [3, 31, 103, 3109] e4)))))))))))))) (.W 1048573 [3, 13, 967] (.W 2097145 [3,
  7] (.W 3995647 a (.B 3995647 (.W 4194271 f (.B 4194271 (.W 8388541 [3, 929, 2647] .L) (.W 8388541 [3,
  929, 2647] .L))) (.W 4194271 f (.B 4194271 (.W 8388541 [3, 929] .L) (.W 8388541 [3, 929] .L)))))))))))) (.W 249727 d (.B 249727 (.W 499453 b1 (.W 524287 [19] (.B 524287 (.W 1048573 d (.W 1048573 f (.B 1048573 (.W 2097145 b (.W 4194289 b .L)) (.W 2097145 b (.W 4194289 a .L))))) (.W 1048573 d (.W 2097145 b .L))))) (.W 499453 b1 (.W 524287 d (.B 524287 (.W 1048573 [3,
  967] (.W 1048573 f (.B 1048573 (.W 2097145 a .L) (.W 2097145 a .L)))) (.W 1048573 [3, 967] .L))))))))))))) (.W 15607 f (.B 15607 (.W 20479 d (.B 20479 .U (.W 40957 b (.W 81913 m (.W 81919 f (.B 81919 (.W 131071 [5, 83] (.B 131071 .U (.W 262141 b1 (.W 499423 c (.B 499423 (.W 524287 f (.B 524287 (.W 655351 f (.B 655351 (.W 1048573 c (.B 1048573 .U (.W 2097145 a (.W 4194289 a (.W 5242807 c (.B 5242807 (.W 10485613 g (.W 10485613 f (.B 10485613 (.W 16777183 c (.B 16777183 (.W 33554365 k1 .L) (.W 33554365 k1 .L))) (.W 16777183 c (.B 16777183 (.W 33554365 l2 .L) (.W 33554365 l2 .L)))))) (.W 10485613 g (.W 16777183 c (.B 16777183 .L .L))))))))) (.W 1048573 c (.B 1048573 (.W 2097145 a (.W 4194289 [3, 5, 7,
  127] (.W 7045033 c (.B 7045033 (.W 14090065 y2 .L) (.W 14090065 [3, 7, 13, 47] .L))))) (.W 2097145 a (.W 4194289 [3, 7, 127] (.W 7045033 c (.B 7045033 .L .L)))))))) (.W 655351 f (.B 655351 (.W 1310701 c (.W 2621401 a (.W 5242801 a .L))) (.W 1310701 c (.W 2621401 a .L)))))) (.W 524287 f (.B 524287 (.W 655351 f (.B 655351 (.W 1048573 d (.B 1048573 (.W 2097145 w2 (.W 4194289 b (.W 5242807 d (.B 5242807 (.W 10485613 [5, 7, 47, 59, 71] .L) (.W 10485613 [5,
  7, 47, 59, 71] .L))))) (.W 2097145 b (.W 4194289 a (.W 5242807 c (.B 5242807 .L .L)))))) (.W 1048573 d (.B 1048573 (.W 2097145 b (.W 4194289 [3, 5, 7, 127] .L)) (.W 2097145 b (.W 4194289 [3, 7, 127] .L)))))) (.W 655351 f (.B 655351 (.W 1310701 d (.W 2621401 t2 .L)) (.W 1310701 d (.W 2621401 b .L))))))))))) (.W 131071 [3, 5, 83] (.B 131071 (.W 262141 [3, 137] (.W 499423 [3,
  5, 11, 31] (.B 499423 (.W 524287 d (.B 524287 (.W 1048573 [3, 5, 13, 41] (.W 1048573 f (.B 1048573 (.W 1310719 d (.B 1310719 (.W 2621437 b (.W 4194271 a (.B 4194271 .L .L))) (.W 2621437 [3, 5, 7,
  311] .L))) d4))) (.W 1048573 [3, 5, 13, 41] d4))) (.W 524287 d (.B 524287 (.W 1048573 [3, 13, 41] (.W 1048573 f (.B 1048573 (.W 1310719 d1 (.B 1310719 (.W 2621437 b .L) (.W 2621437 [3, 5, 7, 311] .L))) (.W 1310719 d1 (.B 1310719 (.W 2621437 [3,
  5, 7] .L) (.W 2621437 [3, 5, 7, 311] .L)))))) (.W 1048573 [3, 13, 41] (.W 1310719 d1 (.B 1310719 .L .L)))))))) (.W 262141 [3, 137] (.W 499423 z2 (.B 499423 (.W 524287 f (.B 524287 (.W 1048573 k1 .L) (.W 1048573 k1 .L))) (.W 524287 f (.B 524287 (.W 1048573 l2 .L) (.W 1048573 l2 .L)))))))))))))) (.W 20479 d (.B 20479 (.W 40957 b (.W 81913 [3, 7, 149] (.W 131071 [3,
  83] (.B 131071 (.W 249727 [3, 5, 173] (.B 249727 (.W 499453 i (.W 524287 b1 (.B 524287 (.W 1048573 [3, 13, 67] .L) (.W 1048573 [3, 13, 67] .L)))) (.W 499453 i .L))) (.W 249727 [3, 5, 173] (.B 249727 (.W 499453 c .L) (.W 499453 c .L))))))) (.W 39019 b (.B 39019 (.W 78037 d (.W 131071 [73, 83] v4)) (.W 78037 [3, 23, 149] (.W 81919 d (.B 81919 (.W 131071 [3, 83] (.B 131071 (.W 249727 o (.B 249727 .L .L)) (.W 249727 o (.B 249727 .L .L)))) (.W 131071 [3, 83] (.B 131071 (.W 249727 [3, 5, 7, 137] (.B 249727 .L .L)) .L)))))))))))))))))))) (.W 3901 h1 (.W 5119 a (.B 5119 (.W 5503 r1 (.B 5503 (.W 8191 [37] (.B 8191 (.W 16381 f1 (.W 16381 f (.B 16381 (.W 31231 d (.B 31231 (.W 62461 [7, 31, 181] (.W 124921 a (.W 131071 a (.B 131071 .U (.W 262141 x (.W 524281 b1 (.W 524287 f (.B 524287 (.W 1048573 [3, 17, 43, 97] (.W 1048573 f (.B 1048573 .U (.W 2097145 k2 (.W 2620927 a (.B 2620927 (.W 5241853 b (.W 10483705 [3, 7, 19, 47] (.W 16777183 [3, 11, 31] (.B 16777183 (.W 33548287 c (.B 33548287 (.W 67096573 [3, 5, 19, 31] .L) (.W 67096573 [3, 5, 19, 31] .L))) (.W 33548287 c f4))))) (.W 5241853 b (.W 10483705 y2 (.W 16777183 [3, 7, 11, 31] (.B 16777183 (.W 33548287 d f4) (.W 33548287 d f4))))))))))) (.W 1048573 [3, 17, 43, 97] (.W 2097145 k2 (.W 2620927 u2 (.B 2620927 (.W 5241853 b .L) (.W 5241853 b .L))))))))))))) (.W 62461 [7, 31, 181] (.W 124921 d (.W 131071 m2 (.B 131071 (.W 262141 b (.W 499711 e (.B 499711 (.W 524287 b1 (.B 524287 (.W 1048573 [3, 13, 17, 43,
  53] .L) (.W 1048573 [3, 13, 17, 43, 53] .L))) (.W 524287 b1 (.B 524287 (.W 624517 f (.B 624517 .L (.W 1048573 [3, 5, 13, 17, 43] (.B 1048573 .L .L)))) .L))))) (.W 262141 b (.W 499711 d (.B 499711 .L .L))))))))) (.W 31231 d (.B 31231 (.W 62461 v1 (.W 124921 a (.W 131071 d (.B 131071 (.W 262111 [5, 7, 13] (.B 262111 (.W 524221 e .L) .L)) (.W 262111 [5, 7, 13] s3))))) (.W 62461 v1 (.W 124921 a (.W 131071 e (.B 131071 (.W 262111 b s3) .L))))))))) (.W 16381 f1 (.W 31231 d (.B 31231 (.W 62461 [7, 31] .L) (.W 62461 [7, 31] .L)))))) (.W 8191 [37] (.B 8191 (.W 16381 [3, 29] (.W 16381 f (.B 16381 (.W 20983 d (.B 20983 (.W 41965 [7, 31,
  181] (.W 83929 c .L)) (.W 31231 r1 (.B 31231 (.W 62461 [3, 7, 31, 181] (.W 124921 [3, 7, 83] .L)) (.W 62461 [3, 7, 31, 181] .L))))) (.W 20983 d (.B 20983 (.W 41965 v1 (.W 83929 b .L)) (.W 31231 r1 (.B 31231 (.W 62461 v1 .L) (.W 62461 v1 .L)))))))) (.W 16381 [3, 29] (.W 20983 d (.B 20983 (.W 41965 [7, 31] .L) (.W 31231 r1 g4)))))))) (.W 5503 r1 (.B 5503 (.W 8191 [37] (.B 8191 (.W 16381 c (.W 16381 f (.B 16381 (.W 20479 n2 (.B 20479 (.W 31231 d (.B 31231 (.W 62461 o2 (.W 124921 a .L)) (.W 62461 o2 (.W 124921 d .L)))) (.W 31231 d (.B 31231 s4 s4)))) (.W 20479 n2 (.B 20479 q4 q4))))) (.W 16381 c (.W 20479 n2 (.B 20479 (.W 31231 d g4) (.W 31231 d g4)))))) (.W 8191 p2 (.B 8191 (.W 13759 d (.B 13759 (.W 16381 d (.B 16381 (.W 31231 a (.B 31231 s4 .L)) (.W 31231 a g4))) (.W 16381 d (.B 16381 (.W 20479 n2 (.B 20479 (.W 20983 f (.B 20983 (.W 41965 o2 .L) (.W 31231 r1 (.B 31231 s4 s4)))) (.W 20983 f (.B 20983 (.W 41965 v .L) (.W 31231 c (.B 31231 (.W 62461 [3, 7, 23, 181] .L) .L)))))) (.W 20479 n2 (.B 20479 (.W 20983 f (.B 20983 (.W 41965 a .L) (.W 31231 r1 g4))) (.W 20983 f (.B 20983 (.W 41965 a .L) (.W 31231 c g4))))))))) (.W 13759 d (.B 13759 (.W 27517 d .L) (.W 20479 n2 (.B 20479 .L .L)))))))))))))))))))))))) (.W 79 d (.B 79 (.W 127 c (.B 127 .U (.W 157 f (.B 157 .U (.W 313 d1 (.W 625 a (.W 631 f (.B 631 (.W 991 d (.B 991 (.W 1981 z (.W 3961 i2 (.W 5503 a (.B 5503 (.W 7927 f (.B 7927 .L .L)) (.W 7927 f (.B 7927 .L .L)))))) (.W 1981 z (.W 3961 k .L)))) (.W 991 d (.B 991 (.W 1981 c (.W 3961 i2 .L)) (.W 1981 c (.W 3961 a1 .L)))))))))))) (.W 127 c (.B 127 (.W 253 d1 (.W 505 l (.W 619 a (.B 619 (.W 1237 c (.W 1237 f (.B 1237 (.W 2473 k .L) (.W 2473 k .L)))) (.W 859 d (.B 859 (.W 991 f (.B 991 (.W 1981 p .L) (.W 1981 p .L))) (.W 991 f (.B 991 (.W 1279 c (.B 1279 (.W 2557 a1 .L) (.W 2539 a1 (.B 2539 .L .L)))) (.W 1279 c2 (.B 1279 (.W 2557 k .L) (.W 2539 [3, 5, 23, 37] (.B 2539 .L .L)))))))))))) (.W 253 d1 (.W 505 l (.W 619 u2 (.B 619 .L .L)))))))))) (.W 61 f (.B 61 (.W 79 d (.B 79 (.W 127 e (.B 127 (.W 157 f (.B 157 .U (.W 313 i (.W 487 d (.B 487 (.W 631 a (.B 631 .U (.W 1261 [3, 5,
  7, 19] (.W 2521 m (.W 5041 g1 (.W 8191 p2 (.B 8191 (.W 10111 f (.B 10111 (.W 15583 a (.B 15583 (.W 16381 r1 (.B 16381 (.W 32761 e3 .L) (.W 32761 e3 .L))) (.W 16381 r1 (.B 16381 (.W 32761 [3, 7, 73] .L) .L)))) (.W 13903 a (.B 13903 .L (.W 15583 f y4))))) (.W 10111 f (.B 10111 (.W 15583 a y4) (.W 13903 a (.B 13903 .L .L))))))))))) (.W 631 a (.B 631 (.W 1261 o (.W 1951 d1 (.B 1951 (.W 3901 k (.W 7801 [3, 7, 17, 37, 47] (.W 8191 d (.B 8191 (.W 15607 a (.B 15607 (.W 16381 r1 (.B 16381 (.W 27763 [3, 7, 61] (.B 27763 .L .L)) .L)) .L)) (.W 15607 a z3))))) (.W 2683 m (.B 2683 (.W 5365 e1 (.W 8191 c (.B 8191 (.W 16381 c .L) (.W 16381 c .L)))) (.W 5365 [3, 5, 7,
  17] (.W 8191 p2 (.B 8191 (.W 15493 b z4) .L)))))))) (.W 1261 o (.W 1951 d (.B 1951 (.W 3901 a1 (.W 7801 [3, 17, 37, 47] .L)) (.W 2683 i2 (.B 2683 (.W 5365 [3,
  17] .L) (.W 5365 p .L))))))))))))) (.W 157 f (.B 157 (.W 313 c (.W 313 f (.B 313 (.W 487 d (.B 487 .U (.W 973 [5, 7, 19] (.W 1945 d (.W 1951 f (.B 1951 (.W 2503 [23] (.B 2503 (.W 5005 [3, 5,
  47] (.W 8191 c (.B 8191 (.W 15607 a (.B 15607 (.W 16381 f (.B 16381 (.W 20023 d (.B 20023 (.W 40045 v (.W 80089 c .L)) (.W 40045 v .L))) (.W 20023 d (.B 20023 (.W 40045 [3,
  7] .L) (.W 40045 a .L))))) (.W 16381 f (.B 16381 (.W 20023 d (.B 20023 (.W 40045 v .L) (.W 40045 v .L))) r4)))) (.W 15607 a (.B 15607 r4 (.W 20023 d (.B 20023 .L .L))))))) (.W 5005 g (.W 8191 d (.B 8191 (.W 15607 x1 (.B 15607 (.W 16381 f (.B 16381 (.W 32761 a .L) .L)) .L)) (.W 15607 x1 z3)))))) (.W 2503 [23] (.B 2503 (.W 2683 f (.B 2683 (.W 5365 c (.W 8191 r1 (.B 8191 (.W 16381 d (.W 16381 f (.B 16381 (.W 20023 d (.B 20023 (.W 40045 [7, 13, 181] .L) .L)) (.W 20023 d (.B 20023 .L .L))))) (.W 16381 d .L)))) (.W 5365 c (.W 8191 p2 (.B 8191 (.W 16381 b .L) (.W 16381 b .L)))))) (.W 2683 f (.B 2683 (.W 5365 d (.W 8191 r1 (.B 8191 (.W 16381 c .L) .L))) (.W 5365 c (.W 8191 p2 (.B 8191 (.W 16381 h .L) .L))))))))))))) (.W 487 d (.B 487 (.W 973 t (.W 1945 b (.W 3889 k .L))) (.W 973 t (.W 1945 c (.W 1951 f (.B 1951 c4 (.W 2683 m (.B 2683 .L .L))))))))))) (.W 313 c (.W 487 d (.B 487 (.W 631 u2 (.B 631 (.W 1261 t (.W 2521 [3, 13, 23] .L)) (.W 1261 t .L))) (.W 631 u2 (.B 631 (.W 1261 b1 .L) (.W 1261 b1 .L)))))))))) (.W 109 d (.B 109 (.W 127 [11] (.B 127 (.W 253 a (.W 487 e (.B 487 (.W 973 y (.W 1945 b (.W 3889 p1 .L))) (.W 973 y (.W 1945 c .L))))) (.W 253 a (.W 487 d (.B 487 (.W 973 [7, 13] .L) (.W 973 [7, 13] .L)))))) (.W 127 [11] (.B 127 (.W 253 c (.W 439 e (.B 439 (.W 487 f (.B 487 (.W 877 a (.B 877 (.W 1753 b .L) .L)) (.W 877 a (.B 877 .L .L)))) (.W 487 f (.B 487 (.W 973 t .L) (.W 973 t .L)))))) (.W 253 c (.W 439 e (.B 439 .L .L))))))))) (.W 79 d (.B 79 (.W 127 d (.B 127 (.W 157 f (.B 157 (.W 313 d2 (.W 313 f (.B 313 (.W 625 a (.W 991 o (.B 991 (.W 1981 c .L) (.W 1981 f1 .L)))) (.W 625 a (.W 991 b1 (.B 991 (.W 1981 c .L) .L)))))) (.W 313 [3, 5,
  11, 13] j4))) (.W 157 f (.B 157 (.W 313 z (.W 313 f (.B 313 j4 j4))) (.W 313 z j4))))) (.W 109 d (.B 109 (.W 127 d (.B 127 (.W 253 [7, 13] (.W 505 e .L)) (.W 253 [7, 13] (.W 505 d .L)))) (.W 127 d (.B 127 (.W 253 [3, 5,
  13] (.W 439 e (.B 439 .L .L))) (.W 253 z .L))))))))))) (.W 43 d (.B 43 (.W 79 d (.B 79 (.W 127 r1 (.B 127 (.W 157 f (.B 157 (.W 313 e (.W 313 f (.B 313 j4 j4))) (.W 313 e j4))) (.W 157 f (.B 157 (.W 313 d .L) (.W 313 d .L))))) (.W 127 r1 (.B 127 (.W 253 d .L) (.W 253 d .L))))) (.W 79 d (.B 79 (.W 127 d (.B 127 (.W 157 f (.B 157 (.W 313 i .L) (.W 313 i .L))) a4)) (.W 109 d (.B 109 .L (.W 127 f (.B 127 (.W 253 c .L) .L)))))))))))) (.W 19 d (.B 19 (.W 23 f (.B 23 (.W 31 f (.B 31 (.W 37 f (.B 37 (.W 61 d (.B 61 .U (.W 73 d (.B 73 .U (.W 127 a (.B 127 .U (.W 253 d1 (.W 367 c (.B 367 (.W 733 a (.W 733 f (.B 733 (.W 991 f (.B 991 (.W 1981 b (.W 3961 i2 (.W 7921 i (.W 7927 f (.B 7927 (.W 8191 f (.B 8191 (.W 16381 [3, 83] .L) (.W 16381 [3, 83] .L))) (.W 8191 f (.B 8191 (.W 16381 d .L) .L))))))) (.W 1981 b (.W 2293 m (.B 2293 (.W 4585 d .L) (.W 3967 d (.B 3967 (.W 7933 i .L) (.W 7933 i .L)))))))) (.W 991 f (.B 991 (.W 1981 a (.W 3961 a1 .L)) (.W 1981 a (.W 2293 m (.B 2293 (.W 4585 c .L) (.W 3967 c (.B 3967 .L .L)))))))))) (.W 733 a (.W 991 d (.B 991 (.W 1471 a (.B 1471 (.W 2941 [3, 7,
  23] .L) (.W 2941 i2 .L))) (.W 1471 a (.B 1471 (.W 2293 m (.B 2293 .L .L)) (.W 2293 [3,
  23] (.B 2293 .L .L)))))))))))))))) (.W 61 d (.B 61 (.W 121 a (.W 127 [11] (.B 127 (.W 151 f (.B 151 (.W 301 e (.W 367 u2 (.B 367 .U (.W 487 f (.B 487 (.W 973 a (.W 1471 g1 (.B 1471 .U (.W 2941 m (.W 4831 p (.B 4831 (.W 8191 a (.B 8191 .U (.W 9661 f (.B 9661 .U (.W 15583 a (.B 15583 .U (.W 31165 i (.W 62329 c1 (.W 94207 b (.B 94207 (.W 131071 a (.B 131071 (.W 154591 f (.B 154591 (.W 309181 [3, 5, 11, 23, 29] (.W 524287 [3, 11, 41] (.B 524287 (.W 1048573 [3, 5, 13, 17] (.W 1048573 f (.B 1048573 (.W 1236727 d (.B 1236727 (.W 2473453 [3, 5, 7, 37] .L) .L)) (.W 1236727 d (.B 1236727 .L .L))))) (.W 1048573 [3, 5, 13, 17] .L)))) (.W 309181 [3, 5, 11, 23,
  29] (.W 524287 e (.B 524287 (.W 1048573 l1 .L) (.W 1048573 l1 .L)))))) (.W 154591 f (.B 154591 (.W 309181 e2 (.W 524287 [3, 11, 41] (.B 524287 (.W 1048573 p .L) .L))) (.W 309181 e2 (.W 524287 e x3)))))) (.W 131071 a (.B 131071 (.W 154591 f (.B 154591 (.W 309181 [3, 5, 11, 23, 71] (.W 524287 [3, 7, 11, 41] (.B 524287 (.W 1048573 q1 .L) (.W 1048573 q1 .L)))) (.W 309181 [3, 5, 11, 23, 71] (.W 524287 l x3)))) (.W 154591 f (.B 154591 (.W 309181 [3, 5, 23, 71] (.W 524287 [3, 7, 11,
  41] x3)) (.W 309181 [3, 5, 23, 71] .L))))))))))))))) (.W 8191 a (.B 8191 (.W 15583 [3,
  7, 29] (.B 15583 (.W 16381 r1 (.B 16381 (.W 32761 c1 (.W 65521 a3 (.W 94207 d1 (.B 94207 .U (.W 131071 a (.B 131071 .U (.W 262141 s1 (.W 524281 [3, 5, 7, 17, 19] (.W 524287 f (.B 524287 .U (.W 889087 k (.B 889087 .U (.W 1778173 [3, 5, 7, 17, 19] (.W 1994623 d (.B 1994623 .U (.W 2991103 b3 (.B 2991103 (.W 5982205 a1 (.W 11964409 h (.W 18824263 d (.B 18824263 (.W 23928823 f (.B 23928823 (.W 33548287 f (.B 33548287 (.W 67096573 [5,
  31] (.W 134193145 [3, 397] (.W 268386289 [3, 7, 11, 401] (.W 536772577 c (.W 1073545153 [3, 5, 233] (.W 2147090305 [3, 1483] .L)))))) (.W 67096573 [5, 31] (.W 134193145 d (.W 268386289 [7, 11, 401, 1381] (.W 536772577 d .L)))))) (.W 33548287 f (.B 33548287 (.W 67096573 r (.W 134193145 [3, 5, 397] (.W 268386289 l .L))) (.W 67096573 r (.W 134193145 c .L)))))) (.W 19788247 f (.B 19788247 (.W 23928823 f (.B 23928823 (.W 47857645 [11, 31, 139] (.W 95715289 c (.W 191430577 w2 (.W 382861153 [3, 401] .L)))) (.W 47857645 [11, 31, 139] (.W 95715289 d (.W 191430577 t2 .L))))) (.W 23928823 [11] (.B 23928823 (.W 33548287 [139] (.B 33548287 (.W 67096573 r (.W 134193145 [3, 5,
  7, 397] (.W 268386289 [3, 7, 401] .L))) (.W 67096573 r (.W 79152991 c (.B 79152991 (.W 158305981 b .L) (.W 158305981 [3, 5, 7, 1381] .L)))))) (.W 33548287 [139] (.B 33548287 (.W 67096573 j1 (.W 134193145 [3, 5, 7, 397] .L)) (.W 67096573 j1 (.W 79152991 c (.B 79152991 (.W 158305981 t2 .L) (.W 158305981 [3, 5, 7, 1381] .L)))))))))))))) (.W 5982205 [3, 5, 7, 23, 31, 97, 113,
  1249] (.W 11964409 [3, 5, 7, 47, 59, 103, 157] (.W 18824263 m1 (.B 18824263 (.W 33548287 [3, 7,
  67] f4) (.W 19788247 d (.B 19788247 (.W 39576493 [3, 5, 7, 31, 139] .L) (.W 33548287 [3,
  5, 7, 11, 67, 139] f4)))))))))))))))))))))))) (.W 32761 c1 (.W 65521 [3, 5, 7,
  181] (.W 94207 y (.B 94207 (.W 131071 a (.B 131071 (.W 262111 f1 (.B 262111 (.W 524221 [3, 5, 11, 17] .L) (.W 524221 [3, 5, 11, 17] .L))) (.W 262111 f1 (.B 262111 (.W 524221 [3,
  5, 17] .L) (.W 524221 p .L))))) (.W 131071 a (.B 131071 (.W 262111 s1 (.B 262111 (.W 524221 [3, 5, 7, 11, 17] .L) (.W 524221 [3, 5, 7, 11, 17] .L))) (.W 262111 s1 s3))))))))) (.W 16381 r1 (.B 16381 (.W 32761 l (.W 65521 j2 (.W 94207 d1 (.B 94207 (.W 131071 a (.B 131071 (.W 147073 f (.B 147073 (.W 294145 [3, 5, 11, 29] (.W 524287 [3, 5,
  19] x3)) (.W 294145 [3, 5, 11, 23, 29] (.W 524287 [3, 11, 17, 19] x3)))) (.W 147073 f (.B 147073 (.W 294145 f1 .L) (.W 294145 e2 .L))))) (.W 131071 a (.B 131071 (.W 147073 f (.B 147073 (.W 294145 [3, 5, 11, 71] .L) (.W 294145 [3, 5, 7, 11, 23, 71] .L))) (.W 147073 f (.B 147073 (.W 294145 [3, 5, 71] .L) (.W 294145 [3, 5, 7, 23, 71] .L))))))))) (.W 32761 [3, 7,
  11] (.W 65521 j2 (.W 94207 y (.B 94207 (.W 131071 a (.B 131071 (.W 147073 f (.B 147073 .L (.W 262111 e2 s3))) .L)) (.W 131071 a (.B 131071 (.W 147073 f (.B 147073 .L .L)) .L)))))))))) (.W 15583 [3, 7, 29] (.B 15583 (.W 31165 c1 (.W 62329 [3, 5,
  7, 181] (.W 94207 y (.B 94207 .L .L)))) (.W 31165 c1 (.W 62329 j2 .L)))))))))))) (.W 973 a (.W 1471 p (.B 1471 (.W 1951 f (.B 1951 (.W 3901 v2 (.W 4831 [3, 17, 47] (.B 4831 (.W 8191 d (.B 8191 (.W 9661 f (.B 9661 (.W 15607 u2 (.B 15607 (.W 16381 r1 (.B 16381 (.W 32761 [3, 7, 139] .L) (.W 32761 [3, 7, 139] .L))) (.W 16381 r1 (.B 16381 (.W 32761 f2 .L) (.W 32761 f2 .L))))) (.W 15607 u2 (.B 15607 (.W 16381 r1 (.B 16381 (.W 32761 a .L) (.W 32761 a .L))) (.W 16381 r1 (.B 16381 (.W 32761 d .L) (.W 32761 d .L))))))) (.W 9661 f (.B 9661 (.W 15607 u2 (.B 15607 (.W 31213 o3 .L) .L)) (.W 15607 u2 z3))))) (.W 8191 d (.B 8191 (.W 15607 a z3) (.W 15607 a z3)))))) (.W 3901 v2 (.W 4831 x2 (.B 4831 (.W 8191 p2 (.B 8191 (.W 9661 f (.B 9661 (.W 15493 u2 z4) (.W 15493 u2 z4))) (.W 9661 f (.B 9661 .L .L)))) (.W 8191 p2 (.B 8191 (.W 15493 a z4) .L))))))) (.W 1951 f (.B 1951 (.W 3901 m (.W 4831 [3, 17, 47] (.B 4831 (.W 8191 a (.B 8191 (.W 9661 f (.B 9661 (.W 15607 a z3) .L)) .L)) (.W 8191 a (.B 8191 (.W 15607 [3, 7, 29] z3) .L))))) (.W 3901 m (.W 4831 x2 (.B 4831 (.W 8191 [3, 7, 31,
  37] (.B 8191 .L .L)) (.W 8191 [3, 7, 31, 37] (.B 8191 .L .L))))))))))))))) (.W 301 e (.W 367 d (.B 367 (.W 487 f (.B 487 (.W 607 a (.B 607 (.W 733 f (.B 733 (.W 1213 b (.B 1213 (.W 2425 [3,
  5, 23] (.W 4849 p (.W 8191 e (.B 8191 (.W 15583 j1 (.B 15583 (.W 16381 r1 (.B 16381 (.W 32761 c (.W 65521 a3 (.W 131041 e1 (.W 131071 u2 (.B 131071 (.W 262141 [3, 5,
  19, 139] (.W 308101 e (.B 308101 (.W 524287 o x3) (.W 524287 o x3)))) (.W 262141 [3, 5, 19, 139] (.W 308101 d (.B 308101 .L .L)))))))) (.W 32761 c (.W 65521 b (.W 131041 e1 .L))))) (.W 16381 r1 (.B 16381 (.W 32761 c (.W 65521 [3, 5, 7,
  181] (.W 131041 e1 .L))) (.W 32761 c (.W 65521 b (.W 131041 e1 .L))))))) (.W 15583 j1 (.B 15583 (.W 31165 c (.W 62329 b .L)) (.W 31165 c (.W 62329 b .L)))))))) (.W 2425 k (.W 4849 p (.W 8191 i (.B 8191 (.W 15583 d y4) (.W 15583 d y4))))))) (.W 1213 b (.B 1213 (.W 2425 m (.W 4849 p (.W 8191 d (.B 8191 (.W 11743 [31] (.B 11743 .L .L)) .L)))) (.W 2425 m (.W 4849 p .L)))))) (.W 733 f (.B 733 (.W 1465 b (.W 2929 [3, 5, 11, 23] (.W 5857 p .L))) (.W 1465 b (.W 2929 p1 .L)))))) (.W 607 a (.B 607 (.W 733 f (.B 733 (.W 1213 c (.B 1213 (.W 1951 r1 (.B 1951 (.W 3901 k (.W 7801 [3, 11, 17, 47] .L)) (.W 3901 k (.W 7801 [3, 11, 17] .L)))) (.W 1951 r1 (.B 1951 (.W 3901 m (.W 7801 [3, 5, 11, 17, 47] .L)) (.W 3901 m .L))))) (.W 1213 c (.B 1213 (.W 1951 d (.B 1951 c4 c4)) (.W 1951 d (.B 1951 c4 c4)))))) (.W 733 f (.B 733 (.W 1465 c (.W 1951 r1 (.B 1951 (.W 3901 p1 .L) (.W 3901 [3, 7, 11, 23] .L)))) (.W 1465 c (.W 1951 d (.B 1951 (.W 3901 [3, 5, 11, 23] .L) .L))))))))) (.W 487 f (.B 487 (.W 607 a (.B 607 (.W 1213 b (.W 1213 f (.B 1213 (.W 1471 f (.B 1471 (.W 2941 k (.W 5881 p .L)) (.W 2941 k .L))) (.W 1471 f (.B 1471 (.W 2941 m .L) (.W 2941 m .L)))))) (.W 1213 b (.W 1471 d (.B 1471 (.W 2941 p1 .L) (.W 1747 f (.B 1747 .L (.W 3493 p1 .L)))))))) (.W 607 a (.B 607 (.W 1213 c (.W 1213 f (.B 1213 (.W 1471 f (.B 1471 (.W 1951 f (.B 1951 (.W 3901 [3, 5, 17,
  23] .L) (.W 3901 [3, 5, 17, 23] .L))) (.W 1951 f (.B 1951 c4 .L)))) (.W 1471 f (.B 1471 (.W 1951 f (.B 1951 (.W 3901 v2 .L) .L)) (.W 1951 f (.B 1951 .L .L))))))) (.W 1213 c (.W 1471 d (.B 1471 .L .L)))))))))))) (.W 151 f (.B 151 (.W 301 d (.W 367 u2 (.B 367 (.W 487 f (.B 487 (.W 733 a (.B 733 (.W 1465 e1 (.W 2929 k .L)) (.W 1465 e1 (.W 2929 [3,
  23] .L)))) (.W 733 a (.B 733 (.W 1465 x2 (.W 1951 r1 (.B 1951 .L .L))) (.W 1465 x2 .L))))) (.W 487 f (.B 487 (.W 973 a (.W 1471 e1 (.B 1471 .L .L))) (.W 973 a (.W 1471 x2 (.B 1471 .L .L)))))))) (.W 301 d (.W 367 d (.B 367 (.W 487 f (.B 487 (.W 607 u2 (.B 607 (.W 733 f (.B 733 (.W 1213 a (.B 1213 (.W 2425 k .L) .L)) (.W 1213 a (.B 1213 .L .L)))) (.W 733 f (.B 733 (.W 1465 a .L) (.W 1465 a .L))))) (.W 607 u2 (.B 607 (.W 733 f (.B 733 (.W 1213 d (.B 1213 .L .L)) (.W 1213 d (.B 1213 .L .L)))) (.W 733 f (.B 733 (.W 1465 d .L) .L)))))) (.W 487 f (.B 487 (.W 607 u2 (.B 607 (.W 1213 a .L) (.W 1213 a .L))) (.W 607 u2 (.B 607 (.W 1213 d .L) .L)))))))))))) (.W 121 a (.W 127 d (.B 127 (.W 151 f (.B 151 (.W 301 s (.W 367 u2 (.B 367 (.W 733 a (.W 733 f (.B 733 (.W 991 f (.B 991 .L .L)) (.W 991 f (.B 991 .L .L))))) (.W 733 [3,
  7] .L)))) (.W 301 s (.W 367 d (.B 367 (.W 607 a (.B 607 .L .L)) (.W 607 a (.B 607 .L .L))))))) (.W 151 f (.B 151 (.W 301 d1 (.W 367 u2 (.B 367 (.W 733 a .L) (.W 733 a .L)))) (.W 301 d1 (.W 367 d (.B 367 .L .L)))))))))))) (.W 37 f (.B 37 (.W 73 d (.W 73 f (.B 73 (.W 127 u2 (.B 127 (.W 253 c (.W 367 e (.B 367 (.W 733 l .L) (.W 733 l .L)))) (.W 253 c (.W 367 d (.B 367 (.W 733 m2 .L) .L))))) (.W 127 u2 (.B 127 (.W 253 d (.W 367 i (.B 367 .L .L))) (.W 253 d .L)))))) (.W 73 d (.W 127 a (.B 127 (.W 151 f (.B 151 (.W 301 e .L) (.W 301 e .L))) .L))))))) (.W 31 f (.B 31 (.W 37 f (.B 37 (.W 47 f (.B 47 (.W 61 f (.B 61 (.W 73 d (.B 73 .U (.W 127 e (.B 127 (.W 253 e (.W 487 i (.B 487 (.W 751 a (.B 751 (.W 1501 b (.W 3001 h1 (.W 6001 p (.W 6007 f (.B 6007 (.W 8191 d (.B 8191 (.W 9397 f (.B 9397 .U (.W 15583 l2 (.B 15583 (.W 16381 r1 (.B 16381 .U (.W 32761 o (.W 37591 a (.B 37591 .U (.W 75181 b (.W 131071 b (.B 131071 .U (.W 262111 q (.B 262111 .U (.W 444517 i1 (.B 444517 (.W 524287 c (.B 524287 .U (.W 1048447 [3, 17, 673] (.B 1048447 .U (.W 1994623 d (.B 1994623 (.W 3989245 s1 (.W 7978489 b (.W 15956977 [3, 5,
  47, 241] (.W 31913953 q2 (.W 63827905 [3, 5, 31, 887] .L))))) (.W 3989245 [3, 5, 7, 71,
  1249] (.W 7978489 b (.W 15956977 [3, 5, 7, 47, 241] .L))))))))) (.W 524287 c (.B 524287 (.W 1048447 [3, 5, 11, 13, 17] (.B 1048447 (.W 1048573 f (.B 1048573 .U (.W 1778071 i (.B 1778071 .U (.W 1994623 f (.B 1994623 .U (.W 2096893 d (.B 2096893 .U (.W 4193785 h2 (.W 8387569 t1 (.W 16775137 n1 (.W 16777183 d (.B 16777183 (.W 24412447 b (.B 24412447 (.W 48824893 [3, 5, 29, 31, 139] (.W 77585077 [3, 13, 317] (.B 77585077 (.W 155170153 [3, 5, 7,
  19] (.W 310340305 [3, 5, 61] .L)) (.W 155170153 [3, 5, 7, 19, 61] (.W 310340305 z .L))))) (.W 48824893 [3, 5, 29, 31, 59, 139, 211] (.W 49209343 d (.B 49209343 (.W 77585077 z1 (.B 77585077 (.W 155170153 q (.W 310340305 [3, 7, 61, 137] .L)) (.W 153976831 [3, 5, 7, 17, 19, 61] (.B 153976831 (.W 307953661 d .L) (.W 307953661 [3, 7, 13, 41, 137] .L))))) (.W 77585077 z1 (.B 77585077 (.W 97649791 f (.B 97649791 (.W 195299581 [5, 7, 19, 61] .L) (.W 195299581 [3, 5, 7, 19, 61,
  12437] .L))) (.W 97649791 [61] (.B 97649791 (.W 195299581 q .L) (.W 153976831 [3, 5, 7, 17, 19,
  41] (.B 153976831 .L (.W 307953661 [3, 5, 7, 13, 41, 137, 1759, 12437] .L)))))))))))) (.W 24412447 w2 (.B 24412447 (.W 48824893 [3, 29, 31, 73, 139] (.W 77585077 [3, 5, 13, 317] (.B 77585077 (.W 155170153 b .L) (.W 155170153 [3, 5, 7, 61] .L)))) (.W 48824893 [3, 29, 31, 59, 73, 139, 211] (.W 49209343 d (.B 49209343 (.W 77585077 z1 (.B 77585077 (.W 155170153 [3, 5, 7, 109] .L) (.W 153976831 [3, 5, 7, 17, 61, 109] k4))) (.W 77585077 z1 (.B 77585077 (.W 97649791 f (.B 97649791 .L .L)) (.W 97649791 [3, 61] (.B 97649791 .L (.W 153976831 [3, 5, 7, 17, 41, 109] k4))))))))))))))))))))))) (.W 1048573 f (.B 1048573 (.W 1778071 i (.B 1778071 .U (.W 1994623 f (.B 1994623 .U (.W 3989245 u1 (.W 7978489 t1 (.W 15956977 h (.W 24412447 [3, 5, 7, 113, 1531] (.B 24412447 (.W 48824893 [3, 5, 31, 139] (.W 97649785 [3,
  11, 13, 29, 61, 317] (.W 155170303 x (.B 155170303 .L .L)))) (.W 48824893 [3, 5, 31, 59, 139,
  211, 887] (.W 49209343 d (.B 49209343 (.W 98418685 r2 (.W 153976831 [3, 5,
  7, 13, 17] k4)) (.W 97649791 r2 (.B 97649791 .L (.W 153976831 [3, 5, 7, 13, 17, 23, 41] k4))))))))))))))) (.W 1778071 i (.B 1778071 (.W 1994623 f (.B 1994623 (.W 3989245 [3, 7, 53, 71] (.W 7978489 b (.W 15956977 h (.W 16777183 q2 (.B 16777183 .U (.W 33554365 [3, 887] (.W 56898271 j1 (.B 56898271 (.W 113796541 i (.W 227593081 [3, 5, 7, 47, 109] (.W 255311743 d (.B 255311743 (.W 510623485 [3, 7,
  457] .L) (.W 510623485 [3, 7, 83, 457] .L))))) (.W 113796541 i (.W 227593081 [3, 5, 7, 109] (.W 227593087 f (.B 227593087 (.W 255311743 f (.B 255311743 (.W 510623485 y .L) (.W 510623485 [3, 7,
  13, 83] .L))) (.W 255311743 f (.B 255311743 (.W 510623485 [3, 7, 997] .L) (.W 510623485 [3, 7, 83, 997] .L))))))))))))))) (.W 3989245 p3 (.W 7978489 b (.W 15956977 h (.W 16777183 [3, 113, 1531] (.B 16777183 (.W 33554365 [3, 139, 887] .L) (.W 33554365 [3, 139, 887] .L)))))))) (.W 1994623 f (.B 1994623 (.W 3989245 [3, 5, 7, 11, 71] (.W 7978489 b (.W 15956977 h (.W 16777183 q2 (.B 16777183 (.W 24412447 c (.B 24412447 (.W 48824893 r .L) (.W 48824893 [3, 5, 31, 59, 211, 887] .L))) (.W 24412447 c (.B 24412447 (.W 48824893 [3, 5, 31, 73] .L) (.W 48824893 [3, 5, 31, 59, 73, 211, 887] .L)))))))) (.W 3989245 u1 (.W 7978489 t1 (.W 15956977 h .L))))))))))) (.W 1048447 [3, 5, 11, 13, 17] (.B 1048447 (.W 1778071 i (.B 1778071 (.W 1994623 f (.B 1994623 (.W 2096893 d (.B 2096893 (.W 4193785 [5, 7,
  53] (.W 8387569 c (.W 16775137 [3, 7, 47, 113] (.W 33550273 a .L)))) (.W 4193785 [5, 7, 53] (.W 8387569 d (.W 16775137 [5, 7, 47, 113] .L))))) (.W 2096893 d (.B 2096893 (.W 4193785 [3, 5, 7, 53,
  1249] (.W 8387569 c (.W 16775137 [3, 7, 47, 113] .L))) (.W 4193785 [3, 5, 7, 53, 1249] (.W 8387569 c2 .L)))))) (.W 1994623 f (.B 1994623 (.W 2096893 d (.B 2096893 (.W 4193785 c1 (.W 8387569 b (.W 16775137 n1 .L))) (.W 4193785 c1 (.W 8387569 a (.W 16775137 n1 .L))))) (.W 2096893 d (.B 2096893 (.W 4193785 h2 (.W 8387569 [3, 5,
  7, 43] (.W 16775137 n1 .L))) (.W 4193785 h2 (.W 8387569 t1 .L)))))))) (.W 1778071 i (.B 1778071 (.W 1994623 f (.B 1994623 (.W 3989245 [3, 7, 53, 71] (.W 7978489 b .L)) (.W 3989245 p3 (.W 7978489 b .L)))) (.W 1994623 f (.B 1994623 (.W 3989245 [3, 5, 7, 11, 71] (.W 7978489 b .L)) (.W 3989245 u1 (.W 7978489 t1 .L)))))))))))))))))))))) (.W 16381 r1 (.B 16381 (.W 32761 b1 (.W 36037 o2 (.B 36037 .U (.W 37591 f (.B 37591 .U (.W 75181 b (.W 131071 b (.B 131071 .U (.W 262141 [3, 5, 7, 19, 23] (.W 444517 i1 (.B 444517 (.W 524287 n3 (.B 524287 (.W 1048573 [3, 5, 17,
  673] (.W 1048573 f (.B 1048573 (.W 2097145 l3 (.W 4194289 m1 (.W 8388577 a (.W 16777153 [3, 5, 7, 47, 113, 241] .L)))) (.W 2097145 l3 (.W 4194289 m1 (.W 8388577 [3,
  5, 7] .L)))))) (.W 1048573 [3, 5, 17, 673] (.W 2097145 l3 (.W 4194289 m1 .L))))) (.W 524287 n3 (.B 524287 (.W 1048573 l1 (.W 1048573 f (.B 1048573 (.W 1778071 [3, 5,
  11, 31] (.B 1778071 (.W 3556141 [3, 5, 7, 37, 233] (.W 7112281 [3, 5, 7, 53, 113] .L)) (.W 3556141 [3, 5,
  7, 11, 31, 37, 233] (.W 7112281 m1 .L)))) (.W 1778071 z2 (.B 1778071 (.W 3556141 [3, 7, 37, 233] (.W 7112281 [3, 5, 7, 53, 113] .L)) (.W 3556141 h3 (.W 7112281 [3, 5,
  7, 113] .L))))))) (.W 1048573 l1 (.W 1778071 z2 (.B 1778071 (.W 3556141 [3, 7,
  37, 233] .L) (.W 3556141 h3 .L))))))))))))))))) (.W 32761 b1 (.W 36037 a (.B 36037 (.W 72073 b (.W 72073 f (.B 72073 (.W 131071 d (.B 131071 (.W 262111 [5, 19] (.B 262111 (.W 524221 e (.W 524221 f (.B 524221 (.W 524287 d (.B 524287 (.W 1048573 g2 (.W 1048573 f (.B 1048573 (.W 2097145 e .L) (.W 2097145 e .L)))) (.W 1048573 g2 (.W 2097145 e .L)))) (.W 524287 d (.B 524287 (.W 1048573 q1 (.W 1048573 f (.B 1048573 (.W 2097145 s .L) (.W 2097145 s .L)))) (.W 1048573 q1 .L)))))) (.W 524221 e (.W 524287 d (.B 524287 (.W 1048447 [5, 7, 17] (.B 1048447 (.W 1048573 [13] (.B 1048573 (.W 2096893 e (.B 2096893 .L .L)) (.W 2096893 e (.B 2096893 .L .L)))) .L)) (.W 1048447 [5, 7,
  17] (.B 1048447 .L .L))))))) (.W 262111 [5, 19] (.B 262111 (.W 524221 d (.W 524221 f (.B 524221 (.W 524287 f (.B 524287 (.W 1048573 [5, 7, 17] .L) (.W 1048573 [5, 7, 17] .L))) (.W 524287 f (.B 524287 (.W 1048573 g1 .L) (.W 1048573 g1 .L)))))) (.W 524221 d .L))))) (.W 131071 d (.B 131071 (.W 262111 o (.B 262111 (.W 524221 i .L) (.W 524221 i .L))) (.W 262111 o (.B 262111 (.W 524221 c .L) (.W 524221 c .L)))))))) (.W 37591 f (.B 37591 (.W 75181 b (.W 75181 f (.B 75181 (.W 131071 d (.B 131071 (.W 262111 [19, 23, 53] (.B 262111 (.W 524221 e (.W 524221 f (.B 524221 (.W 524287 d (.B 524287 (.W 1048573 g2 (.W 1048573 f (.B 1048573 (.W 2097145 d .L) (.W 2097145 d .L)))) (.W 1048573 g2 .L))) (.W 524287 d (.B 524287 (.W 1048573 x (.W 1048573 f (.B 1048573 (.W 2097145 d1 .L) (.W 2097145 d1 .L)))) (.W 1048573 x .L)))))) (.W 524221 e (.W 524287 d (.B 524287 (.W 1048447 t2 (.B 1048447 .L .L)) (.W 1048447 t2 (.B 1048447 .L .L))))))) (.W 262111 [19, 23, 53] (.B 262111 (.W 524221 d .L) (.W 524221 d .L))))) (.W 131071 d (.B 131071 (.W 262111 h1 (.B 262111 (.W 524221 l .L) (.W 524221 l .L))) (.W 262111 h1 (.B 262111 (.W 524221 a .L) (.W 524221 a .L)))))))) (.W 75181 b (.W 131071 b (.B 131071 (.W 262111 [3, 5, 7, 19,
  23] (.B 262111 w4 w4)) (.W 262111 [3, 5, 7, 19, 23] s3))))))))))))))) (.W 9397 f (.B 9397 (.W 15583 [41] (.B 15583 (.W 18793 d (.B 18793 .U (.W 37585 b (.W 75169 c (.W 131071 b (.B 131071 (.W 262141 [3,
  19] (.W 524281 d2 (.W 524287 d (.B 524287 (.W 1048573 z (.W 1048573 f (.B 1048573 (.W 1994623 c b4) (.W 1994623 c b4)))) (.W 1048573 z (.W 1994623 c b4)))))) (.W 262141 b1 (.W 524281 z (.W 524287 f (.B 524287 (.W 1048573 c .L) (.W 1048573 c .L))))))))))) (.W 18793 d (.B 18793 (.W 37585 a (.W 75169 c (.W 131071 d (.B 131071 (.W 150343 f (.B 150343 (.W 300685 [3, 11, 19, 23] (.W 524287 c (.B 524287 (.W 1048573 z .L) (.W 1048573 z .L)))) (.W 300685 [3, 11, 19, 23] (.W 524287 d (.B 524287 (.W 1048573 [5, 13] .L) (.W 1048573 [5, 13] .L)))))) (.W 150343 f (.B 150343 (.W 300685 [3, 19,
  23] (.W 524287 c (.B 524287 (.W 1048573 c .L) .L))) (.W 300685 h1 (.W 524287 d x3)))))))) (.W 37585 a (.W 75169 c (.W 131071 c (.B 131071 (.W 262141 h1 .L) .L)))))))) (.W 15583 l2 (.B 15583 (.W 31165 o (.W 37591 b (.B 37591 (.W 75181 c2 (.W 75181 f (.B 75181 (.W 131071 a (.B 131071 (.W 262141 [3, 19, 53] .L) .L)) (.W 131071 a (.B 131071 (.W 262141 b1 .L) .L))))) (.W 75181 b (.W 131071 b q3))))) (.W 31165 o (.W 36037 a (.B 36037 (.W 72073 b .L) (.W 37591 f (.B 37591 (.W 75181 c .L) (.W 75181 b .L)))))))))))) (.W 8191 d (.B 8191 (.W 9397 f (.B 9397 (.W 15583 d (.B 15583 (.W 16381 f (.B 16381 (.W 18793 d (.B 18793 .U (.W 37585 [5, 7, 181] (.W 75169 d (.W 131071 [5,
  7, 97] (.B 131071 .U (.W 262141 d (.W 524281 [3, 5, 13, 19, 29] (.W 524287 f (.B 524287 (.W 1048573 d (.W 1048573 f (.B 1048573 .U (.W 1994623 b (.B 1994623 .U (.W 3989245 w (.W 4811263 c2 (.B 4811263 .U (.W 6152191 f (.B 6152191 .U (.W 12304381 h (.W 16777183 [3, 1307] (.B 16777183 (.W 33548287 [3, 5, 11, 89, 139] (.B 33548287 (.W 67096573 r (.W 134193145 [3, 5, 7, 31,
  79, 397] (.W 268386289 [3, 7, 19, 569] (.W 536772577 [3, 5, 7, 19, 313] .L)))) (.W 67096573 r (.W 134193145 i3 (.W 268386289 [3, 7, 19, 569, 1381] .L))))) (.W 33548287 [3, 5, 11, 89,
  139] (.B 33548287 (.W 67096573 r (.W 134193145 [3, 5, 7, 31, 79, 397] (.W 268386289 [3, 7, 569] .L))) (.W 67096573 r (.W 134193145 i3 .L))))))))))))))))) (.W 1048573 d (.W 1994623 b (.B 1994623 (.W 3989245 w (.W 4811263 c (.B 4811263 (.W 6152191 f (.B 6152191 t4 t4)) (.W 6152191 f (.B 6152191 (.W 12304381 y2 .L) (.W 12304381 y2 .L)))))) (.W 3989245 w (.W 4811263 d (.B 4811263 (.W 6152191 f (.B 6152191 (.W 12304381 x1 .L) (.W 12304381 x1 .L))) (.W 6152191 f (.B 6152191 t4 .L)))))))))))))))))) (.W 18793 d (.B 18793 (.W 37585 b (.W 75169 b (.W 131071 n (.B 131071 (.W 150343 f (.B 150343 .U (.W 262111 d (.B 262111 .U (.W 524221 [3, 5, 11, 29] (.W 524287 d (.B 524287 (.W 1048447 c (.B 1048447 .U (.W 1048573 [13] (.B 1048573 .U (.W 1994623 a (.B 1994623 .U (.W 3989245 n (.W 4194271 a (.B 4194271 (.W 6152191 c (.B 6152191 .U (.W 12304381 o1 (.W 16777183 [3, 1531] (.B 16777183 (.W 33554167 u (.B 33554167 .U (.W 49211527 a2 (.B 49211527 (.W 98423053 d (.W 196846105 [5, 7, 19, 73, 229] (.W 393692209 d (.W 787384417 [5, 7, 13, 233, 16699] (.W 1574768833 d (.W 2147483647 [5, 17, 31, 61] (.B 2147483647 (.W 4294967293 g (.W 8589934585 [3, 5, 43, 89, 9241] .L)) (.W 4294967293 g .L)))))))) (.W 98423053 [3, 11, 79] (.W 196846105 [3, 5, 7, 19, 181, 229] (.W 393692209 b (.W 787384417 [3, 5, 7, 13, 19, 233, 16699] .L)))))))) (.W 33554167 u (.B 33554167 (.W 49211527 y1 (.B 49211527 (.W 98423053 p (.W 196846105 e3 (.W 393692209 b (.W 787384417 [3, 5, 7, 13, 233, 16699] .L)))) (.W 98423053 [3, 5, 11, 17, 79] (.W 196846105 a3 (.W 393692209 b .L))))) (.W 49211527 y1 (.B 49211527 (.W 98423053 c (.W 196846105 [3, 5, 7, 73, 229] (.W 393692209 a .L))) (.W 98423053 [3, 5, 11, 79] (.W 196846105 [3, 5, 7, 181, 229] .L))))))))))) (.W 6152191 c (.B 6152191 (.W 12304381 g (.W 16777183 [3, 19, 71, 1531] (.B 16777183 (.W 33554365 f2 (.W 49217527 [5, 31, 257] (.B 49217527 (.W 67108351 e (.B 67108351 (.W 98435053 d (.B 98435053 l4 l4)) (.W 98435053 d (.B 98435053 (.W 196870105 q (.W 393740209 c1 .L)) (.W 196870105 q (.W 393740209 [3,
  5, 7, 11] .L)))))) (.W 67108351 e (.B 67108351 (.W 134216701 c (.W 196870111 [5, 7, 19, 31] (.B 196870111 (.W 393740221 b .L) .L))) (.W 134216701 c (.W 196870111 q (.B 196870111 .L .L)))))))) (.W 33554365 f2 (.W 49217527 y1 (.B 49217527 (.W 67108351 e (.B 67108351 (.W 98435053 c (.B 98435053 (.W 196870105 f3 .L) (.W 196870105 f3 .L))) (.W 98435053 c n4))) (.W 67108351 e (.B 67108351 (.W 134216701 c .L) (.W 134216701 c .L))))))))) (.W 12304381 b2 (.W 16777183 [3, 71, 1531] (.B 16777183 (.W 33554365 u (.W 49211527 a2 (.B 49211527 (.W 67108351 d e4) (.W 67108351 e e4)))) (.W 33554365 u (.W 49211527 y1 (.B 49211527 .L (.W 67108351 e e4)))))))))))))))))) (.W 1048447 c (.B 1048447 (.W 1994623 y (.B 1994623 (.W 2096893 f (.B 2096893 (.W 4193785 j (.W 4194271 r1 (.B 4194271 (.W 6152191 d (.B 6152191 .U (.W 12304381 h (.W 24608761 a (.W 33554167 [3, 5, 89] (.B 33554167 (.W 67108333 a2 (.W 134216665 [3, 7, 17, 181] (.W 255311743 b (.B 255311743 (.W 510623485 c3 (.W 1021246969 [3, 5, 233, 16699] .L)) (.W 510623485 c3 .L))))) (.W 67108333 a2 (.W 134216665 [3,
  7, 181] (.W 255311743 [3, 5, 7, 229] (.B 255311743 (.W 510623485 c3 .L) .L)))))))))) (.W 6152191 d (.B 6152191 (.W 12304381 g (.W 24608761 [3, 7, 19, 71] (.W 49217521 y1 (.W 49217527 f (.B 49217527 (.W 67108351 r1 (.B 67108351 (.W 98435053 d (.B 98435053 (.W 196870105 [3, 5,
  7, 31] .L) (.W 196870105 f3 .L))) (.W 98435053 d n4))) (.W 67108351 r1 (.B 67108351 (.W 134216701 d .L) (.W 134216701 d .L)))))))) (.W 12304381 g (.W 24608761 [3, 7, 71] (.W 49217521 [3, 5, 31, 89, 257] .L)))))))) (.W 4193785 j (.W 4194271 d (.B 4194271 (.W 6152191 d (.B 6152191 (.W 12304381 h (.W 24608761 t (.W 33554167 [3, 29] (.B 33554167 w3 w3)))) (.W 12304381 h (.W 24608761 a (.W 33554167 [3,
  5, 29, 89] (.B 33554167 .L .L)))))) (.W 6152191 d (.B 6152191 (.W 12304381 g (.W 24608761 [3, 7,
  19, 71] .L)) (.W 12304381 g (.W 24608761 [3, 7, 71] .L))))))))) (.W 2096893 f (.B 2096893 (.W 4193785 n (.W 4194271 r1 (.B 4194271 (.W 6152191 d (.B 6152191 (.W 12304381 h (.W 24608761 t (.W 33554167 f2 (.B 33554167 w3 w3)))) (.W 12304381 h (.W 24608761 b (.W 33554167 u (.B 33554167 .L .L)))))) (.W 6152191 d (.B 6152191 (.W 12304381 g (.W 24608761 [3, 7, 19, 71] .L)) (.W 12304381 g (.W 24608761 s1 .L))))))) (.W 4193785 n (.W 4194271 d (.B 4194271 (.W 6152191 d (.B 6152191 (.W 12304381 x1 (.W 24608761 b1 .L)) (.W 12304381 x1 (.W 24608761 c .L)))) (.W 6152191 d (.B 6152191 (.W 12304381 g (.W 24608761 [3, 19, 71] .L)) r3))))))))) (.W 1994623 y (.B 1994623 (.W 3989245 n (.W 4194271 t2 t3)) (.W 3989245 n (.W 4194271 a t3))))))))))))) (.W 150343 f (.B 150343 (.W 262111 d (.B 262111 .U (.W 524221 f1 (.W 524287 d (.B 524287 (.W 1048447 d (.B 1048447 (.W 1048573 f (.B 1048573 .U (.W 1202743 d (.B 1202743 .U (.W 1994623 u2 (.B 1994623 .U (.W 2096893 f (.B 2096893 .U (.W 4193785 a (.W 6152191 c (.B 6152191 (.W 12304381 g (.W 16777183 b1 (.B 16777183 (.W 33554365 [3, 7, 29, 139] (.W 49217527 r (.B 49217527 (.W 98435053 c (.W 98435053 f (.B 98435053 o4 o4))) (.W 98435053 c o4)))) (.W 33554365 [3, 7, 29, 139] (.W 49217527 j1 (.B 49217527 (.W 98435053 c .L) (.W 98435053 c .L))))))) (.W 12304381 g (.W 16777183 d (.B 16777183 (.W 33554365 m3 (.W 67108729 r .L)) (.W 33554365 m3 (.W 67108729 j1 .L)))))))))))))))) (.W 1048573 f (.B 1048573 (.W 1202743 d (.B 1202743 .U (.W 1994623 u2 (.B 1994623 .U (.W 3989245 b (.W 6152191 b (.B 6152191 (.W 12304381 h (.W 24608761 [3, 7, 19, 1531] (.W 49217521 [3, 5, 31, 139] (.W 49217527 f (.B 49217527 (.W 98435053 i .L) (.W 98435053 i .L)))))) (.W 12304381 o1 (.W 24608761 [3, 5, 7, 1531] (.W 49211527 [3, 5, 31, 89, 139] p4)))))))))) (.W 1202743 d (.B 1202743 (.W 1994623 u2 (.B 1994623 .U (.W 3989245 b (.W 6152191 b (.B 6152191 (.W 9621943 g (.B 9621943 (.W 16777183 g3 (.B 16777183 (.W 33554365 o3 (.W 49217527 r (.B 49217527 (.W 98435053 [3, 11, 211] (.W 98435053 f (.B 98435053 o4 (.W 196870105 [3, 5, 7,
  19] .L)))) (.W 98435053 [3, 11, 211] .L)))) (.W 33554365 o3 (.W 49217527 j1 (.B 49217527 (.W 98435053 [3, 5, 11, 211] .L) (.W 98435053 [3, 5, 11, 211] .L)))))) (.W 16777183 g3 (.B 16777183 (.W 33554365 f2 (.W 49217527 [5, 31] (.B 49217527 (.W 98435053 e .L) (.W 98435053 e .L)))) (.W 33554365 f2 (.W 49217527 r (.B 49217527 .L .L))))))) (.W 9621943 g (.B 9621943 (.W 16777183 [3, 541, 1531] (.B 16777183 (.W 33554365 u (.W 49211527 r p4)) (.W 33554365 u (.W 49211527 j1 p4)))) (.W 16777183 [3, 541, 1531] (.B 16777183 (.W 33554365 u (.W 49211527 r p4)) (.W 33554365 u .L)))))))))) (.W 1994623 u2 (.B 1994623 (.W 3989245 a (.W 6152191 b (.B 6152191 (.W 12304381 i1 (.W 16777183 [7, 19, 1531] (.B 16777183 (.W 33554365 a .L) (.W 33554365 a .L)))) (.W 12304381 [3, 47, 541] (.W 16777183 [3, 7, 1531] (.B 16777183 (.W 33554365 [3, 7,
  89] .L) (.W 33554365 [3, 7, 89] .L))))))) (.W 3989245 a (.W 6152191 b (.B 6152191 (.W 12304381 g (.W 16777183 g3 (.B 16777183 .L .L))) (.W 12304381 b2 .L)))))))))))) (.W 1048447 d (.B 1048447 (.W 1202743 d (.B 1202743 (.W 1994623 u2 (.B 1994623 (.W 2096893 f (.B 2096893 (.W 4193785 b (.W 6152191 c (.B 6152191 (.W 9621943 i1 (.B 9621943 (.W 19243885 [3, 7,
  19] (.W 38487769 r (.W 49217527 d (.B 49217527 (.W 98435053 [3, 5, 211] .L) (.W 98435053 [3, 5,
  211] .L))))) (.W 19243885 t (.W 38487769 j1 (.W 49217527 r1 (.B 49217527 .L .L)))))) (.W 9621943 i1 (.B 9621943 (.W 19243885 a (.W 38487769 [3, 5, 31, 89] .L)) (.W 19243885 a (.W 38487769 [3, 31, 89] .L))))))) (.W 4193785 b (.W 6152191 d (.B 6152191 (.W 9621943 g (.B 9621943 (.W 19243885 t .L) (.W 19243885 t .L))) i4))))) (.W 2096893 f (.B 2096893 (.W 4193785 b (.W 6152191 c (.B 6152191 (.W 9621943 g (.B 9621943 (.W 19243885 t .L) (.W 19243885 [3,
  7, 19] .L))) i4))) (.W 4193785 b (.W 6152191 d (.B 6152191 (.W 9621943 [5, 47] (.B 9621943 (.W 19243885 b1 .L) .L)) (.W 9621943 [5, 47] (.B 9621943 .L .L))))))))) (.W 1994623 u2 (.B 1994623 (.W 2096893 f (.B 2096893 (.W 4193785 b (.W 6152191 c (.B 6152191 (.W 12304381 i1 .L) (.W 12304381 i1 .L)))) (.W 4193785 b (.W 6152191 c (.B 6152191 r3 r3))))) (.W 2096893 f (.B 2096893 (.W 4193785 a (.W 6152191 c (.B 6152191 (.W 12304381 [3, 5,
  47] .L) r3))) (.W 4193785 a (.W 6152191 c v3)))))))) (.W 1202743 d (.B 1202743 (.W 1994623 u2 (.B 1994623 (.W 3989245 b (.W 6152191 b (.B 6152191 (.W 9621943 i1 (.B 9621943 .L .L)) (.W 9621943 i1 (.B 9621943 .L .L))))) (.W 3989245 b (.W 6152191 a v3)))) (.W 1994623 u2 (.B 1994623 (.W 3989245 a (.W 6152191 w2 v3)) (.W 3989245 a .L)))))))))))) (.W 262111 d (.B 262111 (.W 524221 f1 (.W 524221 f (.B 524221 (.W 524287 f (.B 524287 (.W 1048573 p (.W 1048573 f (.B 1048573 (.W 1994623 a (.B 1994623 (.W 3989245 j (.W 6152191 k1 (.B 6152191 (.W 12304381 [3, 5,
  7, 47] (.W 24608761 [3, 7, 19, 1447] .L)) (.W 12304381 h (.W 24608761 [3, 7, 1447] .L))))) (.W 3989245 j (.W 6152191 l2 (.B 6152191 (.W 12304381 h (.W 24608761 [3, 19, 1447] .L)) t4))))) (.W 1994623 a (.B 1994623 u4 u4))))) (.W 1048573 p (.W 1994623 a (.B 1994623 (.W 3989245 n .L) (.W 3989245 n .L)))))) (.W 524287 f (.B 524287 (.W 1048573 c (.W 1048573 f (.B 1048573 (.W 1994623 a (.B 1994623 (.W 3989245 [3, 5, 7, 13, 97] (.W 6152191 c v3)) (.W 3989245 [3, 5, 7, 13, 97] (.W 6152191 d v3)))) (.W 1994623 a (.B 1994623 (.W 3989245 [3, 7, 13, 97] .L) (.W 3989245 [3, 7, 13, 97] .L)))))) (.W 1048573 c (.W 1994623 a (.B 1994623 (.W 3989245 [3, 7, 13,
  97] .L) .L)))))))) (.W 524221 f1 (.W 524287 d (.B 524287 (.W 1048447 c (.B 1048447 (.W 1048573 f (.B 1048573 (.W 1994623 a (.B 1994623 u3 u3)) (.W 1994623 a (.B 1994623 u3 (.W 2096893 f (.B 2096893 (.W 4193785 n .L) .L)))))) (.W 1048573 f (.B 1048573 (.W 1994623 a (.B 1994623 (.W 3989245 j .L) (.W 3989245 [3, 5, 7,
  97] .L))) (.W 1994623 a b4))))) (.W 1048447 c (.B 1048447 (.W 1994623 a b4) (.W 1994623 a b4)))))))))))))) (.W 37585 b (.W 75169 a (.W 131071 j (.B 131071 (.W 262111 d (.B 262111 (.W 524221 [3, 5, 11, 13, 29] .L) .L)) (.W 262111 d s3))))))))) (.W 16381 f (.B 16381 (.W 18793 d (.B 18793 (.W 37585 v (.W 75169 c (.W 131071 n (.B 131071 (.W 150343 f (.B 150343 .U (.W 300685 p1 (.W 524287 [3, 19, 29] (.B 524287 (.W 1048573 [3, 5, 13, 43] (.W 1048573 f (.B 1048573 (.W 2097145 w (.W 4194271 j (.B 4194271 y3 y3))) (.W 2097145 w (.W 4194271 j (.B 4194271 (.W 6152191 c2 v3) (.W 6152191 c v3))))))) (.W 1048573 [3, 5, 13, 43] (.W 2097145 w (.W 4194271 j (.B 4194271 .L .L))))))))) (.W 150343 f (.B 150343 (.W 300685 [3,
  23] (.W 524287 [3, 5, 19, 29] (.B 524287 (.W 1048573 w1 (.W 1048573 f (.B 1048573 (.W 1202743 d (.B 1202743 (.W 2405485 b3 (.W 4810969 b (.W 6152191 d v3))) (.W 2405485 b3 (.W 4810969 b .L)))) (.W 1202743 d (.B 1202743 (.W 2405485 w (.W 4810969 b .L)) (.W 2405485 w (.W 4810969 b .L))))))) (.W 1048573 w1 (.W 1202743 d (.B 1202743 (.W 2405485 w .L) (.W 2405485 w .L))))))) (.W 300685 m (.W 524287 [3, 19, 29] (.B 524287 (.W 1048573 w1 (.W 1048573 f (.B 1048573 (.W 2097145 w .L) (.W 2097145 w .L)))) (.W 1048573 w1 .L)))))))))) (.W 37585 v (.W 75169 c2 (.W 131071 j (.B 131071 (.W 262141 m .L) (.W 262141 m .L))))))) (.W 18793 d (.B 18793 (.W 37585 a (.W 75169 b (.W 131071 [3, 97] (.B 131071 m4 m4)))) (.W 37585 a (.W 75169 b (.W 131071 [3, 5, 97] q3))))))))) (.W 15583 d (.B 15583 (.W 16381 r1 (.B 16381 (.W 32761 q (.W 37591 o2 (.B 37591 (.W 75181 d (.W 75181 f (.B 75181 (.W 131071 [7,
  97] (.B 131071 (.W 262141 [3, 53] .L) (.W 262141 [3, 53] .L))) (.W 131071 [7, 97] v4)))) (.W 75181 a (.W 131071 j (.B 131071 (.W 190753 a (.B 190753 .L .L)) .L)))))) (.W 32761 q (.W 37591 a (.B 37591 (.W 75181 a (.W 75181 f (.B 75181 h4 h4))) (.W 75181 a (.W 131071 j q3))))))) (.W 16381 r1 (.B 16381 (.W 32761 t (.W 36037 o2 (.B 36037 (.W 72073 a (.W 72073 f (.B 72073 h4 h4))) (.W 37591 f (.B 37591 (.W 75181 c (.W 75181 f (.B 75181 h4 h4))) (.W 75181 b (.W 131071 j q3))))))) (.W 32761 t (.W 36037 a (.B 36037 (.W 72073 a .L) (.W 37591 f (.B 37591 (.W 75181 b .L) (.W 75181 b .L)))))))))))) (.W 9397 f (.B 9397 (.W 15583 d (.B 15583 (.W 18793 d (.B 18793 (.W 37585 t2 (.W 75169 c (.W 131071 [3,
  7, 97] q3))) (.W 37585 t2 (.W 75169 d .L)))) (.W 18793 d (.B 18793 (.W 37585 a (.W 75169 c .L)) (.W 37585 a (.W 75169 c .L)))))) (.W 15583 d (.B 15583 (.W 31165 [3, 5,
  7, 19] (.W 37591 b (.B 37591 (.W 75181 d .L) (.W 75181 a .L)))) (.W 31165 q (.W 36037 a (.B 36037 .L .L)))))))))))))) (.W 1501 b (.W 3001 m (.W 6001 [3, 5, 17, 31] (.W 8191 c (.B 8191 (.W 9397 f (.B 9397 .L .L)) .L))))))) (.W 751 a (.B 751 (.W 1501 b (.W 1951 [19] (.B 1951 (.W 3901 m (.W 6007 [3, 5, 17, 47] (.B 6007 (.W 8191 d (.B 8191 (.W 9397 f (.B 9397 .L .L)) .L)) (.W 8191 d (.B 8191 .L .L))))) (.W 3901 m (.W 4513 x2 (.B 4513 (.W 6007 f (.B 6007 .L .L)) (.W 6007 r1 (.B 6007 .L .L)))))))) (.W 1501 b (.W 1951 d (.B 1951 (.W 3901 [3,
  23, 31] .L) (.W 3901 [3, 23, 31] .L))))))))) (.W 253 e (.W 487 c (.B 487 x4 x4))))))) (.W 73 d (.B 73 (.W 127 d (.B 127 (.W 253 [5, 11, 13] (.W 505 e (.W 751 l (.B 751 (.W 991 f (.B 991 (.W 1981 o (.W 3961 a1 .L)) (.W 1981 o (.W 3961 [3,
  5, 23] .L)))) (.W 991 f (.B 991 (.W 1981 c (.W 3961 [3, 5, 7, 23, 31] .L)) (.W 1981 c .L))))))) (.W 253 [5, 11, 13] (.W 505 d (.W 751 m2 (.B 751 (.W 991 f (.B 991 .L .L)) .L)))))) (.W 127 d (.B 127 (.W 253 s (.W 505 i (.W 751 a (.B 751 .L .L)))) (.W 253 s (.W 505 c2 .L)))))))) (.W 61 f (.B 61 (.W 73 d (.B 73 (.W 127 k3 (.B 127 (.W 191 r1 (.B 191 (.W 381 [3,
  11] (.W 487 d (.B 487 (.W 973 l (.W 1945 b (.W 3889 k .L))) (.W 973 l (.W 1945 c (.W 1951 f (.B 1951 c4 c4))))))) (.W 381 [3, 5,
  11] (.W 383 f (.B 383 (.W 487 f (.B 487 (.W 973 l (.W 1531 b (.B 1531 (.W 3061 [3, 5,
  23] .L) (.W 3061 k .L)))) (.W 973 l (.W 1531 c (.B 1531 .L .L))))) (.W 487 [19] (.B 487 (.W 761 l (.B 761 (.W 1521 a .L) (.W 1521 x .L))) (.W 761 [3, 7, 11, 17] (.B 761 (.W 1521 d .L) (.W 1521 x .L)))))))))) (.W 191 r1 (.B 191 (.W 381 d (.W 487 d (.B 487 (.W 973 m2 .L) (.W 973 m2 .L)))) (.W 381 c (.W 383 f (.B 383 (.W 487 f (.B 487 (.W 973 l .L) (.W 973 l .L))) (.W 487 [19] (.B 487 (.W 973 [5, 7, 11, 13] .L) (.W 973 [5, 7, 11,
  13, 17] .L)))))))))) (.W 127 k3 (.B 127 (.W 191 d (.B 191 (.W 381 i (.W 487 d (.B 487 (.W 973 a .L) (.W 973 a .L)))) (.W 381 d2 (.W 383 f (.B 383 (.W 487 f (.B 487 (.W 973 a .L) (.W 973 a .L))) (.W 443 f (.B 443 (.W 487 f (.B 487 (.W 973 a .L) .L)) (.W 487 f (.B 487 (.W 761 a (.B 761 .L .L)) .L))))))))) (.W 191 d (.B 191 (.W 381 c .L) (.W 381 [3, 5,
  13] .L))))))) (.W 73 d (.B 73 (.W 127 c (.B 127 (.W 191 r1 (.B 191 (.W 381 s (.W 761 [3,
  7, 11] .L)) (.W 381 d3 (.W 383 f (.B 383 (.W 765 l .L) (.W 743 [3, 7, 11, 19] (.B 743 .L .L))))))) (.W 191 r1 (.B 191 (.W 381 d1 .L) (.W 381 y .L))))) (.W 127 c (.B 127 (.W 191 c (.B 191 (.W 381 d2 .L) (.W 381 [3, 5, 7, 11, 13] .L))) (.W 191 c (.B 191 (.W 381 z .L) (.W 381 x .L))))))))))) (.W 47 f (.B 47 (.W 61 f (.B 61 (.W 121 d (.W 127 [11] (.B 127 (.W 151 f (.B 151 (.W 301 e (.W 487 a (.B 487 (.W 751 a (.B 751 .L .L)) (.W 751 a (.B 751 .L .L))))) (.W 301 e (.W 487 d (.B 487 .L .L))))) (.W 151 f (.B 151 (.W 301 e (.W 487 a (.B 487 .L .L))) (.W 301 e .L)))))) (.W 121 d (.W 127 d (.B 127 (.W 151 f (.B 151 (.W 301 s .L) (.W 301 s .L))) (.W 151 f (.B 151 (.W 301 s .L) (.W 301 s .L)))))))) (.W 61 f (.B 61 (.W 113 c (.B 113 (.W 127 [11] (.B 127 (.W 253 d .L) (.W 253 d .L))) (.W 127 [11] (.B 127 (.W 151 f (.B 151 (.W 191 f (.B 191 (.W 381 l .L) (.W 381 [3,
  5, 7, 11] .L))) (.W 191 f (.B 191 (.W 381 e .L) (.W 227 f (.B 227 .L (.W 383 i (.B 383 .L .L)))))))) (.W 151 f (.B 151 (.W 191 f (.B 191 (.W 381 a .L) .L)) (.W 191 f (.B 191 .L .L)))))))) (.W 113 c (.B 113 (.W 127 d (.B 127 (.W 253 d1 .L) .L)) (.W 127 d (.B 127 (.W 151 f (.B 151 (.W 191 r1 (.B 191 (.W 381 d3 .L) (.W 381 d3 .L))) (.W 191 r1 (.B 191 (.W 381 [3,
  11, 13] .L) .L)))) (.W 151 f (.B 151 .L .L)))))))))))) (.W 37 f (.B 37 (.W 47 f (.B 47 (.W 73 d (.B 73 (.W 127 d (.B 127 (.W 253 k3 (.W 505 e .L)) (.W 253 k3 .L))) (.W 127 d (.B 127 (.W 253 e .L) (.W 253 e .L))))) (.W 73 d (.B 73 (.W 127 r1 (.B 127 (.W 191 r1 (.B 191 .L .L)) .L)) (.W 127 r1 (.B 127 (.W 191 d (.B 191 .L .L)) .L)))))) (.W 47 f (.B 47 (.W 93 d (.W 127 d (.B 127 (.W 151 f (.B 151 .L .L)) .L))) (.W 93 d .L))))))))) (.W 23 f (.B 23 (.W 31 f (.B 31 (.W 61 d (.W 61 f (.B 61 (.W 79 d (.B 79 (.W 127 m2 (.B 127 (.W 157 f (.B 157 (.W 313 e .L) (.W 313 e .L))) (.W 157 f (.B 157 (.W 313 d .L) (.W 313 d .L))))) (.W 127 m2 (.B 127 (.W 229 d (.B 229 .L .L)) (.W 229 d (.B 229 .L .L)))))) (.W 79 d (.B 79 (.W 127 a (.B 127 (.W 157 f (.B 157 (.W 313 s .L) (.W 313 s .L))) a4)) (.W 127 a (.B 127 (.W 229 d (.B 229 .L .L)) .L))))))) (.W 61 d (.W 79 d (.B 79 .L .L))))) (.W 29 f (.B 29 (.W 31 f (.B 31 (.W 61 d (.W 61 f (.B 61 (.W 121 c .L) (.W 121 c .L)))) (.W 61 d .L))) (.W 31 f (.B 31 (.W 47 d (.B 47 (.W 61 f (.B 61 (.W 79 d (.B 79 (.W 127 e (.B 127 (.W 157 f (.B 157 (.W 313 e .L) (.W 313 e .L))) a4)) (.W 127 e (.B 127 (.W 253 e .L) .L)))) (.W 79 d (.B 79 (.W 127 d (.B 127 a4 .L)) (.W 127 d (.B 127 .L .L)))))) (.W 59 f (.B 59 (.W 61 f (.B 61 (.W 121 d .L) (.W 121 d .L))) (.W 61 f (.B 61 (.W 79 d (.B 79 (.W 127 [5,
  11] (.B 127 a4 .L)) (.W 127 [5, 7, 11] (.B 127 .L .L)))) (.W 79 d (.B 79 (.W 127 c (.B 127 .L .L)) (.W 127 b (.B 127 .L .L)))))))))) (.W 47 d (.B 47 (.W 79 d (.B 79 .L .L)) (.W 59 f (.B 59 .L .L)))))))))))))))) (.W 5 f (.W 9 f (.W 17 d .L))))

-- Section 8. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  refine ⟨63, fun n h hS he _ ha4 _ => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5P : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 5)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP E h5P
  generalize padicValNat 2 n = m at E ha4 hm
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 5) (e := 2) (by norm_num)) E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one ha4
  have h13d : 13 ∣ 1 + 5 ^ 2 := by norm_num
  have h13P := S7 13 (by norm_num) (by norm_num) (hn5 (by norm_num)) h13d
  have h7P := S1 7 (by norm_num) (by norm_num) (hn5 (by norm_num)) 13 h13P (by norm_num)
  have hled : ¬ 5 ^ 2 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 5 * 5 ^ 2 ∣ (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) =
          (2 ^ m + 1) * (∏ p ∈ P, (p + 1)) * (1 + 5 ^ 2) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul h5m hd).mul_right _
    rw [E] at h1
    have h2 : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (5 ^ 2) 5]
      exact h1
    have h3 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      omega
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h5P (h5 ▸ hp)
  have e1 : (1 + 5 ^ 2 : ℕ) = 26 := by norm_num
  have e2 : (5 ^ 2 : ℕ) = 25 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hc13 := S8 13 (by norm_num) (by norm_num) (hn5 (by norm_num)) h13d
      led := hled
      hm := hm }
  refine sound C tree [7, 13] [5] 3 (by decide +kernel) ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [List.mem_singleton.mp hy]
    exact h5P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z5_e2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Erdos1052_z5_e2.step_proof
