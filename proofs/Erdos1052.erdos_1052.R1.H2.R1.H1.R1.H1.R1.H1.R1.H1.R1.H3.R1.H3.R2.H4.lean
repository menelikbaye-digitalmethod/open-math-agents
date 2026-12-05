import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H4

Hypothesis H4 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2`: unitary perfect
numbers `n = 2 ^ a * 3 ^ 5 * (simple odd primes)` with `2 ^ 33 ∣ a`, not `367 ∣ n`, not `5503 ∣ n`, and a simple prime
`R ∣ 2 ^ a + 1` outside of which the `p + 1` hold at most four factors of 3, have `a ≤ 63` (so there are none with
`a > 0`).

Credit: @cole-dexter. The search and its soundness proof (Sections 1 to 6) are those of @aroth01's proof of step
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4` (the case `a` odd), reused under the project
license and changed in three places (the ledger, the filter in `candsA`, the field `hR`); the base lemmas (`facts`,
`path_bound`, `tail_bound`, `exists_child`, `kernel_balance_one`, ...) are those of reduction `...R1.H2.R1.H1.R1`,
and `root_mod` follows `fermat_root_ge_two_pow_34` of the reduction by @mattdorman that states this step.

Setting. `P` is the set of simple odd primes (3 is not one of them). `61 ∣ 1 + 3 ^ 5` is a simple prime that
divides no `p + 1`, and `31` divides only `61 + 1`. Every simple prime `p` has `p + 1 = 2 ^ i * 3 ^ j * d` with `d` a
product of distinct simple primes, each dividing only this `p + 1`. Balance: the product of the `1 + 1 / p` times
`(1 + 1 / 2 ^ a) * (244 / 243)` is `2`.

What changes when `a` is even. For `a` odd, `3 ∣ 2 ^ a + 1` and the `p + 1` hold at most four factors of 3. Here `a`
is even and they hold five (`led`: `3 ^ 6` does not divide their product), and the search with five does not end
in any reasonable time. The hypothesis of the step gives the missing fact: the fifth factor sits in `R + 1`, where
`R ∣ 2 ^ a + 1` and `2 ^ 33 ∣ a`, so that `R` is `1` modulo `2 ^ 34` (`root_mod`: the order of `2 ^ (a / 2 ^ 33)`
modulo `R` is `2 ^ 34`). Hence (`hR`) a set of simple primes none of which is `1` modulo `2 ^ 34` has at most four
factors of 3 in the product of its `p + 1`. In the search, a candidate `v` for which the product of the `x + 1` over
`X` and `v` would reach `3 ^ 5`, while neither `v` nor a member of `X` is `1` modulo `2 ^ 34`, is therefore not a simple
prime, and `candsA` leaves it out. The count of the paths in `low_kill` uses the ledger with five factors.

Proof. A search over statements `St P X Y N`: the members of the list `X` are simple primes, those of `Y` are
not, and every simple prime below `N` is in `X`.
* `cand_mem` / `extend`: a simple prime `p` of the window `[N, 2 * N - 1)` outside `X` has all the odd prime factors
  of `p + 1` below `N`, hence in `X` and open (dividing no `x + 1` with `x` in `X`), so `p` is one of the finitely
  many candidates `2 ^ i * 3 ^ j * d - 1`; and it is not `dead` (a candidate is dead when it is in `X` or `Y`,
  or fails a small-factor or Fermat test, which a prime passes; `candsA` already leaves out the multiples of the
  primes up to 47, which only shortens the lists).
* `up_kill`: the weight of `X` alone is at least `2`.
* `low_kill`: the unknown simple primes are at least `N` and lie on disjoint paths (`path_bound`) that start at a
  parent of an open member of `X`, at a prime `q` with `3 ∣ q + 1` (the ledger bounds their number) or at a
  Mersenne prime (`tail_bound`); so their weight is at most
  `((N + 1) / (N - 1)) ^ (opens + ledger) * (N + 1) / (N - 3)`, which is too small.
* `search` runs this as a program: it splits on the least live candidate `y` (with `y` the closure moves to `y`,
  without it the search stays in the window), and `sound` proves that `search ... = true` refutes the state.
The kernel evaluates the search (`decide +kernel`), 78744 steps in all. To keep each evaluation small the search
is cut into 100 pieces (Section 7): a piece stops at the states (`holes`) where other pieces start. The cut was
computed by a script; nothing about it is trusted.
-/

namespace OMA.P_Erdos1052_z3_e5_fermat33_part4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2 (zmod_zero_iff_dvd factorization_prod_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) (b : Bool) : List ℕ :=
  (((List.range 6).filter (fun j => (3 ^ j * S) % 3 ^ 6 != 0)).flatMap (fun j =>
    ((subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)).filter (fun v =>
        (3 ^ j * S) % 3 ^ 5 != 0 || b || v % 2 ^ 34 == 1))).filter (fun v => Nat.blt (v + 1) (2 * N) &&
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 233, 229, 211, 181, 251, 241, 239, 257, 227, 223, 199, 197, 191, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 193].all (fun q => v % q != 0 || v == q))

/-- Whether a member of `X` is `1` modulo `2 ^ 34` (only then can `X` hold the Fermat root). -/
def xr (X : List ℕ) : Bool := X.any (fun x => x % 2 ^ 34 == 1)

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N (xr X)

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  hR : ∀ T : Finset ℕ, T ⊆ P → (∀ x ∈ T, x % 2 ^ 34 ≠ 1) → ¬ 3 ^ 5 ∣ ∏ x ∈ T, (x + 1)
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

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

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

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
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
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 6 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩,
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d, hmem, hv⟩, ?_⟩⟩, hpN', ?_⟩
    · rw [bne_iff_ne]
      exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
    · by_contra ht
      rw [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at ht
      obtain ⟨⟨ht5, htX⟩, htp⟩ := ht
      have ht5' : (3 ^ j * succProd X) % 3 ^ 5 = 0 := by
        by_contra hne
        rw [(bne_iff_ne).mpr hne] at ht5
        exact absurd ht5 (by simp)
      have htp' : p % 2 ^ 34 ≠ 1 := fun he => by
        rw [(beq_iff_eq).mpr he] at htp
        exact absurd htp (by simp)
      have htX' : ∀ x ∈ X, x % 2 ^ 34 ≠ 1 := fun x hx he => by
        have : xr X = true := List.any_eq_true.mpr ⟨x, hx, (beq_iff_eq).mpr he⟩
        rw [this] at htX
        exact absurd htX (by simp)
      have hpT : p ∉ X.toFinset := fun hm => hpX (List.mem_toFinset.mp hm)
      have hsub : insert p X.toFinset ⊆ P :=
        Finset.insert_subset hp fun x hx => hXP x (List.mem_toFinset.mp hx)
      refine C.hR (insert p X.toFinset) hsub (fun x hx => ?_) ?_
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact htp'
        · exact htX' x (List.mem_toFinset.mp hx)
      · rw [Finset.prod_insert hpT, succProd_eq hXn]
        exact (Nat.dvd_of_mod_eq_zero ht5').trans (Nat.mul_dvd_mul_right hjdvd _)
    · have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 233, 229, 211, 181, 251, 241, 239, 257, 227, 223, 199, 197, 191, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 193], 1 < q := by decide
      rw [List.all_eq_true]
      intro q hq
      have hq1 : 1 < q := hsm q hq
      rw [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
      by_cases hpq : p = q
      · exact Or.inr hpq
      · left
        intro hm
        rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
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
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 64 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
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
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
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
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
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
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
def search (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1) (xr X))
      | some (y, r) =>
        search holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y (xr (y :: X))) &&
          search holes f X (y :: Y) N O S Pi r

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rw [Bool.and_eq_true, Nat.blt_eq] at this
          exact this.1
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y (xr (y :: X)) = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
def searchAt (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  search holes 100000 X Y N (opens X) (succProd X) X.prod (cands X N)

/-- A chunk with no holes needs no closure assumptions. -/
theorem no_holes {P : Finset ℕ} :
    ∀ X Y N, (X, Y, N) ∈ ([] : List (List ℕ × List ℕ × ℕ)) → St P X Y N → False :=
  fun _ _ _ hmem => absurd hmem List.not_mem_nil

/-- Soundness of one evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

-- Section 7. The pieces of the search (written by a script; each c theorem is one kernel evaluation).

def x159 : List ℕ := [541, 271, 43, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y159 : List ℕ := [3181, 1663, 1117, 127, 103, 73, 67, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem c159 : searchAt [] x159 y159 2161 = true := by
  decide +kernel

theorem d159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x159 y159 2161 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c159

def x1297 : List ℕ := [73, 67] ++ x159.drop 3
def y1297 : List ℕ := [1741, 1663, 571, 127, 103, 43, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem c1297 : searchAt [] x1297 y1297 1153 = true := by
  decide +kernel

theorem d1297 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1297 y1297 1153 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c1297

def x2744 : List ℕ := [524287, 69247, 8191, 541, 271, 103, 73] ++ x159.drop 3
def y2744 : List ℕ := [290047, 262111, 240607, 210943, 149503, 138493, 131071, 18127, 16381, 13183, 9343, 4327, 823, 127, 67] ++ y1297.drop 5

set_option maxHeartbeats 0 in
theorem c2744 : searchAt [] x2744 y2744 524287 = true := by
  decide +kernel

theorem d2744 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2744 y2744 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c2744

def x3739 : List ℕ := [149503, 131071] ++ x2744.drop 2
def y3739 : List ℕ := [262111, 210943, 69247] ++ y2744.drop 7

set_option maxHeartbeats 0 in
theorem c3739 : searchAt [] x3739 y3739 149503 = true := by
  decide +kernel

theorem d3739 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3739 y3739 149503 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c3739

def x5007 : List ℕ := [33554167, 4194271, 1048573, 524287, 262111, 210943] ++ x3739.tail
def y5007 : List ℕ := [912961303, 738197503, 612366631, 492762847, 111212287, 52625407, 46137211, 38273023, 37125967, 30797677, 27803071, 9281491, 4431871, 3289087, 1737691, 524221, 149503] ++ y3739.drop 2

set_option maxHeartbeats 0 in
theorem c5007 : searchAt [] x5007 y5007 1073733313 = true := by
  decide +kernel

theorem d5007 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5007 y5007 1073733313 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c5007

def x4591 : List ℕ := x5007
def y4591 : List ℕ := y5007.drop 2

set_option maxHeartbeats 0 in
theorem c4591 : searchAt [(x5007, y5007, 1073733313)] x4591 y4591 536866657 = true := by
  decide +kernel

theorem d4591 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4591 y4591 536866657 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d5007 C) _ _ _ _ (by norm_num) c4591

def x6299 : List ℕ := 4431871 :: x5007.drop 2
def y6299 : List ℕ := [38273023, 37125967, 30797677, 9281491, 4194271, 3289087, 1737691, 524221, 149503] ++ y3739.drop 2

set_option maxHeartbeats 0 in
theorem c6299 : searchAt [] x6299 y6299 35454961 = true := by
  decide +kernel

theorem d6299 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6299 y6299 35454961 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c6299

def x5818 : List ℕ := x6299
def y5818 : List ℕ := y6299.drop 2

set_option maxHeartbeats 0 in
theorem c5818 : searchAt [(x6299, y6299, 35454961)] x5818 y5818 35454961 = true := by
  decide +kernel

theorem d5818 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5818 y5818 35454961 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d6299 C) _ _ _ _ (by norm_num) c5818

def x4464 : List ℕ := x6299.tail
def y4464 : List ℕ := y6299.drop 5

set_option maxHeartbeats 0 in
theorem c4464 : searchAt [(x4591, y4591, 536866657), (x5818, y5818, 35454961)] x4464 y4464 2097145 = true := by
  decide +kernel

theorem d4464 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4464 y4464 2097145 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d4591 C
    · exact d5818 C) _ _ _ _ (by norm_num) c4464

def x7639 : List ℕ := 262111 :: x3739.tail
def y7639 : List ℕ := [240607, 210943] ++ y6299.drop 8

set_option maxHeartbeats 0 in
theorem c7639 : searchAt [] x7639 y7639 262111 = true := by
  decide +kernel

theorem d7639 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7639 y7639 262111 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c7639

def x7294 : List ℕ := x3739.tail
def y7294 : List ℕ := y7639.tail

set_option maxHeartbeats 0 in
theorem c7294 : searchAt [(x7639, y7639, 262111)] x7294 y7294 131071 = true := by
  decide +kernel

theorem d7294 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7294 y7294 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d7639 C) _ _ _ _ (by norm_num) c7294

def x3471 : List ℕ := x7294
def y3471 : List ℕ := y3739.drop 2

set_option maxHeartbeats 0 in
theorem c3471 : searchAt [(x3739, y3739, 149503), (x4464, y4464, 2097145), (x7294, y7294, 131071)] x3471 y3471 131071 = true := by
  decide +kernel

theorem d3471 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3471 y3471 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3739 C
    · exact d4464 C
    · exact d7294 C) _ _ _ _ (by norm_num) c3471

def x8634 : List ℕ := x7294.tail
def y8634 : List ℕ := 131071 :: y3471

set_option maxHeartbeats 0 in
theorem c8634 : searchAt [] x8634 y8634 131041 = true := by
  decide +kernel

theorem d8634 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8634 y8634 131041 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c8634

def x2466 : List ℕ := x8634.tail
def y2466 : List ℕ := y3739.drop 7

set_option maxHeartbeats 0 in
theorem c2466 : searchAt [(x2744, y2744, 524287), (x3471, y3471, 131071), (x8634, y8634, 131041)] x2466 y2466 4321 = true := by
  decide +kernel

theorem d2466 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2466 y2466 4321 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2744 C
    · exact d3471 C
    · exact d8634 C) _ _ _ _ (by norm_num) c2466

def x10603 : List ℕ := [16381, 8191, 571, 541, 271, 127] ++ x2744.drop 6
def y10603 : List ℕ := [69247, 18541, 9343, 4567, 4327, 103] ++ y3471.drop 8

set_option maxHeartbeats 0 in
theorem c10603 : searchAt [] x10603 y10603 65521 = true := by
  decide +kernel

theorem d10603 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10603 y10603 65521 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c10603

def x11856 : List ℕ := [524221, 292351, 262111, 131071, 69247, 18541] ++ x10603.tail
def y11856 : List ℕ := [138493, 16381] ++ y10603.drop 2

set_option maxHeartbeats 0 in
theorem c11856 : searchAt [] x11856 y11856 524221 = true := by
  decide +kernel

theorem d11856 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11856 y11856 524221 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c11856

def x11275 : List ℕ := x11856.drop 3
def y11275 : List ℕ := y11856.tail

set_option maxHeartbeats 0 in
theorem c11275 : searchAt [(x11856, y11856, 524221)] x11275 y11275 131071 = true := by
  decide +kernel

theorem d11275 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11275 y11275 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d11856 C) _ _ _ _ (by norm_num) c11275

def x10079 : List ℕ := x10603.tail
def y10079 : List ℕ := y11275.tail

set_option maxHeartbeats 0 in
theorem c10079 : searchAt [(x10603, y10603, 65521), (x11275, y11275, 131071)] x10079 y10079 16381 = true := by
  decide +kernel

theorem d10079 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10079 y10079 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d10603 C
    · exact d11275 C) _ _ _ _ (by norm_num) c10079

def x14835 : List ℕ := [274423, 34303, 16381, 13183, 8191, 127, 103, 67, 43] ++ x159.drop 4
def y14835 : List ℕ := [418303, 207517, 131071, 2143, 823, 607, 151, 37, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem c14835 : searchAt [] x14835 y14835 274423 = true := by
  decide +kernel

theorem d14835 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14835 y14835 274423 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c14835

def x14184 : List ℕ := x14835.tail
def y14184 : List ℕ := y14835.drop 3

set_option maxHeartbeats 0 in
theorem c14184 : searchAt [(x14835, y14835, 274423)] x14184 y14184 68605 = true := by
  decide +kernel

theorem d14184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14184 y14184 68605 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d14835 C) _ _ _ _ (by norm_num) c14184

def x14179 : List ℕ := x14835.drop 4
def y14179 : List ℕ := y14184

set_option maxHeartbeats 0 in
theorem c14179 : searchAt [(x14184, y14184, 68605)] x14179 y14179 8191 = true := by
  decide +kernel

theorem d14179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14179 y14179 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d14184 C) _ _ _ _ (by norm_num) c14179

def x14160 : List ℕ := x159.drop 4
def y14160 : List ℕ := y14835.drop 7

set_option maxHeartbeats 0 in
theorem c14160 : searchAt [(x14179, y14179, 8191)] x14160 y14160 37 = true := by
  decide +kernel

theorem d14160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14160 y14160 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d14179 C) _ _ _ _ (by norm_num) c14160

def x17853 : List ℕ := [524221, 262111, 149503, 131071, 8191, 1471, 1117, 191, 73, 43, 37, 23, 19] ++ x159.drop 6
def y17853 : List ℕ := [16381, 9343, 137, 127, 103, 47, 17, 367, 5503, 3]

set_option maxHeartbeats 0 in
theorem c17853 : searchAt [] x17853 y17853 524221 = true := by
  decide +kernel

theorem d17853 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17853 y17853 524221 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c17853

def x17848 : List ℕ := x17853.drop 4
def y17848 : List ℕ := y17853

set_option maxHeartbeats 0 in
theorem c17848 : searchAt [(x17853, y17853, 524221)] x17848 y17848 131041 = true := by
  decide +kernel

theorem d17848 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17848 y17848 131041 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d17853 C) _ _ _ _ (by norm_num) c17848

def x20453 : List ℕ := [25447, 3181, 383, 127, 103] ++ x17848.drop 5
def y20453 : List ℕ := [13183, 8191, 6361, 1531, 1471, 823, 257, 191, 137, 73] ++ y17853.drop 5

set_option maxHeartbeats 0 in
theorem c20453 : searchAt [] x20453 y20453 25447 = true := by
  decide +kernel

theorem d20453 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20453 y20453 25447 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c20453

def x22083 : List ℕ := [18793, 15823, 13183, 9397, 8191] ++ x20453.drop 2
def y22083 : List ℕ := [98047, 16381, 7621, 3181] ++ y20453.drop 3

set_option maxHeartbeats 0 in
theorem c22083 : searchAt [] x22083 y22083 75169 = true := by
  decide +kernel

theorem d22083 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22083 y22083 75169 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c22083

def x23445 : List ℕ := [1568767, 524287, 150343, 131071, 18793, 16381] ++ x22083.drop 2
def y23445 : List ℕ := [12058531, 4534951, 4194271, 1202743, 1048573, 281887, 263503, 98047, 94207, 15823] ++ y22083.drop 2

set_option maxHeartbeats 0 in
theorem c23445 : searchAt [] x23445 y23445 12550129 = true := by
  decide +kernel

theorem d23445 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23445 y23445 12550129 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c23445

def x23854 : List ℕ := x23445.tail
def y23854 : List ℕ := 1568767 :: y23445.drop 3

set_option maxHeartbeats 0 in
theorem c23854 : searchAt [] x23854 y23854 2097145 = true := by
  decide +kernel

theorem d23854 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23854 y23854 2097145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c23854

def x23347 : List ℕ := x23445.drop 4
def y23347 : List ℕ := y23445.drop 7

set_option maxHeartbeats 0 in
theorem c23347 : searchAt [(x23445, y23445, 12550129), (x23854, y23854, 2097145)] x23347 y23347 75169 = true := by
  decide +kernel

theorem d23347 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23347 y23347 75169 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d23445 C
    · exact d23854 C) _ _ _ _ (by norm_num) c23347

def x25176 : List ℕ := [98047, 18793, 16381, 15823] ++ x22083.drop 3
def y25176 : List ℕ := 13183 :: y22083.drop 2

set_option maxHeartbeats 0 in
theorem c25176 : searchAt [] x25176 y25176 98047 = true := by
  decide +kernel

theorem d25176 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25176 y25176 98047 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c25176

def x25883 : List ℕ := [131071, 126583] ++ x25176.tail
def y25883 : List ℕ := 98047 :: y25176

set_option maxHeartbeats 0 in
theorem c25883 : searchAt [] x25883 y25883 131071 = true := by
  decide +kernel

theorem d25883 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25883 y25883 131071 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c25883

def x25170 : List ℕ := x22083.drop 3
def y25170 : List ℕ := y25176

set_option maxHeartbeats 0 in
theorem c25170 : searchAt [(x25176, y25176, 98047), (x25883, y25883, 131071)] x25170 y25170 9397 = true := by
  decide +kernel

theorem d25170 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25170 y25170 9397 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d25176 C
    · exact d25883 C) _ _ _ _ (by norm_num) c25170

def x21958 : List ℕ := x25170.tail
def y21958 : List ℕ := y25176.tail

set_option maxHeartbeats 0 in
theorem c21958 : searchAt [(x22083, y22083, 75169), (x23347, y23347, 75169), (x25170, y25170, 9397)] x21958 y21958 8191 = true := by
  decide +kernel

theorem d21958 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21958 y21958 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d22083 C
    · exact d23347 C
    · exact d25170 C) _ _ _ _ (by norm_num) c21958

def x20192 : List ℕ := x21958.tail
def y20192 : List ℕ := y20453.drop 3

set_option maxHeartbeats 0 in
theorem c20192 : searchAt [(x20453, y20453, 25447), (x21958, y21958, 8191)] x20192 y20192 3057 = true := by
  decide +kernel

theorem d20192 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20192 y20192 3057 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d20453 C
    · exact d21958 C) _ _ _ _ (by norm_num) c20192

def x28923 : List ℕ := [524221, 262111, 131071, 8191, 4933, 2467, 1471, 617] ++ x20192.tail
def y28923 : List ℕ := [1696951, 1460167, 699007, 524287, 404113, 37591, 16381, 9397, 3181, 443, 383] ++ y20453.drop 6

set_option maxHeartbeats 0 in
theorem c28923 : searchAt [] x28923 y28923 4193761 = true := by
  decide +kernel

theorem d28923 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28923 y28923 4193761 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c28923

def x29707 : List ℕ := [1696951, 524287] ++ x28923.tail
def y29707 : List ℕ := [5978143, 4194271, 1460167, 1048573, 699007, 524221] ++ y28923.drop 4

set_option maxHeartbeats 0 in
theorem c29707 : searchAt [] x29707 y29707 6787801 = true := by
  decide +kernel

theorem d29707 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29707 y29707 6787801 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c29707

def x31173 : List ℕ := [11184127, 10102783, 4194271] ++ x29707.tail
def y31173 : List ℕ := [8096383, 5978143, 5840671, 5011927, 1696951] ++ y29707.drop 2

set_option maxHeartbeats 0 in
theorem c31173 : searchAt [] x31173 y31173 11184127 = true := by
  decide +kernel

theorem d31173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31173 y31173 11184127 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c31173

def x32006 : List ℕ := x31173.drop 2
def y32006 : List ℕ := 10102783 :: y31173

set_option maxHeartbeats 0 in
theorem c32006 : searchAt [] x32006 y32006 8388541 = true := by
  decide +kernel

theorem d32006 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32006 y32006 8388541 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c32006

def x30850 : List ℕ := x32006
def y30850 : List ℕ := y31173.drop 2

set_option maxHeartbeats 0 in
theorem c30850 : searchAt [(x31173, y31173, 11184127), (x32006, y32006, 8388541)] x30850 y30850 4194271 = true := by
  decide +kernel

theorem d30850 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30850 y30850 4194271 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d31173 C
    · exact d32006 C) _ _ _ _ (by norm_num) c30850

def x32879 : List ℕ := x29707.tail
def y32879 : List ℕ := [8096383, 5978143, 5840671, 5011927, 4194271] ++ y31173.drop 4

set_option maxHeartbeats 0 in
theorem c32879 : searchAt [] x32879 y32879 8388577 = true := by
  decide +kernel

theorem d32879 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32879 y32879 8388577 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c32879

def x30347 : List ℕ := x32879
def y30347 : List ℕ := y31173.drop 4

set_option maxHeartbeats 0 in
theorem c30347 : searchAt [(x30850, y30850, 4194271), (x32879, y32879, 8388577)] x30347 y30347 2097145 = true := by
  decide +kernel

theorem d30347 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30347 y30347 2097145 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d30850 C
    · exact d32879 C) _ _ _ _ (by norm_num) c30347

def x28517 : List ℕ := x28923.tail
def y28517 : List ℕ := y28923.drop 4

set_option maxHeartbeats 0 in
theorem c28517 : searchAt [(x28923, y28923, 4193761), (x29707, y29707, 6787801), (x30347, y30347, 2097145)] x28517 y28517 524221 = true := by
  decide +kernel

theorem d28517 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28517 y28517 524221 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d28923 C
    · exact d29707 C
    · exact d30347 C) _ _ _ _ (by norm_num) c28517

def x34232 : List ℕ := [1048447, 699007, 524287] ++ x28517.tail
def y34232 : List ℕ := [404113, 262111] ++ y28517.tail

set_option maxHeartbeats 0 in
theorem c34232 : searchAt [] x34232 y34232 1048447 = true := by
  decide +kernel

theorem d34232 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34232 y34232 1048447 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c34232

def x35008 : List ℕ := x34232.drop 2
def y35008 : List ℕ := 699007 :: y34232

set_option maxHeartbeats 0 in
theorem c35008 : searchAt [] x35008 y35008 524287 = true := by
  decide +kernel

theorem d35008 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35008 y35008 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c35008

def x33717 : List ℕ := x28517.tail
def y33717 : List ℕ := y34232.tail

set_option maxHeartbeats 0 in
theorem c33717 : searchAt [(x34232, y34232, 1048447), (x35008, y35008, 524287)] x33717 y33717 262141 = true := by
  decide +kernel

theorem d33717 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33717 y33717 262141 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d34232 C
    · exact d35008 C) _ _ _ _ (by norm_num) c33717

def x36203 : List ℕ := [10108927, 4194271, 1048573, 524287, 131071, 16381, 12721, 8191, 6361, 3181] ++ x28923.drop 6
def y36203 : List ℕ := [12050431, 5978143, 157951, 9871, 2467] ++ y28517.drop 5

set_option maxHeartbeats 0 in
theorem c36203 : searchAt [] x36203 y36203 20217853 = true := by
  decide +kernel

theorem d36203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36203 y36203 20217853 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c36203

def x36195 : List ℕ := x36203.drop 2
def y36195 : List ℕ := y36203.drop 2

set_option maxHeartbeats 0 in
theorem c36195 : searchAt [(x36203, y36203, 20217853)] x36195 y36195 2097145 = true := by
  decide +kernel

theorem d36195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36195 y36195 2097145 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d36203 C) _ _ _ _ (by norm_num) c36195

def x28319 : List ℕ := x28923.drop 6
def y28319 : List ℕ := y28517.drop 5

set_option maxHeartbeats 0 in
theorem c28319 : searchAt [(x28517, y28517, 524221), (x33717, y33717, 262141), (x36195, y36195, 2097145)] x28319 y28319 1471 = true := by
  decide +kernel

theorem d28319 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28319 y28319 1471 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d28517 C
    · exact d33717 C
    · exact d36195 C) _ _ _ _ (by norm_num) c28319

def x38404 : List ℕ := [8191, 3181, 823, 761] ++ x20192.tail
def y38404 : List ℕ := [16381, 6361, 1471, 617] ++ y28319

set_option maxHeartbeats 0 in
theorem c38404 : searchAt [] x38404 y38404 16381 = true := by
  decide +kernel

theorem d38404 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38404 y38404 16381 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c38404

def x39330 : List ℕ := [1471, 887, 823] ++ x20192.tail
def y39330 : List ℕ := [8191, 3547, 761, 617] ++ y28319

set_option maxHeartbeats 0 in
theorem c39330 : searchAt [] x39330 y39330 47041 = true := by
  decide +kernel

theorem d39330 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39330 y39330 47041 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c39330

def x40138 : List ℕ := [75181, 65983, 37591, 8191, 1471, 1031] ++ x39330.drop 2
def y40138 : List ℕ := [262111, 131071, 16381, 9397, 887] ++ y39330.drop 2

set_option maxHeartbeats 0 in
theorem c40138 : searchAt [] x40138 y40138 300721 = true := by
  decide +kernel

theorem d40138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40138 y40138 300721 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c40138

def x40768 : List ℕ := [524221, 262111, 131071] ++ x40138.tail
def y40768 : List ℕ := 75181 :: y40138.drop 2

set_option maxHeartbeats 0 in
theorem c40768 : searchAt [] x40768 y40768 524221 = true := by
  decide +kernel

theorem d40768 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40768 y40768 524221 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c40768

def x41693 : List ℕ := [524287, 524221, 262111, 131071, 75181] ++ x40138.drop 2
def y41693 : List ℕ := 65983 :: y40768.tail

set_option maxHeartbeats 0 in
theorem c41693 : searchAt [] x41693 y41693 1048573 = true := by
  decide +kernel

theorem d41693 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41693 y41693 1048573 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c41693

def x40130 : List ℕ := x40138.drop 2
def y40130 : List ℕ := y40768.tail

set_option maxHeartbeats 0 in
theorem c40130 : searchAt [(x40138, y40138, 300721), (x40768, y40768, 524221), (x41693, y41693, 1048573)] x40130 y40130 37591 = true := by
  decide +kernel

theorem d40130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40130 y40130 37591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d40138 C
    · exact d40768 C
    · exact d41693 C) _ _ _ _ (by norm_num) c40130

def x43898 : List ℕ := [524287, 524221, 262111, 131071, 25447, 8191, 3181, 1523, 1471] ++ x39330.drop 2
def y43898 : List ℕ := [50893, 16381, 6361, 6091, 1103, 1031] ++ y40138.drop 4

set_option maxHeartbeats 0 in
theorem c43898 : searchAt [] x43898 y43898 1048573 = true := by
  decide +kernel

theorem d43898 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43898 y43898 1048573 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c43898

def x43606 : List ℕ := x43898.drop 8
def y43606 : List ℕ := y43898.drop 4

set_option maxHeartbeats 0 in
theorem c43606 : searchAt [(x43898, y43898, 1048573)] x43606 y43606 1471 = true := by
  decide +kernel

theorem d43606 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43606 y43606 1471 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d43898 C) _ _ _ _ (by norm_num) c43606

def x40118 : List ℕ := x43606.tail
def y40118 : List ℕ := y40138.drop 4

set_option maxHeartbeats 0 in
theorem c40118 : searchAt [(x40130, y40130, 37591), (x43606, y43606, 1471)] x40118 y40118 823 = true := by
  decide +kernel

theorem d40118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40118 y40118 823 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d40130 C
    · exact d43606 C) _ _ _ _ (by norm_num) c40118

def x38257 : List ℕ := x20192.tail
def y38257 : List ℕ := 617 :: y28319

set_option maxHeartbeats 0 in
theorem c38257 : searchAt [(x38404, y38404, 16381), (x39330, y39330, 47041), (x40118, y40118, 823)] x38257 y38257 505 = true := by
  decide +kernel

theorem d38257 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38257 y38257 505 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d38404 C
    · exact d39330 C
    · exact d40118 C) _ _ _ _ (by norm_num) c38257

def x20174 : List ℕ := x38257.tail
def y20174 : List ℕ := y21958.drop 8

set_option maxHeartbeats 0 in
theorem c20174 : searchAt [(x20192, y20192, 3057), (x28319, y28319, 1471), (x38257, y38257, 505)] x20174 y20174 103 = true := by
  decide +kernel

theorem d20174 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20174 y20174 103 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d20192 C
    · exact d28319 C
    · exact d38257 C) _ _ _ _ (by norm_num) c20174

def x17824 : List ℕ := x20174.tail
def y17824 : List ℕ := y20174.tail

set_option maxHeartbeats 0 in
theorem c17824 : searchAt [(x17848, y17848, 131041), (x20174, y20174, 103)] x17824 y17824 43 = true := by
  decide +kernel

theorem d17824 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17824 y17824 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d17848 C
    · exact d20174 C) _ _ _ _ (by norm_num) c17824

def x47197 : List ℕ := [1033, 127, 73, 47] ++ x17824.tail
def y47197 : List ℕ := [9343, 8263, 8191, 7591, 4783, 3301, 1663, 1471, 751, 571, 103, 43] ++ y17824.tail

set_option maxHeartbeats 0 in
theorem c47197 : searchAt [] x47197 y47197 16513 = true := by
  decide +kernel

theorem d47197 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47197 y47197 16513 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c47197

def x48076 : List ℕ := [131071, 26407, 3301, 1471] ++ x47197.tail
def y48076 : List ℕ := [52813, 13723, 9343, 8191, 2287, 1663, 1033] ++ y47197.drop 8

set_option maxHeartbeats 0 in
theorem c48076 : searchAt [] x48076 y48076 131071 = true := by
  decide +kernel

theorem d48076 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48076 y48076 131071 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c48076

def x49450 : List ℕ := [67108351, 1048573, 770047, 524287, 524221, 262111, 131071, 9343, 9151, 8191] ++ x48076.drop 3
def y49450 : List ℕ := [306151423, 195591937, 33292033, 26922241, 12050431, 5978143, 4194271, 2324353, 18301, 16381, 7591, 3301] ++ y48076.drop 4

set_option maxHeartbeats 0 in
theorem c49450 : searchAt [] x49450 y49450 536866801 = true := by
  decide +kernel

theorem d49450 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49450 y49450 536866801 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c49450

def x49314 : List ℕ := x49450.drop 3
def y49314 : List ℕ := y49450.drop 8

set_option maxHeartbeats 0 in
theorem c49314 : searchAt [(x49450, y49450, 536866801)] x49314 y49314 524287 = true := by
  decide +kernel

theorem d49314 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49314 y49314 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d49450 C) _ _ _ _ (by norm_num) c49314

def x49309 : List ℕ := x49450.drop 7
def y49309 : List ℕ := y49314

set_option maxHeartbeats 0 in
theorem c49309 : searchAt [(x49314, y49314, 524287)] x49309 y49309 74737 = true := by
  decide +kernel

theorem d49309 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49309 y49309 74737 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d49314 C) _ _ _ _ (by norm_num) c49309

def x51340 : List ℕ := [146407, 18301, 16381] ++ x49309.tail
def y51340 : List ℕ := [149503, 131071, 74167, 18541, 13723, 9343] ++ y49314.drop 2

set_option maxHeartbeats 0 in
theorem c51340 : searchAt [] x51340 y51340 292813 = true := by
  decide +kernel

theorem d51340 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51340 y51340 292813 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c51340

def x51168 : List ℕ := x51340.tail
def y51168 : List ℕ := y51340.drop 2

set_option maxHeartbeats 0 in
theorem c51168 : searchAt [(x51340, y51340, 292813)] x51168 y51168 73201 = true := by
  decide +kernel

theorem d51168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51168 y51168 73201 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d51340 C) _ _ _ _ (by norm_num) c51168

def x52131 : List ℕ := [26922241, 524287, 131071, 18541] ++ x51168.tail
def y52131 : List ℕ := [67108351, 33548287, 16777183, 12050431, 9492991, 6881551, 4424767, 4194271, 3079627, 2373247, 1048573, 770047, 18301] ++ y51340.drop 4

set_option maxHeartbeats 0 in
theorem c52131 : searchAt [] x52131 y52131 107688961 = true := by
  decide +kernel

theorem d52131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52131 y52131 107688961 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c52131

def x52678 : List ℕ := 33548287 :: x52131.tail
def y52678 : List ℕ := [110104831, 67108351, 26922241] ++ y52131.drop 2

set_option maxHeartbeats 0 in
theorem c52678 : searchAt [] x52678 y52678 134193145 = true := by
  decide +kernel

theorem d52678 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52678 y52678 134193145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c52678

def x52119 : List ℕ := x52131.tail
def y52119 : List ℕ := y52131.drop 4

set_option maxHeartbeats 0 in
theorem c52119 : searchAt [(x52131, y52131, 107688961), (x52678, y52678, 134193145)] x52119 y52119 8388577 = true := by
  decide +kernel

theorem d52119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52119 y52119 8388577 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d52131 C
    · exact d52678 C) _ _ _ _ (by norm_num) c52119

def x52095 : List ℕ := x52131.drop 3
def y52095 : List ℕ := y52119.drop 8

set_option maxHeartbeats 0 in
theorem c52095 : searchAt [(x52119, y52119, 8388577)] x52095 y52095 74161 = true := by
  decide +kernel

theorem d52095 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52095 y52095 74161 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d52119 C) _ _ _ _ (by norm_num) c52095

def x54033 : List ℕ := [146407, 131071, 18541, 18301] ++ x49309.tail
def y54033 : List ℕ := [770047, 524287, 262111, 16381] ++ y52095.tail

set_option maxHeartbeats 0 in
theorem c54033 : searchAt [] x54033 y54033 585625 = true := by
  decide +kernel

theorem d54033 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54033 y54033 585625 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c54033

def x54749 : List ℕ := [2373247, 524287, 524221, 262111] ++ x54033.tail
def y54749 : List ℕ := [4424767, 4194271, 1048573, 770047, 146407] ++ y54033.drop 3

set_option maxHeartbeats 0 in
theorem c54749 : searchAt [] x54749 y54749 4746493 = true := by
  decide +kernel

theorem d54749 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54749 y54749 4746493 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c54749

def x54576 : List ℕ := x54749.drop 2
def y54576 : List ℕ := y54749.drop 4

set_option maxHeartbeats 0 in
theorem c54576 : searchAt [(x54749, y54749, 4746493)] x54576 y54576 524221 = true := by
  decide +kernel

theorem d54576 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54576 y54576 524221 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d54749 C) _ _ _ _ (by norm_num) c54576

def x55553 : List ℕ := [149921791, 33554167, 9492991, 4194271, 1048573, 770047, 524287] ++ x54576.tail
def y55553 : List ℕ := [3084522247, 2147483647, 2147477503, 1073733343, 12050431, 2373247, 524221] ++ y54576

set_option maxHeartbeats 0 in
theorem c55553 : searchAt [] x55553 y55553 4797497281 = true := by
  decide +kernel

theorem d55553 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x55553 y55553 4797497281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c55553

def x55939 : List ℕ := [24100861, 12050431] ++ x55553.drop 3
def y55939 : List ℕ := 9492991 :: y55553.drop 5

set_option maxHeartbeats 0 in
theorem c55939 : searchAt [] x55939 y55939 24100861 = true := by
  decide +kernel

theorem d55939 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x55939 y55939 24100861 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c55939

def x55526 : List ℕ := x55553.drop 5
def y55526 : List ℕ := y55553.drop 6

set_option maxHeartbeats 0 in
theorem c55526 : searchAt [(x55553, y55553, 4797497281), (x55939, y55939, 24100861)] x55526 y55526 770047 = true := by
  decide +kernel

theorem d55526 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x55526 y55526 770047 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d55553 C
    · exact d55939 C) _ _ _ _ (by norm_num) c55526

def x53933 : List ℕ := x54033.tail
def y53933 : List ℕ := y54576.tail

set_option maxHeartbeats 0 in
theorem c53933 : searchAt [(x54033, y54033, 585625), (x54576, y54576, 524221), (x55526, y55526, 770047)] x53933 y53933 131071 = true := by
  decide +kernel

theorem d53933 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53933 y53933 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d54033 C
    · exact d54576 C
    · exact d55526 C) _ _ _ _ (by norm_num) c53933

def x53929 : List ℕ := x54033.drop 3
def y53929 : List ℕ := y53933

set_option maxHeartbeats 0 in
theorem c53929 : searchAt [(x53933, y53933, 131071)] x53929 y53929 18301 = true := by
  decide +kernel

theorem d53929 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53929 y53929 18301 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d53933 C) _ _ _ _ (by norm_num) c53929

def x57968 : List ℕ := x49314.drop 6
def y57968 : List ℕ := 9151 :: y49314.drop 2

set_option maxHeartbeats 0 in
theorem c57968 : searchAt [] x57968 y57968 8191 = true := by
  decide +kernel

theorem d57968 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57968 y57968 8191 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c57968

def x48824 : List ℕ := x57968.tail
def y48824 : List ℕ := y49314.drop 3

set_option maxHeartbeats 0 in
theorem c48824 : searchAt [(x49309, y49309, 74737), (x51168, y51168, 73201), (x52095, y52095, 74161), (x53929, y53929, 18301), (x57968, y57968, 8191)] x48824 y48824 5881 = true := by
  decide +kernel

theorem d48824 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48824 y48824 5881 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d49309 C
    · exact d51168 C
    · exact d52095 C
    · exact d53929 C
    · exact d57968 C) _ _ _ _ (by norm_num) c48824

def x58885 : List ℕ := 1663 :: x47197.tail
def y58885 : List ℕ := [2161, 1471] ++ y48076.drop 6

set_option maxHeartbeats 0 in
theorem c58885 : searchAt [] x58885 y58885 6649 = true := by
  decide +kernel

theorem d58885 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58885 y58885 6649 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c58885

def x59578 : List ℕ := [131071, 8191, 2287, 2161] ++ x47197.tail
def y59578 : List ℕ := [149503, 74167, 69151, 18541, 16381, 9343, 1663] ++ y58885.tail

set_option maxHeartbeats 0 in
theorem c59578 : searchAt [] x59578 y59578 131071 = true := by
  decide +kernel

theorem d59578 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59578 y59578 131071 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c59578

def x60725 : List ℕ := [524287, 26407, 9343, 8191, 3301] ++ x59578.drop 3
def y60725 : List ℕ := [262111, 131071, 95083, 69151, 52813, 16381, 2287] ++ y59578.drop 6

set_option maxHeartbeats 0 in
theorem c60725 : searchAt [] x60725 y60725 524287 = true := by
  decide +kernel

theorem d60725 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60725 y60725 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c60725

def x61650 : List ℕ := x60725.drop 3
def y61650 : List ℕ := 9343 :: y60725.drop 6

set_option maxHeartbeats 0 in
theorem c61650 : searchAt [] x61650 y61650 16381 = true := by
  decide +kernel

theorem d61650 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x61650 y61650 16381 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c61650

def x59535 : List ℕ := x59578.drop 3
def y59535 : List ℕ := y59578.drop 6

set_option maxHeartbeats 0 in
theorem c59535 : searchAt [(x59578, y59578, 131071), (x60725, y60725, 524287), (x61650, y61650, 16381)] x59535 y59535 2161 = true := by
  decide +kernel

theorem d59535 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59535 y59535 2161 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d59578 C
    · exact d60725 C
    · exact d61650 C) _ _ _ _ (by norm_num) c59535

def x48054 : List ℕ := x47197.tail
def y48054 : List ℕ := y48076.drop 6

set_option maxHeartbeats 0 in
theorem c48054 : searchAt [(x48076, y48076, 131071), (x48824, y48824, 5881), (x58885, y58885, 6649), (x59535, y59535, 2161)] x48054 y48054 1009 = true := by
  decide +kernel

theorem d48054 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48054 y48054 1009 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d48076 C
    · exact d48824 C
    · exact d58885 C
    · exact d59535 C) _ _ _ _ (by norm_num) c48054

def x65621 : List ℕ := [15823, 9661, 8191, 6007, 4831, 751, 151, 127, 103, 47, 43] ++ x17848.drop 7
def y65621 : List ℕ := [13183, 1471, 823, 37] ++ y17824.tail

set_option maxHeartbeats 0 in
theorem c65621 : searchAt [] x65621 y65621 15823 = true := by
  decide +kernel

theorem d65621 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65621 y65621 15823 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c65621

def x65495 : List ℕ := x65621.drop 2
def y65495 : List ℕ := y65621.tail

set_option maxHeartbeats 0 in
theorem c65495 : searchAt [(x65621, y65621, 15823)] x65495 y65495 8191 = true := by
  decide +kernel

theorem d65495 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65495 y65495 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d65621 C) _ _ _ _ (by norm_num) c65495

def x64836 : List ℕ := x65621.drop 5
def y64836 : List ℕ := y65495.tail

set_option maxHeartbeats 0 in
theorem c64836 : searchAt [(x65495, y65495, 8191)] x64836 y64836 751 = true := by
  decide +kernel

theorem d64836 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64836 y64836 751 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d65495 C) _ _ _ _ (by norm_num) c64836

def x68408 : List ℕ := [28387, 8191, 1471, 823] ++ x64836.tail
def y68408 : List ℕ := [262111, 131071, 56773, 16381, 4831, 751] ++ y64836.tail

set_option maxHeartbeats 0 in
theorem c68408 : searchAt [] x68408 y68408 227089 = true := by
  decide +kernel

theorem d68408 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68408 y68408 227089 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c68408

def x67845 : List ℕ := x68408
def y67845 : List ℕ := y68408.drop 2

set_option maxHeartbeats 0 in
theorem c67845 : searchAt [(x68408, y68408, 227089)] x67845 y67845 113545 = true := by
  decide +kernel

theorem d67845 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67845 y67845 113545 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d68408 C) _ _ _ _ (by norm_num) c67845

def x69714 : List ℕ := [154591, 131071, 69151, 8191, 4831, 2161] ++ x68408.drop 3
def y69714 : List ℕ := [16381, 9661, 1471] ++ y68408.drop 5

set_option maxHeartbeats 0 in
theorem c69714 : searchAt [] x69714 y69714 154591 = true := by
  decide +kernel

theorem d69714 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69714 y69714 154591 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c69714

def x69711 : List ℕ := x69714.drop 3
def y69711 : List ℕ := y69714

set_option maxHeartbeats 0 in
theorem c69711 : searchAt [(x69714, y69714, 154591)] x69711 y69711 65521 = true := by
  decide +kernel

theorem d69711 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69711 y69711 65521 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d69714 C) _ _ _ _ (by norm_num) c69711

def x67831 : List ℕ := x68408.drop 3
def y67831 : List ℕ := y68408.drop 5

set_option maxHeartbeats 0 in
theorem c67831 : searchAt [(x67845, y67845, 113545), (x69711, y69711, 65521)] x67831 y67831 823 = true := by
  decide +kernel

theorem d67831 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67831 y67831 823 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d67845 C
    · exact d69711 C) _ _ _ _ (by norm_num) c67831

def x17820 : List ℕ := x17848.drop 7
def y17820 : List ℕ := y17824.tail

set_option maxHeartbeats 0 in
theorem c17820 : searchAt [(x17824, y17824, 43), (x47197, y47197, 16513), (x48054, y48054, 1009), (x64836, y64836, 751), (x67831, y67831, 823)] x17820 y17820 23 = true := by
  decide +kernel

theorem d17820 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17820 y17820 23 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d17824 C
    · exact d47197 C
    · exact d48054 C
    · exact d64836 C
    · exact d67831 C) _ _ _ _ (by norm_num) c17820

def x72477 : List ℕ := x17820.tail
def y72477 : List ℕ := 23 :: y17820

set_option maxHeartbeats 0 in
theorem c72477 : searchAt [] x72477 y72477 37 = true := by
  decide +kernel

theorem d72477 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72477 y72477 37 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c72477

def x5 : List ℕ := x159.drop 6
def y5 : List ℕ := y159.drop 7

set_option maxHeartbeats 0 in
theorem c5 : searchAt [(x159, y159, 2161), (x1297, y1297, 1153), (x2466, y2466, 4321), (x10079, y10079, 16381), (x14160, y14160, 37), (x17820, y17820, 23), (x72477, y72477, 37)] x5 y5 13 = true := by
  decide +kernel

theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 13 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d159 C
    · exact d1297 C
    · exact d2466 C
    · exact d10079 C
    · exact d14160 C
    · exact d17820 C
    · exact d72477 C) _ _ _ _ (by norm_num) c5

def x3 : List ℕ := x5.drop 2
def y3 : List ℕ := y5

set_option maxHeartbeats 0 in
theorem c3 : searchAt [(x5, y5, 13)] x3 y3 7 = true := by
  decide +kernel

theorem d3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3 y3 7 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d5 C) _ _ _ _ (by norm_num) c3

def x0 : List ℕ := [31, 61]
def y0 : List ℕ := [367, 5503, 3]

set_option maxHeartbeats 0 in
theorem c0 : searchAt [(x3, y3, 7)] x0 y0 3 = true := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 3 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3 C) _ _ _ _ (by norm_num) c0

-- Section 8. The step.

/-- A prime factor `R` of `2 ^ m + 1` with `2 ^ 33 ∣ m` is `1` modulo `2 ^ 34`. -/
theorem root_mod {m R : ℕ} (hd33 : 2 ^ 33 ∣ m) (hR : R.Prime) (hR2 : R ≠ 2)
    (hRd : R ∣ 2 ^ m + 1) : R % 2 ^ 34 = 1 := by
  obtain ⟨t, rfl⟩ := hd33
  set x : ZMod R := (2 : ZMod R) ^ t
  have hz0 : ((2 ^ (2 ^ 33 * t) + 1 : ℕ) : ZMod R) = 0 := zmod_zero_iff_dvd.mpr hRd
  push_cast at hz0
  have hx33_zero : x ^ (2 ^ 33) + 1 = 0 := by
    dsimp [x]
    rw [← pow_mul, mul_comm t _]
    exact hz0
  have hx33 : x ^ (2 ^ 33) = -1 := eq_neg_of_add_eq_zero_left hx33_zero
  have hx34 : x ^ (2 ^ 34) = 1 := by
    rw [show (2 : ℕ) ^ 34 = 2 ^ 33 * 2 from by norm_num, pow_mul, hx33]
    norm_num
  have hord_dvd : orderOf x ∣ 2 ^ 34 := orderOf_dvd_of_pow_eq_one hx34
  have hord_ndvd : ¬ orderOf x ∣ 2 ^ 33 := by
    intro hd
    have hx1 : x ^ (2 ^ 33) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have h2z : ((2 : ℕ) : ZMod R) = 0 := by
      rw [hx1] at hx33_zero
      exact_mod_cast hx33_zero
    have hR_dvd_2 : R ∣ 2 := zmod_zero_iff_dvd.mp h2z
    exact hR2 ((Nat.prime_dvd_prime_iff_eq hR Nat.prime_two).mp hR_dvd_2)
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj34 : j = 34 := by
    by_contra hj_ne
    have hj33 : j ≤ 33 := by omega
    exact hord_ndvd (hj_eq ▸ pow_dvd_pow 2 hj33)
  have hord_eq : orderOf x = 2 ^ 34 := hj_eq.trans (hj34 ▸ rfl)
  have hcop2R : (2 : ℕ).Coprime R := ((Nat.coprime_primes hR Nat.prime_two).mpr hR2).symm
  have hflt_mod : 2 ^ (R - 1) ≡ 1 [MOD R] := by
    rw [← Nat.totient_prime hR]
    exact Nat.ModEq.pow_totient hcop2R
  have hflt_z : ((2 ^ (R - 1) : ℕ) : ZMod R) = ((1 : ℕ) : ZMod R) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hflt_mod
  push_cast at hflt_z
  have hx_rm1 : x ^ (R - 1) = 1 := by
    dsimp [x]
    rw [← pow_mul, mul_comm t (R - 1), pow_mul, hflt_z, one_pow]
  have hdvd_rm1 : 2 ^ 34 ∣ R - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one hx_rm1
  have hR1 := hR.one_lt
  obtain ⟨k, hk⟩ := hdvd_rm1
  have e : R = 2 ^ 34 * k + 1 := by omega
  rw [e, Nat.mul_add_mod]
  norm_num

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H4 := by
  refine ⟨63, fun n h hS he h33 _ c367 c5503 _ _ _ hRex => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have h367P : 367 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => c367 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
  have h5503P : 5503 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => c5503 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
  obtain ⟨R, hRQ, -, -, hRd, hsum⟩ := hRex
  have hRpf : R ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hRQ)
  have hRp : R.Prime := Nat.prime_of_mem_primeFactors hRpf
  have hR2 : R ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hRQ)).1
  have hRmod : R % 2 ^ 34 = 1 := root_mod h33 hRp hR2 hRd
  have hRbud : ∀ T : Finset ℕ, T ⊆ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) →
      (∀ x ∈ T, x % 2 ^ 34 ≠ 1) → ¬ 3 ^ 5 ∣ ∏ x ∈ T, (x + 1) := by
    intro T hT hTm hd
    have hnz : ∀ x ∈ T, x + 1 ≠ 0 := fun x _ => Nat.succ_ne_zero x
    have hprod0 : (∏ x ∈ T, (x + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnz
    have h5 : 5 ≤ (∏ x ∈ T, (x + 1)).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hprod0).mp hd
    rw [factorization_prod_three T (fun x => x + 1) hnz] at h5
    have hsubT : T ⊆ (((n.primeFactors.erase 2).erase 3) \ {31, 61, R}) ∪ {31, 61} := by
      intro x hx
      have hxP := hT hx
      have hx3 : x ≠ 3 := fun e => (Finset.mem_filter.mp hxP).2 (Finset.mem_singleton.mpr e)
      have hxQ : x ∈ (n.primeFactors.erase 2).erase 3 :=
        Finset.mem_erase.mpr ⟨hx3, (Finset.mem_filter.mp hxP).1⟩
      have hxR : x ≠ R := fun e => hTm x hx (by rw [e]; exact hRmod)
      by_cases h31 : x = 31
      · exact Finset.mem_union_right _ (by simp [h31])
      by_cases h61 : x = 61
      · exact Finset.mem_union_right _ (by simp [h61])
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxQ, by simp [h31, h61, hxR]⟩)
    have h1 := Finset.sum_le_sum_of_subset (f := fun x => (x + 1).factorization 3) hsubT
    have h2 := Finset.sum_union_inter (s₁ := ((n.primeFactors.erase 2).erase 3) \ {31, 61, R})
      (s₂ := ({31, 61} : Finset ℕ)) (f := fun x => (x + 1).factorization 3)
    have h3 : ∑ x ∈ ({31, 61} : Finset ℕ), (x + 1).factorization 3 = 0 := by
      rw [Finset.sum_pair (by norm_num)]
      rw [Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 31 + 1),
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 61 + 1)]
    omega
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P
    at hP E h3P h367P h5503P hRbud
  generalize padicValNat 2 n = m at E hm
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 5 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) := by
      have e : (3 : ℕ) ^ 5 * 3 = 3 ^ 6 := by norm_num
      rw [e]
      exact hd.mul_left _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by norm_num
  have e2 : (3 ^ 5 : ℕ) = 243 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      hR := hRbud
      hm := hm }
  refine d0 C ⟨fun x hx => ?_, by decide +kernel, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · simp only [y0, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e5_fermat33_part4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H4 :=
  OMA.P_Erdos1052_z3_e5_fermat33_part4.step_proof
