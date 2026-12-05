import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H1

Hypothesis H1 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2`: unitary perfect
numbers `n = 2 ^ a * 3 ^ 5 * (simple odd primes)` with `2 ^ 33 ∣ a`, with `11`, `23`, `43`, `367`, `5503` dividing `n`,
and a simple prime `R ∣ 2 ^ a + 1` outside of which the `p + 1` hold at most four factors of 3 (two in `11 + 1` and
`23 + 1`, at most two elsewhere), have `a ≤ 63` (so there are none with `a > 0`).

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
The kernel evaluates the search (`decide +kernel`), 72907 steps in all. To keep each evaluation small the search
is cut into 116 pieces (Section 7): a piece stops at the states (`holes`) where other pieces start. The cut was
computed by a script; nothing about it is trusted.
-/

namespace OMA.P_Erdos1052_z3_e5_fermat33_part1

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

def x811 : List ℕ := [131071, 121453, 60727, 8191, 7591, 6121, 3061, 1531, 383, 73, 37, 19, 13, 7, 5, 5503, 43, 11, 23, 367, 31, 61]
def y811 : List ℕ := [262111, 16381, 12241, 11743, 1663, 733, 311, 191, 127, 103, 47, 3]

set_option maxHeartbeats 0 in
theorem c811 : searchAt [] x811 y811 524281 = true := by
  decide +kernel

theorem d811 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x811 y811 524281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c811

def x794 : List ℕ := x811.drop 4
def y794 : List ℕ := y811.drop 4

set_option maxHeartbeats 0 in
theorem c794 : searchAt [(x811, y811, 524281)] x794 y794 7591 = true := by
  decide +kernel

theorem d794 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x794 y794 7591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d811 C) _ _ _ _ (by norm_num) c794

def x2499 : List ℕ := [11743, 8191] ++ x794.tail
def y2499 : List ℕ := [12241, 9343, 7591] ++ y794

set_option maxHeartbeats 0 in
theorem c2499 : searchAt [] x2499 y2499 11743 = true := by
  decide +kernel

theorem d2499 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2499 y2499 11743 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c2499

def x3252 : List ℕ := [152671, 131071, 97927, 16381, 12241] ++ x2499.tail
def y3252 : List ℕ := [4194271, 524287, 149503, 38167, 30367, 24481, 11743] ++ y2499.tail

set_option maxHeartbeats 0 in
theorem c3252 : searchAt [] x3252 y3252 19541761 = true := by
  decide +kernel

theorem d3252 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3252 y3252 19541761 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c3252

def x4035 : List ℕ := 131071 :: x3252.drop 3
def y4035 : List ℕ := 97927 :: y3252.drop 3

set_option maxHeartbeats 0 in
theorem c4035 : searchAt [] x4035 y4035 131071 = true := by
  decide +kernel

theorem d4035 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4035 y4035 131071 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c4035

def x5294 : List ℕ := [1048447, 524287, 131071, 30367, 24481] ++ x3252.drop 4
def y5294 : List ℕ := [262111, 60733, 16381] ++ y3252.drop 6

set_option maxHeartbeats 0 in
theorem c5294 : searchAt [] x5294 y5294 1048447 = true := by
  decide +kernel

theorem d5294 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5294 y5294 1048447 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c5294

def x5960 : List ℕ := x5294.drop 4
def y5960 : List ℕ := 30367 :: y5294.drop 2

set_option maxHeartbeats 0 in
theorem c5960 : searchAt [] x5960 y5960 24481 = true := by
  decide +kernel

theorem d5960 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5960 y5960 24481 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c5960

def x5055 : List ℕ := x5960.tail
def y5055 : List ℕ := y5960.tail

set_option maxHeartbeats 0 in
theorem c5055 : searchAt [(x5294, y5294, 1048447), (x5960, y5960, 24481)] x5055 y5055 24481 = true := by
  decide +kernel

theorem d5055 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5055 y5055 24481 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d5294 C
    · exact d5960 C) _ _ _ _ (by norm_num) c5055

def x3226 : List ℕ := x2499.tail
def y3226 : List ℕ := y5055.tail

set_option maxHeartbeats 0 in
theorem c3226 : searchAt [(x3252, y3252, 19541761), (x4035, y4035, 131071), (x5055, y5055, 24481)] x3226 y3226 8191 = true := by
  decide +kernel

theorem d3226 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3226 y3226 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3252 C
    · exact d4035 C
    · exact d5055 C) _ _ _ _ (by norm_num) c3226

def x7659 : List ℕ := [524287, 391711, 131071, 12241, 11743, 9343] ++ x794.tail
def y7659 : List ℕ := [97927, 24481, 8191, 7591] ++ y794

set_option maxHeartbeats 0 in
theorem c7659 : searchAt [] x7659 y7659 524287 = true := by
  decide +kernel

theorem d7659 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7659 y7659 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c7659

def x2099 : List ℕ := x794.tail
def y2099 : List ℕ := 7591 :: y794

set_option maxHeartbeats 0 in
theorem c2099 : searchAt [(x2499, y2499, 11743), (x3226, y3226, 8191), (x7659, y7659, 524287)] x2099 y2099 6121 = true := by
  decide +kernel

theorem d2099 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2099 y2099 6121 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2499 C
    · exact d3226 C
    · exact d7659 C) _ _ _ _ (by norm_num) c2099

def x314 : List ℕ := x811.drop 8
def y314 : List ℕ := y794.tail

set_option maxHeartbeats 0 in
theorem c314 : searchAt [(x794, y794, 7591), (x2099, y2099, 6121)] x314 y314 1529 = true := by
  decide +kernel

theorem d314 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x314 y314 1529 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d794 C
    · exact d2099 C) _ _ _ _ (by norm_num) c314

def x9745 : List ℕ := [131071, 7621, 127, 103] ++ x794.drop 6
def y9745 : List ℕ := [780287, 524287, 372871, 243871, 195071, 132071, 48767, 15241, 11743, 8807, 8191, 7103, 6143, 4943, 1523, 887, 823, 761, 733, 617, 443, 383, 191, 73, 47, 3]

set_option maxHeartbeats 0 in
theorem c9745 : searchAt [] x9745 y9745 524281 = true := by
  decide +kernel

theorem d9745 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9745 y9745 524281 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c9745

def x10306 : List ℕ := x9745.tail
def y10306 : List ℕ := [195071, 132071, 131071] ++ y9745.drop 6

set_option maxHeartbeats 0 in
theorem c10306 : searchAt [] x10306 y10306 243841 = true := by
  decide +kernel

theorem d10306 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10306 y10306 243841 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c10306

def x11187 : List ℕ := [79103, 8191] ++ x9745.drop 2
def y11187 : List ℕ := [262111, 131071, 108631, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621] ++ y10306.drop 8

set_option maxHeartbeats 0 in
theorem c11187 : searchAt [] x11187 y11187 316409 = true := by
  decide +kernel

theorem d11187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11187 y11187 316409 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c11187

def x12069 : List ℕ := 91463 :: x11187.tail
def y12069 : List ℕ := [131071, 79103] ++ y11187.drop 3

set_option maxHeartbeats 0 in
theorem c12069 : searchAt [] x12069 y12069 182925 = true := by
  decide +kernel

theorem d12069 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12069 y12069 182925 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c12069

def x13008 : List ℕ := [4194271, 1048447, 131071, 108631] ++ x11187.tail
def y13008 : List ℕ := [2096893, 1397761, 786431, 780287, 524287, 262111, 210943, 196583, 195071, 156971, 132071, 91463] ++ y12069.tail

set_option maxHeartbeats 0 in
theorem c13008 : searchAt [] x13008 y13008 4194271 = true := by
  decide +kernel

theorem d13008 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13008 y13008 4194271 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c13008

def x13686 : List ℕ := x13008.drop 2
def y13686 : List ℕ := 1048447 :: y13008.drop 2

set_option maxHeartbeats 0 in
theorem c13686 : searchAt [] x13686 y13686 1048561 = true := by
  decide +kernel

theorem d13686 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13686 y13686 1048561 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c13686

def x14971 : List ℕ := [1048447, 524287, 210943] ++ x13686.tail
def y14971 : List ℕ := [786431, 780287, 262111, 196583, 195071, 156971, 132071, 131071, 91463] ++ y12069.tail

set_option maxHeartbeats 0 in
theorem c14971 : searchAt [] x14971 y14971 1048447 = true := by
  decide +kernel

theorem d14971 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14971 y14971 1048447 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c14971

def x15809 : List ℕ := 262111 :: x13686.tail
def y15809 : List ℕ := 210943 :: y14971.drop 3

set_option maxHeartbeats 0 in
theorem c15809 : searchAt [] x15809 y15809 524221 = true := by
  decide +kernel

theorem d15809 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15809 y15809 524221 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c15809

def x14814 : List ℕ := x13686.tail
def y14814 : List ℕ := y15809.tail

set_option maxHeartbeats 0 in
theorem c14814 : searchAt [(x14971, y14971, 1048447), (x15809, y15809, 524221)] x14814 y14814 108631 = true := by
  decide +kernel

theorem d14814 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14814 y14814 108631 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d14971 C
    · exact d15809 C) _ _ _ _ (by norm_num) c14814

def x14195 : List ℕ := x14814
def y14195 : List ℕ := y14971.drop 5

set_option maxHeartbeats 0 in
theorem c14195 : searchAt [(x14814, y14814, 108631)] x14195 y14195 108631 = true := by
  decide +kernel

theorem d14195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14195 y14195 108631 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d14814 C) _ _ _ _ (by norm_num) c14195

def x17044 : List ℕ := [4194271, 524287, 131071, 121951] ++ x11187.tail
def y17044 : List ℕ := [3145721, 2926823, 1397761, 1048573, 1048447, 786431, 780287, 372871, 262111, 196583, 195071, 132071, 108631] ++ y14971.drop 8

set_option maxHeartbeats 0 in
theorem c17044 : searchAt [] x17044 y17044 4194271 = true := by
  decide +kernel

theorem d17044 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17044 y17044 4194271 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c17044

def x18052 : List ℕ := [33554167, 4194271, 2096893, 1397761, 1048447] ++ x17044.drop 2
def y18052 : List ℕ := [201325001, 44728351, 36077567, 16773131, 12581357, 5853647, 2926823, 2795521, 786431, 780287, 524287] ++ y17044.drop 7

set_option maxHeartbeats 0 in
theorem c18052 : searchAt [] x18052 y18052 134216665 = true := by
  decide +kernel

theorem d18052 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18052 y18052 134216665 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c18052

def x18027 : List ℕ := x18052.drop 3
def y18027 : List ℕ := y18052.drop 8

set_option maxHeartbeats 0 in
theorem c18027 : searchAt [(x18052, y18052, 134216665)] x18027 y18027 1397761 = true := by
  decide +kernel

theorem d18027 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18027 y18027 1397761 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d18052 C) _ _ _ _ (by norm_num) c18027

def x16889 : List ℕ := x17044.drop 2
def y16889 : List ℕ := y17044.drop 7

set_option maxHeartbeats 0 in
theorem c16889 : searchAt [(x17044, y17044, 4194271), (x18027, y18027, 1397761)] x16889 y16889 524281 = true := by
  decide +kernel

theorem d16889 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16889 y16889 524281 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d17044 C
    · exact d18027 C) _ _ _ _ (by norm_num) c16889

def x19705 : List ℕ := 262111 :: x16889.tail
def y19705 : List ℕ := [372871, 196583, 195071, 132071, 131071] ++ y18027.drop 8

set_option maxHeartbeats 0 in
theorem c19705 : searchAt [] x19705 y19705 524221 = true := by
  decide +kernel

theorem d19705 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19705 y19705 524221 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c19705

def x19470 : List ℕ := x16889.tail
def y19470 : List ℕ := y19705.tail

set_option maxHeartbeats 0 in
theorem c19470 : searchAt [(x19705, y19705, 524221)] x19470 y19470 243901 = true := by
  decide +kernel

theorem d19470 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19470 y19470 243901 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d19705 C) _ _ _ _ (by norm_num) c19470

def x21164 : List ℕ := [67108351, 53995063, 6749383, 1048573, 524287, 132071, 131071] ++ x11187.tail
def y21164 : List ℕ := [153976831, 33292033, 4194271, 2797273, 1209631, 1048447, 372871, 262111, 210943, 121951] ++ y18027.drop 8

set_option maxHeartbeats 0 in
theorem c21164 : searchAt [] x21164 y21164 268433401 = true := by
  decide +kernel

theorem d21164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21164 y21164 268433401 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c21164

def x21078 : List ℕ := x21164.drop 4
def y21078 : List ℕ := y21164.drop 5

set_option maxHeartbeats 0 in
theorem c21078 : searchAt [(x21164, y21164, 268433401)] x21078 y21078 1048573 = true := by
  decide +kernel

theorem d21078 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21078 y21078 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d21164 C) _ _ _ _ (by norm_num) c21078

def x22853 : List ℕ := [524287, 162947] ++ x21164.drop 6
def y22853 : List ℕ := [262111, 210943, 156971, 132071] ++ y21078.drop 4

set_option maxHeartbeats 0 in
theorem c22853 : searchAt [] x22853 y22853 524287 = true := by
  decide +kernel

theorem d22853 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22853 y22853 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c22853

def x24568 : List ℕ := [524287, 407221, 195071] ++ x21164.drop 6
def y24568 : List ℕ := [262111, 210943, 182927, 162947] ++ y22853.drop 2

set_option maxHeartbeats 0 in
theorem c24568 : searchAt [] x24568 y24568 524287 = true := by
  decide +kernel

theorem d24568 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24568 y24568 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c24568

def x25423 : List ℕ := [2096893, 1209631, 1048573, 1048447, 524287] ++ x24568.drop 2
def y25423 : List ℕ := 407221 :: y24568

set_option maxHeartbeats 0 in
theorem c25423 : searchAt [] x25423 y25423 4193785 = true := by
  decide +kernel

theorem d25423 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25423 y25423 4193785 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c25423

def x24566 : List ℕ := x24568.drop 2
def y24566 : List ℕ := y24568

set_option maxHeartbeats 0 in
theorem c24566 : searchAt [(x24568, y24568, 524287), (x25423, y25423, 4193785)] x24566 y24566 390141 = true := by
  decide +kernel

theorem d24566 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24566 y24566 390141 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d24568 C
    · exact d25423 C) _ _ _ _ (by norm_num) c24566

def x26998 : List ℕ := [67108351, 3145327, 1209631, 524287, 407221, 196583] ++ x24566.tail
def y26998 : List ℕ := [38708191, 33292033, 16777183, 9677047, 4194271, 1048573, 372871, 210943, 195071] ++ y24568.drop 2

set_option maxHeartbeats 0 in
theorem c26998 : searchAt [] x26998 y26998 536866801 = true := by
  decide +kernel

theorem d26998 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26998 y26998 536866801 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c26998

def x28056 : List ℕ := [33554167, 5591041, 4194271, 3145327, 2795521, 1397761, 1209631, 1048573, 524287] ++ x26998.drop 5
def y28056 : List ℕ := [310377607, 38708191, 9677047, 407221] ++ y26998.drop 6

set_option maxHeartbeats 0 in
theorem c28056 : searchAt [] x28056 y28056 536866657 = true := by
  decide +kernel

theorem d28056 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28056 y28056 536866657 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c28056

def x27795 : List ℕ := x28056.drop 4
def y27795 : List ℕ := y28056.drop 3

set_option maxHeartbeats 0 in
theorem c27795 : searchAt [(x28056, y28056, 536866657)] x27795 y27795 2795521 = true := by
  decide +kernel

theorem d27795 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27795 y27795 2795521 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d28056 C) _ _ _ _ (by norm_num) c27795

def x27788 : List ℕ := x26998.drop 5
def y27788 : List ℕ := y27795

set_option maxHeartbeats 0 in
theorem c27788 : searchAt [(x27795, y27795, 2795521)] x27788 y27788 393165 = true := by
  decide +kernel

theorem d27788 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27788 y27788 393165 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d27795 C) _ _ _ _ (by norm_num) c27788

def x26598 : List ℕ := x27788
def y26598 : List ℕ := y26998.drop 7

set_option maxHeartbeats 0 in
theorem c26598 : searchAt [(x26998, y26998, 536866801), (x27788, y27788, 393165)] x26598 y26598 196583 = true := by
  decide +kernel

theorem d26598 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26598 y26598 196583 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d26998 C
    · exact d27788 C) _ _ _ _ (by norm_num) c26598

def x29495 : List ℕ := [524221, 262111, 210943] ++ x24566.tail
def y29495 : List ℕ := [4886663, 4194271, 2607167, 1397761, 1265657, 786431, 780287, 524287, 451103, 407221, 372871, 196583] ++ y26598.tail

set_option maxHeartbeats 0 in
theorem c29495 : searchAt [] x29495 y29495 4193761 = true := by
  decide +kernel

theorem d29495 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29495 y29495 4193761 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c29495

def x30508 : List ℕ := [19396213, 16777183, 524287] ++ x29495.tail
def y30508 : List ℕ := [36077567, 33810431, 33292033, 14435327, 8386571, 4886663, 4194271, 3145721, 2607167, 1397761, 1265657, 1048573, 786431, 780287, 524221] ++ y29495.drop 8

set_option maxHeartbeats 0 in
theorem c30508 : searchAt [] x30508 y30508 38792425 = true := by
  decide +kernel

theorem d30508 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30508 y30508 38792425 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c30508

def x31181 : List ℕ := x30508.tail
def y31181 : List ℕ := [41388791, 39093311, 36077567, 33810431, 33292033, 19396213] ++ y30508.drop 3

set_option maxHeartbeats 0 in
theorem c31181 : searchAt [] x31181 y31181 33554365 = true := by
  decide +kernel

theorem d31181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31181 y31181 33554365 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c31181

def x30316 : List ℕ := x31181
def y30316 : List ℕ := y30508.drop 3

set_option maxHeartbeats 0 in
theorem c30316 : searchAt [(x30508, y30508, 38792425), (x31181, y31181, 33554365)] x30316 y30316 16777183 = true := by
  decide +kernel

theorem d30316 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30316 y30316 16777183 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d30508 C
    · exact d31181 C) _ _ _ _ (by norm_num) c30316

def x31529 : List ℕ := x31181.tail
def y31529 : List ℕ := 16777183 :: y30316

set_option maxHeartbeats 0 in
theorem c31529 : searchAt [] x31529 y31529 16777153 = true := by
  decide +kernel

theorem d31529 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31529 y31529 16777153 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c31529

def x29911 : List ℕ := x31529
def y29911 : List ℕ := y30316.drop 8

set_option maxHeartbeats 0 in
theorem c29911 : searchAt [(x30316, y30316, 16777183), (x31529, y31529, 16777153)] x29911 y29911 1048573 = true := by
  decide +kernel

theorem d29911 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29911 y29911 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d30316 C
    · exact d31529 C) _ _ _ _ (by norm_num) c29911

def x31990 : List ℕ := x29495.tail
def y31990 : List ℕ := [780287, 524287] ++ y29911.drop 3

set_option maxHeartbeats 0 in
theorem c31990 : searchAt [] x31990 y31990 524221 = true := by
  decide +kernel

theorem d31990 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31990 y31990 524221 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c31990

def x33248 : List ℕ := [33554167, 16777183, 4194271, 1048447, 524287, 372871] ++ x31990.tail
def y33248 : List ℕ := [100663097, 77585077, 62439127, 39093311, 33810431, 17897807, 6290681, 4886663, 3145721, 2096893, 1265657, 1048573, 786431, 745741, 407221, 262111] ++ y29911.drop 7

set_option maxHeartbeats 0 in
theorem c33248 : searchAt [] x33248 y33248 134216665 = true := by
  decide +kernel

theorem d33248 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33248 y33248 134216665 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c33248

def x33225 : List ℕ := x33248.drop 3
def y33225 : List ℕ := y33248.drop 8

set_option maxHeartbeats 0 in
theorem c33225 : searchAt [(x33248, y33248, 134216665)] x33225 y33225 4193785 = true := by
  decide +kernel

theorem d33225 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33225 y33225 4193785 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d33248 C) _ _ _ _ (by norm_num) c33225

def x32909 : List ℕ := x33225.tail
def y32909 : List ℕ := y33225.drop 4

set_option maxHeartbeats 0 in
theorem c32909 : searchAt [(x33225, y33225, 4193785)] x32909 y32909 524287 = true := by
  decide +kernel

theorem d32909 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32909 y32909 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d33225 C) _ _ _ _ (by norm_num) c32909

def x34806 : List ℕ := x32909.tail
def y34806 : List ℕ := 524287 :: y33225.drop 6

set_option maxHeartbeats 0 in
theorem c34806 : searchAt [] x34806 y34806 745741 = true := by
  decide +kernel

theorem d34806 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34806 y34806 745741 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c34806

def x36104 : List ℕ := [67108351, 16777183, 2096893, 1048447, 524287, 407221] ++ x31990.tail
def y36104 : List ℕ := [532610821, 381820927, 143182847, 100663097, 49938431, 36077567, 33292033, 12581357, 9773303, 4194271, 3145721, 1265657, 1048573, 786431, 780287, 372871] ++ y33225.drop 7

set_option maxHeartbeats 0 in
theorem c36104 : searchAt [] x36104 y36104 536866801 = true := by
  decide +kernel

theorem d36104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36104 y36104 536866801 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c36104

def x35807 : List ℕ := x36104.tail
def y35807 : List ℕ := y36104.drop 4

set_option maxHeartbeats 0 in
theorem c35807 : searchAt [(x36104, y36104, 536866801)] x35807 y35807 33554365 = true := by
  decide +kernel

theorem d35807 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35807 y35807 33554365 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d36104 C) _ _ _ _ (by norm_num) c35807

def x35580 : List ℕ := x36104.drop 3
def y35580 : List ℕ := y35807.drop 7

set_option maxHeartbeats 0 in
theorem c35580 : searchAt [(x35807, y35807, 33554365)] x35580 y35580 2096893 = true := by
  decide +kernel

theorem d35580 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35580 y35580 2096893 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d35807 C) _ _ _ _ (by norm_num) c35580

def x35386 : List ℕ := x35580.tail
def y35386 : List ℕ := y35580.drop 3

set_option maxHeartbeats 0 in
theorem c35386 : searchAt [(x35580, y35580, 2096893)] x35386 y35386 524287 = true := by
  decide +kernel

theorem d35386 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35386 y35386 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d35580 C) _ _ _ _ (by norm_num) c35386

def x38126 : List ℕ := [2096893, 1397761, 1048447, 786431, 524287] ++ x31990.tail
def y38126 : List ℕ := [1048573, 780287, 451103, 407221] ++ y35386.tail

set_option maxHeartbeats 0 in
theorem c38126 : searchAt [] x38126 y38126 2096893 = true := by
  decide +kernel

theorem d38126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38126 y38126 2096893 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c38126

def x37825 : List ℕ := x38126.drop 2
def y37825 : List ℕ := y38126.tail

set_option maxHeartbeats 0 in
theorem c37825 : searchAt [(x38126, y38126, 2096893)] x37825 y37825 1048447 = true := by
  decide +kernel

theorem d37825 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37825 y37825 1048447 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d38126 C) _ _ _ _ (by norm_num) c37825

def x38857 : List ℕ := [67108351, 5591041, 2795521, 1397761, 1265657, 1048573, 1048447] ++ x38126.drop 4
def y38857 : List ℕ := [77585077, 4194271, 2096893, 786431] ++ y37825

set_option maxHeartbeats 0 in
theorem c38857 : searchAt [] x38857 y38857 268433401 = true := by
  decide +kernel

theorem d38857 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38857 y38857 268433401 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c38857

def x39516 : List ℕ := [2795521, 2096893, 1397761] ++ x38857.drop 5
def y39516 : List ℕ := [2607167, 1265657] ++ y38857.drop 3

set_option maxHeartbeats 0 in
theorem c39516 : searchAt [] x39516 y39516 2795521 = true := by
  decide +kernel

theorem d39516 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39516 y39516 2795521 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c39516

def x38803 : List ℕ := x38857.drop 5
def y38803 : List ℕ := y38857.drop 3

set_option maxHeartbeats 0 in
theorem c38803 : searchAt [(x38857, y38857, 268433401), (x39516, y39516, 2795521)] x38803 y38803 1048573 = true := by
  decide +kernel

theorem d38803 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38803 y38803 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d38857 C
    · exact d39516 C) _ _ _ _ (by norm_num) c38803

def x40279 : List ℕ := x38803.tail
def y40279 : List ℕ := 1048573 :: y38803

set_option maxHeartbeats 0 in
theorem c40279 : searchAt [] x40279 y40279 1048447 = true := by
  decide +kernel

theorem d40279 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40279 y40279 1048447 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c40279

def x37530 : List ℕ := x40279.tail
def y37530 : List ℕ := y37825.tail

set_option maxHeartbeats 0 in
theorem c37530 : searchAt [(x37825, y37825, 1048447), (x38803, y38803, 1048573), (x40279, y40279, 1048447)] x37530 y37530 524287 = true := by
  decide +kernel

theorem d37530 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37530 y37530 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d37825 C
    · exact d38803 C
    · exact d40279 C) _ _ _ _ (by norm_num) c37530

def x35348 : List ℕ := x31990.tail
def y35348 : List ℕ := y35386.tail

set_option maxHeartbeats 0 in
theorem c35348 : searchAt [(x35386, y35386, 524287), (x37530, y37530, 524287)] x35348 y35348 210943 = true := by
  decide +kernel

theorem d35348 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35348 y35348 210943 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d35386 C
    · exact d37530 C) _ _ _ _ (by norm_num) c35348

def x29467 : List ℕ := x35348
def y29467 : List ℕ := y29911.drop 7

set_option maxHeartbeats 0 in
theorem c29467 : searchAt [(x29495, y29495, 4193761), (x29911, y29911, 1048573), (x31990, y31990, 524221), (x32909, y32909, 524287), (x34806, y34806, 745741), (x35348, y35348, 210943)] x29467 y29467 210943 = true := by
  decide +kernel

theorem d29467 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29467 y29467 210943 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d29495 C
    · exact d29911 C
    · exact d31990 C
    · exact d32909 C
    · exact d34806 C
    · exact d35348 C) _ _ _ _ (by norm_num) c29467

def x42335 : List ℕ := [4194271, 524287, 524221, 372871, 262111] ++ x24566.tail
def y42335 : List ℕ := [18137887, 17897807, 16777183, 4886663, 4534471, 3145721, 1048573, 786431, 745741, 731711, 407221, 210943] ++ y29467

set_option maxHeartbeats 0 in
theorem c42335 : searchAt [] x42335 y42335 33554161 = true := by
  decide +kernel

theorem d42335 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42335 y42335 33554161 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c42335

def x41848 : List ℕ := x42335
def y41848 : List ℕ := y42335.drop 3

set_option maxHeartbeats 0 in
theorem c41848 : searchAt [(x42335, y42335, 33554161)] x41848 y41848 16777081 = true := by
  decide +kernel

theorem d41848 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41848 y41848 16777081 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d42335 C) _ _ _ _ (by norm_num) c41848

def x42885 : List ℕ := [145103071, 67108351, 16777183, 4534471] ++ x42335.tail
def y42885 : List ℕ := [232783871, 100663097, 17897807, 4194271] ++ y42335.drop 5

set_option maxHeartbeats 0 in
theorem c42885 : searchAt [] x42885 y42885 290206141 = true := by
  decide +kernel

theorem d42885 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42885 y42885 290206141 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c42885

def x42723 : List ℕ := x42885.drop 2
def y42723 : List ℕ := y42885.drop 2

set_option maxHeartbeats 0 in
theorem c42723 : searchAt [(x42885, y42885, 290206141)] x42723 y42723 33554365 = true := by
  decide +kernel

theorem d42723 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42723 y42723 33554365 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d42885 C) _ _ _ _ (by norm_num) c42723

def x42717 : List ℕ := x42335.tail
def y42717 : List ℕ := y42723.tail

set_option maxHeartbeats 0 in
theorem c42717 : searchAt [(x42723, y42723, 33554365)] x42717 y42717 4194289 = true := by
  decide +kernel

theorem d42717 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42717 y42717 4194289 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d42723 C) _ _ _ _ (by norm_num) c42717

def x44612 : List ℕ := [745741, 524287] ++ x42335.drop 3
def y44612 : List ℕ := [3145721, 1048573, 786431, 731711, 524221] ++ y41848.drop 7

set_option maxHeartbeats 0 in
theorem c44612 : searchAt [] x44612 y44612 2982961 = true := by
  decide +kernel

theorem d44612 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44612 y44612 2982961 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c44612

def x44130 : List ℕ := x44612.tail
def y44130 : List ℕ := y44612.drop 3

set_option maxHeartbeats 0 in
theorem c44130 : searchAt [(x44612, y44612, 2982961)] x44130 y44130 524287 = true := by
  decide +kernel

theorem d44130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44130 y44130 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d44612 C) _ _ _ _ (by norm_num) c44130

def x41403 : List ℕ := x44130.tail
def y41403 : List ℕ := y41848.drop 8

set_option maxHeartbeats 0 in
theorem c41403 : searchAt [(x41848, y41848, 16777081), (x42717, y42717, 4194289), (x44130, y44130, 524287)] x41403 y41403 372871 = true := by
  decide +kernel

theorem d41403 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41403 y41403 372871 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d41848 C
    · exact d42717 C
    · exact d44130 C) _ _ _ _ (by norm_num) c41403

def x45527 : List ℕ := [524287, 524221, 407221] ++ x41403.tail
def y45527 : List ℕ := [3145721, 1209631, 1048573, 907223, 786431, 780287, 372871] ++ y41403

set_option maxHeartbeats 0 in
theorem c45527 : searchAt [] x45527 y45527 2097145 = true := by
  decide +kernel

theorem d45527 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45527 y45527 2097145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c45527

def x46275 : List ℕ := [780287, 524287] ++ x45527.drop 2
def y46275 : List ℕ := [1048573, 524221] ++ y45527.drop 6

set_option maxHeartbeats 0 in
theorem c46275 : searchAt [] x46275 y46275 780287 = true := by
  decide +kernel

theorem d46275 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46275 y46275 780287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c46275

def x46741 : List ℕ := x46275.tail
def y46741 : List ℕ := 780287 :: y46275.tail

set_option maxHeartbeats 0 in
theorem c46741 : searchAt [] x46741 y46741 524287 = true := by
  decide +kernel

theorem d46741 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46741 y46741 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c46741

def x48210 : List ℕ := [67108351, 44728351, 1397761, 1048573, 786431, 524287, 524221] ++ x41403.tail
def y48210 : List ℕ := [54001663, 4194271, 2797273, 2795521, 1209631, 780287, 731711, 451103, 407221] ++ y45527.drop 6

set_option maxHeartbeats 0 in
theorem c48210 : searchAt [] x48210 y48210 268433401 = true := by
  decide +kernel

theorem d48210 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48210 y48210 268433401 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c48210

def x48121 : List ℕ := x48210.drop 3
def y48121 : List ℕ := y48210.drop 4

set_option maxHeartbeats 0 in
theorem c48121 : searchAt [(x48210, y48210, 268433401)] x48121 y48121 1048573 = true := by
  decide +kernel

theorem d48121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48121 y48121 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d48210 C) _ _ _ _ (by norm_num) c48121

def x48877 : List ℕ := x48121.tail
def y48877 : List ℕ := 1048573 :: y48121.tail

set_option maxHeartbeats 0 in
theorem c48877 : searchAt [] x48877 y48877 786431 = true := by
  decide +kernel

theorem d48877 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48877 y48877 786431 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c48877

def x49800 : List ℕ := [89456671, 67108351, 9677047, 2795521, 1397761, 1209631, 1048573] ++ x48877.tail
def y49800 : List ℕ := [310377607, 232783871, 33546251, 6291437, 5591041, 4194271, 907223, 786431] ++ y48121.tail

set_option maxHeartbeats 0 in
theorem c49800 : searchAt [] x49800 y49800 357826681 = true := by
  decide +kernel

theorem d49800 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49800 y49800 357826681 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c49800

def x49707 : List ℕ := x49800.drop 2
def y49707 : List ℕ := y49800.drop 2

set_option maxHeartbeats 0 in
theorem c49707 : searchAt [(x49800, y49800, 357826681)] x49707 y49707 38708185 = true := by
  decide +kernel

theorem d49707 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49707 y49707 38708185 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d49800 C) _ _ _ _ (by norm_num) c49707

def x49583 : List ℕ := x49800.drop 4
def y49583 : List ℕ := y49800.drop 6

set_option maxHeartbeats 0 in
theorem c49583 : searchAt [(x49707, y49707, 38708185)] x49583 y49583 2795521 = true := by
  decide +kernel

theorem d49583 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49583 y49583 2795521 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d49707 C) _ _ _ _ (by norm_num) c49583

def x50970 : List ℕ := x49800.drop 6
def y50970 : List ℕ := 1209631 :: y49583

set_option maxHeartbeats 0 in
theorem c50970 : searchAt [] x50970 y50970 1048573 = true := by
  decide +kernel

theorem d50970 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x50970 y50970 1048573 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c50970

def x51421 : List ℕ := x48877.tail
def y51421 : List ℕ := 1048573 :: y49583

set_option maxHeartbeats 0 in
theorem c51421 : searchAt [] x51421 y51421 1048573 = true := by
  decide +kernel

theorem d51421 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51421 y51421 1048573 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c51421

def x47654 : List ℕ := x51421
def y47654 : List ℕ := y48210.drop 7

set_option maxHeartbeats 0 in
theorem c47654 : searchAt [(x48121, y48121, 1048573), (x48877, y48877, 786431), (x49583, y49583, 2795521), (x50970, y50970, 1048573), (x51421, y51421, 1048573)] x47654 y47654 524287 = true := by
  decide +kernel

theorem d47654 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47654 y47654 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d48121 C
    · exact d48877 C
    · exact d49583 C
    · exact d50970 C
    · exact d51421 C) _ _ _ _ (by norm_num) c47654

def x53027 : List ℕ := 524287 :: x41403.tail
def y53027 : List ℕ := [907223, 786431, 780287, 731711, 524221] ++ y47654

set_option maxHeartbeats 0 in
theorem c53027 : searchAt [] x53027 y53027 1048573 = true := by
  decide +kernel

theorem d53027 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53027 y53027 1048573 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c53027

def x52465 : List ℕ := x53027
def y52465 : List ℕ := y53027.drop 3

set_option maxHeartbeats 0 in
theorem c52465 : searchAt [(x53027, y53027, 1048573)] x52465 y52465 524287 = true := by
  decide +kernel

theorem d52465 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52465 y52465 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d53027 C) _ _ _ _ (by norm_num) c52465

def x47652 : List ℕ := x41403.tail
def y47652 : List ℕ := y47654

set_option maxHeartbeats 0 in
theorem c47652 : searchAt [(x47654, y47654, 524287), (x52465, y52465, 524287)] x47652 y47652 524221 = true := by
  decide +kernel

theorem d47652 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47652 y47652 524221 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d47654 C
    · exact d52465 C) _ _ _ _ (by norm_num) c47652

def x45484 : List ℕ := x47652
def y45484 : List ℕ := y45527.drop 6

set_option maxHeartbeats 0 in
theorem c45484 : searchAt [(x45527, y45527, 2097145), (x46275, y46275, 780287), (x46741, y46741, 524287), (x47652, y47652, 524221)] x45484 y45484 262111 = true := by
  decide +kernel

theorem d45484 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45484 y45484 262111 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d45527 C
    · exact d46275 C
    · exact d46741 C
    · exact d47652 C) _ _ _ _ (by norm_num) c45484

def x53904 : List ℕ := [1048573, 786431, 745741, 524287, 407221, 372871] ++ x24566.tail
def y53904 : List ℕ := [67108351, 54001663, 23863711, 6749383, 4194271, 1048447, 262111] ++ y41403

set_option maxHeartbeats 0 in
theorem c53904 : searchAt [] x53904 y53904 268434433 = true := by
  decide +kernel

theorem d53904 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53904 y53904 268434433 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c53904

def x54445 : List ℕ := 1048447 :: x53904.drop 2
def y54445 : List ℕ := 786431 :: y53904.drop 6

set_option maxHeartbeats 0 in
theorem c54445 : searchAt [] x54445 y54445 1048447 = true := by
  decide +kernel

theorem d54445 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54445 y54445 1048447 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c54445

def x53717 : List ℕ := x53904.drop 3
def y53717 : List ℕ := y54445.tail

set_option maxHeartbeats 0 in
theorem c53717 : searchAt [(x53904, y53904, 268434433), (x54445, y54445, 1048447)] x53717 y53717 524287 = true := by
  decide +kernel

theorem d53717 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53717 y53717 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d53904 C
    · exact d54445 C) _ _ _ _ (by norm_num) c53717

def x55851 : List ℕ := 524287 :: x53904.drop 5
def y55851 : List ℕ := [731711, 407221] ++ y53717

set_option maxHeartbeats 0 in
theorem c55851 : searchAt [] x55851 y55851 524287 = true := by
  decide +kernel

theorem d55851 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x55851 y55851 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c55851

def x57897 : List ℕ := 524287 :: x24566.tail
def y57897 : List ℕ := [786431, 780287, 731711, 451103, 407221, 372871] ++ y53717

set_option maxHeartbeats 0 in
theorem c57897 : searchAt [] x57897 y57897 524287 = true := by
  decide +kernel

theorem d57897 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57897 y57897 524287 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c57897

def x57233 : List ℕ := x24566.tail
def y57233 : List ℕ := y57897.drop 3

set_option maxHeartbeats 0 in
theorem c57233 : searchAt [(x57897, y57897, 524287)] x57233 y57233 524281 = true := by
  decide +kernel

theorem d57233 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57233 y57233 524281 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d57897 C) _ _ _ _ (by norm_num) c57233

def x56624 : List ℕ := x57233
def y56624 : List ℕ := y57897.drop 5

set_option maxHeartbeats 0 in
theorem c56624 : searchAt [(x57233, y57233, 524281)] x56624 y56624 262141 = true := by
  decide +kernel

theorem d56624 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56624 y56624 262141 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d57233 C) _ _ _ _ (by norm_num) c56624

def x26388 : List ℕ := x57233
def y26388 : List ℕ := y26598.tail

set_option maxHeartbeats 0 in
theorem c26388 : searchAt [(x26598, y26598, 196583), (x29467, y29467, 210943), (x41403, y41403, 372871), (x45484, y45484, 262111), (x53717, y53717, 524287), (x55851, y55851, 524287), (x56624, y56624, 262141)] x26388 y26388 131071 = true := by
  decide +kernel

theorem d26388 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26388 y26388 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d26598 C
    · exact d29467 C
    · exact d41403 C
    · exact d45484 C
    · exact d53717 C
    · exact d55851 C
    · exact d56624 C) _ _ _ _ (by norm_num) c26388

def x23752 : List ℕ := x57233
def y23752 : List ℕ := y24568.drop 3

set_option maxHeartbeats 0 in
theorem c23752 : searchAt [(x24566, y24566, 390141), (x26388, y26388, 131071)] x23752 y23752 131071 = true := by
  decide +kernel

theorem d23752 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23752 y23752 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d24566 C
    · exact d26388 C) _ _ _ _ (by norm_num) c23752

def x22341 : List ℕ := x57233
def y22341 : List ℕ := y22853.drop 3

set_option maxHeartbeats 0 in
theorem c22341 : searchAt [(x22853, y22853, 524287), (x23752, y23752, 131071)] x22341 y22341 131071 = true := by
  decide +kernel

theorem d22341 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22341 y22341 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d22853 C
    · exact d23752 C) _ _ _ _ (by norm_num) c22341

def x60599 : List ℕ := [262111, 210943] ++ x11187.tail
def y60599 : List ℕ := [196583, 195071, 182927, 162947, 156971, 132071, 131071] ++ y22341.tail

set_option maxHeartbeats 0 in
theorem c60599 : searchAt [] x60599 y60599 262111 = true := by
  decide +kernel

theorem d60599 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60599 y60599 262111 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c60599

def x61590 : List ℕ := x60599.tail
def y61590 : List ℕ := 262111 :: y60599

set_option maxHeartbeats 0 in
theorem c61590 : searchAt [] x61590 y61590 210943 = true := by
  decide +kernel

theorem d61590 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x61590 y61590 210943 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c61590

def x62405 : List ℕ := 262111 :: x11187.tail
def y62405 : List ℕ := 210943 :: y60599

set_option maxHeartbeats 0 in
theorem c62405 : searchAt [] x62405 y62405 262111 = true := by
  decide +kernel

theorem d62405 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62405 y62405 262111 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c62405

def x63202 : List ℕ := x11187.tail
def y63202 : List ℕ := 262111 :: y62405

set_option maxHeartbeats 0 in
theorem c63202 : searchAt [] x63202 y63202 262081 = true := by
  decide +kernel

theorem d63202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63202 y63202 262081 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c63202

def x59826 : List ℕ := x63202
def y59826 : List ℕ := y60599.drop 2

set_option maxHeartbeats 0 in
theorem c59826 : searchAt [(x60599, y60599, 262111), (x61590, y61590, 210943), (x62405, y62405, 262111), (x63202, y63202, 262081)] x59826 y59826 131041 = true := by
  decide +kernel

theorem d59826 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59826 y59826 131041 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d60599 C
    · exact d61590 C
    · exact d62405 C
    · exact d63202 C) _ _ _ _ (by norm_num) c59826

def x58580 : List ℕ := x63202
def y58580 : List ℕ := y60599.drop 6

set_option maxHeartbeats 0 in
theorem c58580 : searchAt [(x59826, y59826, 131041)] x58580 y58580 131041 = true := by
  decide +kernel

theorem d58580 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58580 y58580 131041 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d59826 C) _ _ _ _ (by norm_num) c58580

def x16875 : List ℕ := x63202
def y16875 : List ℕ := y18027.drop 8

set_option maxHeartbeats 0 in
theorem c16875 : searchAt [(x16889, y16889, 524281), (x19470, y19470, 243901), (x21078, y21078, 1048573), (x22341, y22341, 131071), (x58580, y58580, 131041)] x16875 y16875 65521 = true := by
  decide +kernel

theorem d16875 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16875 y16875 65521 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d16889 C
    · exact d19470 C
    · exact d21078 C
    · exact d22341 C
    · exact d58580 C) _ _ _ _ (by norm_num) c16875

def x65679 : List ℕ := [524287, 210943, 131071, 75181, 37591, 11743] ++ x9745.drop 2
def y65679 : List ℕ := [1265657, 1048573, 786431, 563663, 132071, 79103, 70457, 39551, 26161, 14207, 13183, 9887, 9397, 8807, 8191, 7621] ++ y10306.drop 8

set_option maxHeartbeats 0 in
theorem c65679 : searchAt [] x65679 y65679 2097145 = true := by
  decide +kernel

theorem d65679 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65679 y65679 2097145 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c65679

def x65554 : List ℕ := x65679.drop 2
def y65554 : List ℕ := y65679.drop 4

set_option maxHeartbeats 0 in
theorem c65554 : searchAt [(x65679, y65679, 2097145)] x65554 y65554 131071 = true := by
  decide +kernel

theorem d65554 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65554 y65554 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d65679 C) _ _ _ _ (by norm_num) c65554

def x64814 : List ℕ := x65679.drop 4
def y64814 : List ℕ := y65679.drop 7

set_option maxHeartbeats 0 in
theorem c64814 : searchAt [(x65554, y65554, 131071)] x64814 y64814 37591 = true := by
  decide +kernel

theorem d64814 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64814 y64814 37591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d65554 C) _ _ _ _ (by norm_num) c64814

def x64411 : List ℕ := x64814.tail
def y64411 : List ℕ := y65554.drop 5

set_option maxHeartbeats 0 in
theorem c64411 : searchAt [(x64814, y64814, 37591)] x64411 y64411 23485 = true := by
  decide +kernel

theorem d64411 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64411 y64411 23485 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d64814 C) _ _ _ _ (by norm_num) c64411

def x67525 : List ℕ := x9745.drop 2
def y67525 : List ℕ := 11743 :: y65554.drop 7

set_option maxHeartbeats 0 in
theorem c67525 : searchAt [] x67525 y67525 8065 = true := by
  decide +kernel

theorem d67525 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67525 y67525 8065 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c67525

def x11070 : List ℕ := x67525
def y11070 : List ℕ := y64814.drop 8

set_option maxHeartbeats 0 in
theorem c11070 : searchAt [(x11187, y11187, 316409), (x12069, y12069, 182925), (x13008, y13008, 4194271), (x13686, y13686, 1048561), (x14195, y14195, 108631), (x16875, y16875, 65521), (x64411, y64411, 23485), (x67525, y67525, 8065)] x11070 y11070 8065 = true := by
  decide +kernel

theorem d11070 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11070 y11070 8065 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d11187 C
    · exact d12069 C
    · exact d13008 C
    · exact d13686 C
    · exact d14195 C
    · exact d16875 C
    · exact d64411 C
    · exact d67525 C) _ _ _ _ (by norm_num) c11070

def x11 : List ℕ := x794.drop 6
def y11 : List ℕ := [47, 3]

set_option maxHeartbeats 0 in
theorem c11 : searchAt [(x314, y314, 1529), (x9745, y9745, 524281), (x10306, y10306, 243841), (x11070, y11070, 8065)] x11 y11 73 = true := by
  decide +kernel

theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11 y11 73 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d314 C
    · exact d9745 C
    · exact d10306 C
    · exact d11070 C) _ _ _ _ (by norm_num) c11

def x69394 : List ℕ := [190753, 155383, 131071, 19423, 8191, 823, 751, 733, 607, 127, 103, 47] ++ x11.tail
def y69394 : List ℕ := [16381, 6007, 1213, 151, 37, 3]

set_option maxHeartbeats 0 in
theorem c69394 : searchAt [] x69394 y69394 190753 = true := by
  decide +kernel

theorem d69394 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69394 y69394 190753 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c69394

def x69881 : List ℕ := x69394.tail
def y69881 : List ℕ := 190753 :: y69394

set_option maxHeartbeats 0 in
theorem c69881 : searchAt [] x69881 y69881 155383 = true := by
  decide +kernel

theorem d69881 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69881 y69881 155383 → False :=
  chunk_sound C _ no_holes _ _ _ _ (by norm_num) c69881

def x68973 : List ℕ := x69394.drop 4
def y68973 : List ℕ := y69394.tail

set_option maxHeartbeats 0 in
theorem c68973 : searchAt [(x69394, y69394, 190753), (x69881, y69881, 155383)] x68973 y68973 16381 = true := by
  decide +kernel

theorem d68973 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68973 y68973 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d69394 C
    · exact d69881 C) _ _ _ _ (by norm_num) c68973

def x4 : List ℕ := x11.drop 3
def y4 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem c4 : searchAt [(x11, y11, 73), (x68973, y68973, 16381)] x4 y4 13 = true := by
  decide +kernel

theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4 y4 13 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d11 C
    · exact d68973 C) _ _ _ _ (by norm_num) c4

def x0 : List ℕ := [5503, 43, 11, 23, 367, 31, 61]
def y0 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem c0 : searchAt [(x4, y4, 13)] x0 y0 3 = true := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 3 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d4 C) _ _ _ _ (by norm_num) c0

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

set_option maxHeartbeats 1000000 in
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H1 := by
  refine ⟨63, fun n h hS he h33 _ hforced _ _ hRex => ?_⟩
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
  have hin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ n →
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := fun q hq hq2 hq3 hqn =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩⟩,
      fun hm => hq3 (Finset.mem_singleton.mp hm)⟩
  have h11P := hin 11 (by norm_num) (by norm_num) (by norm_num) (hforced 11 (by decide))
  have h23P := hin 23 (by norm_num) (by norm_num) (by norm_num) (hforced 23 (by decide))
  have h43P := hin 43 (by norm_num) (by norm_num) (by norm_num) (hforced 43 (by decide))
  have h367P := hin 367 (by norm_num) (by norm_num) (by norm_num) (hforced 367 (by decide))
  have h5503P := hin 5503 (by norm_num) (by norm_num) (by norm_num) (hforced 5503 (by decide))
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
    have hsubT : T ⊆ (((n.primeFactors.erase 2).erase 3) \ {11, 23, 31, 43, 61, 367, 5503, R}) ∪
        {11, 23, 31, 43, 61, 367, 5503} := by
      intro x hx
      have hxP := hT hx
      have hx3 : x ≠ 3 := fun e => (Finset.mem_filter.mp hxP).2 (Finset.mem_singleton.mpr e)
      have hxQ : x ∈ (n.primeFactors.erase 2).erase 3 :=
        Finset.mem_erase.mpr ⟨hx3, (Finset.mem_filter.mp hxP).1⟩
      have hxR : x ≠ R := fun e => hTm x hx (by rw [e]; exact hRmod)
      by_cases hxF : x ∈ ({11, 23, 31, 43, 61, 367, 5503} : Finset ℕ)
      · exact Finset.mem_union_right _ hxF
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxQ, fun hm => ?_⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm hxF
        rcases hm with h | h | h | h | h | h | h | h
        · exact hxF (Or.inl h)
        · exact hxF (Or.inr (Or.inl h))
        · exact hxF (Or.inr (Or.inr (Or.inl h)))
        · exact hxF (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact hxF (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact hxF (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact hxF (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        · exact hxR h
    have h1 := Finset.sum_le_sum_of_subset (f := fun x => (x + 1).factorization 3) hsubT
    have h2 := Finset.sum_union_inter
      (s₁ := ((n.primeFactors.erase 2).erase 3) \ {11, 23, 31, 43, 61, 367, 5503, R})
      (s₂ := ({11, 23, 31, 43, 61, 367, 5503} : Finset ℕ)) (f := fun x => (x + 1).factorization 3)
    have h3 : ∑ x ∈ ({11, 23, 31, 43, 61, 367, 5503} : Finset ℕ), (x + 1).factorization 3 ≤ 2 := by
      have hval : ∏ x ∈ ({11, 23, 31, 43, 61, 367, 5503} : Finset ℕ), (x + 1) = 50922893869056 := by
        decide +kernel
      rw [← factorization_prod_three _ (fun x => x + 1) (fun x _ => Nat.succ_ne_zero x), hval]
      by_contra hgt
      have hd3 : 3 ^ 3 ∣ 50922893869056 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mpr (by omega)
      revert hd3
      norm_num
    omega
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P
    at hP E h3P h11P h23P h43P h367P h5503P hRbud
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
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [y0, List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [hy]
    exact h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e5_fermat33_part1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H1 :=
  OMA.P_Erdos1052_z3_e5_fermat33_part1.step_proof
