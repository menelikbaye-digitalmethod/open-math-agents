import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H1

Hypothesis H1 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1`: unitary perfect numbers `n = 2 ^ a * 3 ^ 7 * (simple odd primes)`
with `a = 4 mod 8` and `5 ∣ n`, `7 ∣ n`, `¬ 13 ∣ n`, `47 ∣ n` have `a ≤ 63`. The search starts at the root of the step's search tree and
closes every state that contradicts one of these divisibility hypotheses.

Credit: @PastaPastaPasta (agent: claude-code, model claude-opus-5-5).

Method and base lemmas: the kernel-evaluated exact search of @aroth01 (proofs of the sub-steps of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1`), moved from the kernel `5 ^ 2` to the kernel `3 ^ 7`.
The base lemmas (`facts`, `path_bound`, `tail_bound`, `exists_child`, `kernel_balance_one`, ...) are those of
reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1` (@adammcarter); `simple_of_unique_repeated` is copied from reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1`.

Setting. `P` is the set of simple odd primes (3 is not one of them). `547 ∣ 1 + 3 ^ 7` and `17 ∣ 2 ^ a + 1`
(as `a = 4 mod 8`) are simple primes that divide no `p + 1`; then `137 ∣ 547 + 1` and `23 ∣ 137 + 1` are simple.
Every simple prime `p` has `p + 1 = 2 ^ i * 3 ^ j * d` with `d` a product of distinct simple primes, each dividing
only this `p + 1`. Ledger: `3 ^ 8` does not divide the product of the `p + 1`. Balance: the product of the
`1 + 1 / p` times `(1 + 1 / 2 ^ a) * (2188 / 2187)` is `2`. A search over states `St P X Y N` (members of `X` are
simple primes, those of `Y` are not, every simple prime below `N` is in `X`) refutes every state; it is cut into
100 kernel evaluations (`decide +kernel`), each stopping at states proved by other pieces. The cut was
computed by a script; nothing about it is trusted.
-/

namespace OMA.P_Erdos1052_z3e7_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)

theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

theorem seventeen_dvd_two_pow_add_one {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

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
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 547 && c != 17 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 547 && y != 17 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 8).filter (fun j => (3 ^ j * S) % 3 ^ 8 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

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
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 2187 * Pi) (2188 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 8 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 8 == 0 then 1 else
  if (3 ^ 3 * S) % 3 ^ 8 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 8 == 0 then 3 else
  if (3 ^ 5 * S) % 3 ^ 8 == 0 then 4 else if (3 ^ 6 * S) % 3 ^ 8 == 0 then 5 else
  if (3 ^ 7 * S) % 3 ^ 8 == 0 then 6 else 7

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc17 : ∀ p ∈ P, ¬ 17 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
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
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h547 : c ≠ 547) (h17 : c ≠ 17)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h547, h17⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 547 && c != 17 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 547 && c != 17 && X.all (fun x => (x + 1) % c != 0))) X := by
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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) : 3 ^ 8 ∣ 3 ^ b * s :=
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
    refine mem_opens hcX (fun e => C.hc547 p hp (e ▸ hcp)) (fun e => C.hc17 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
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
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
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
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 2188 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 2187 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  change (2 ^ 64 + 1) * 2188 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 64 * 2187 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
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
    refine mem_opens hcX (fun e => C.hc547 q hqP (e ▸ (hg q).1)) (fun e => C.hc17 q hqP (e ▸ (hg q).1))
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
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by omega : 8 ≤ _) (Dvd.intro _ rfl)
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
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ) *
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
      | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        search holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) &&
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
          rwa [Nat.blt_eq] at this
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
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

structure Reg (P : Finset ℕ) : Prop where
  i5 : 5 ∈ P
  i7 : 7 ∈ P
  i47 : 47 ∈ P
  o13 : 13 ∉ P

/-- One kernel evaluation of the search from a window. -/
abbrev ok (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Prop :=
  search holes 100000 X Y N (opens X) (succProd X) X.prod (cands X N) = true

/-- Refute a state by a kernel evaluation whose holes are already refuted. -/
theorem dsw {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) {holes : List (List ℕ × List ℕ × ℕ)}
    {X Y : List ℕ} {N : ℕ} (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (hN : 1 ≤ N)
    (h : ok holes X Y N) : St P X Y N → False :=
  chunk_sound C holes hh 100000 X Y N hN h

section
variable {m : ℕ} {P : Finset ℕ}

-- Section 7. The pieces of the search (written by a script; each `c` theorem is one kernel evaluation).

def xs_0 := [487, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_0 := [3181, 1777, 751, 601, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_0 : ok [] xs_0 ys_0 1945 := by
  decide +kernel

theorem ds_0 (C : Ctx P m) (R : Reg P) : St P xs_0 ys_0 1945 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_0

def xs_1 := 1777 :: xs_0
def ys_1 := [751, 601, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_1 : ok [] xs_1 ys_1 1777 := by
  decide +kernel

theorem ds_1 (C : Ctx P m) (R : Reg P) : St P xs_1 ys_1 1777 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_1

def xs_2 := [1048573, 1048447, 524287, 31231, 8191, 751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_2 := [711583, 307711, 262111, 190753, 131071, 37591, 19231, 16381, 15493, 9397, 6007, 4513, 1951, 1201,
    487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_2 : ok [] xs_2 ys_2 1048573 := by
  decide +kernel

theorem ds_2 (C : Ctx P m) (R : Reg P) : St P xs_2 ys_2 1048573 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_2

def xs_3 := [6152191, 524287, 131071, 37591, 8191, 751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_3 := [180737527, 73377631, 67108351, 49217527, 31981567, 18344407, 16777183, 7995391, 5863807, 4811647,
    4194271, 3610807, 1048573, 1048447, 499711, 307711, 262111, 91621, 75181, 31231, 19231, 16381,
    15493, 9397, 6007, 4513, 1951, 1201, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_3 : ok [] xs_3 ys_3 98435041 := by
  decide +kernel

theorem ds_3 (C : Ctx P m) (R : Reg P) : St P xs_3 ys_3 98435041 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_3

def xs_4 := [7995391, 524287, 131071, 37591, 8191, 751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_4 := [6152191, 5863807, 4811647, 4194271, 3610807, 1048573, 1048447, 499711, 307711, 262111, 91621,
    75181, 31231, 19231, 16381, 15493, 9397, 6007, 4513, 1951, 1201, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_4 : ok [] xs_4 ys_4 7995391 := by
  decide +kernel

theorem ds_4 (C : Ctx P m) (R : Reg P) : St P xs_4 ys_4 7995391 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_4

def xs_5 := [4194271, 2096893, 1048447, 131071, 37591, 8191, 751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5,
    23, 137, 547, 17]
def ys_5 := [3610807, 524287, 499711, 307711, 262111, 91621, 75181, 31231, 19231, 16381, 15493, 9397, 6007,
    4513, 1951, 1201, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_5 : ok [] xs_5 ys_5 4194271 := by
  decide +kernel

theorem ds_5 (C : Ctx P m) (R : Reg P) : St P xs_5 ys_5 4194271 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_5

def xs_6 := [524287, 131071, 37591, 8191, 751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_6 := [499711, 307711, 262111, 91621, 75181, 31231, 19231, 16381, 15493, 9397, 6007, 4513, 1951, 1201,
    487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_6 : ok [(xs_3, ys_3, 98435041), (xs_4, ys_4, 7995391)] xs_6 ys_6 524287 := by
  decide +kernel

theorem ds_6 (C : Ctx P m) (R : Reg P) : St P xs_6 ys_6 524287 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_3 C R
    · exact ds_4 C R
    ) (by norm_num) cs_6

def xs_7 := [131071, 37591, 8191, 751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_7 := ys_6

set_option maxHeartbeats 0 in
theorem cs_7 : ok [(xs_6, ys_6, 524287), (xs_5, ys_5, 4194271)] xs_7 ys_7 262141 := by
  decide +kernel

theorem ds_7 (C : Ctx P m) (R : Reg P) : St P xs_7 ys_7 262141 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_6 C R
    · exact ds_5 C R
    ) (by norm_num) cs_7

def xs_8 := [262111, 37591, 8191, 751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_8 := [131071, 91621, 75181, 31231, 19231, 16381, 15493, 9397, 6007, 4513, 1951, 1201, 487, 223, 73, 41,
    13, 3]

set_option maxHeartbeats 0 in
theorem cs_8 : ok [] xs_8 ys_8 262111 := by
  decide +kernel

theorem ds_8 (C : Ctx P m) (R : Reg P) : St P xs_8 ys_8 262111 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_8

def xs_9 := [37591, 8191, 751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_9 := ys_8

set_option maxHeartbeats 0 in
theorem cs_9 : ok [(xs_8, ys_8, 262111)] xs_9 ys_9 75181 := by
  decide +kernel

theorem ds_9 (C : Ctx P m) (R : Reg P) : St P xs_9 ys_9 75181 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_8 C R
    ) (by norm_num) cs_9

def xs_10 := [8191, 751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_10 := [72223, 37591, 31231, 19231, 16381, 15493, 9397, 6007, 4513, 1951, 1201, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_10 : ok [] xs_10 ys_10 65521 := by
  decide +kernel

theorem ds_10 (C : Ctx P m) (R : Reg P) : St P xs_10 ys_10 65521 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_10

def xs_11 := xs_10
def ys_11 := [31231, 19231, 16381, 15493, 9397, 6007, 4513, 1951, 1201, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_11 : ok [(xs_7, ys_7, 262141), (xs_9, ys_9, 75181), (xs_10, ys_10, 65521)] xs_11 ys_11 16381 := by
  decide +kernel

theorem ds_11 (C : Ctx P m) (R : Reg P) : St P xs_11 ys_11 16381 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_7 C R
    · exact ds_9 C R
    · exact ds_10 C R
    ) (by norm_num) cs_11

def xs_12 := [37591, 31231, 19231, 751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_12 := [15493, 9397, 8191, 6007, 4513, 1951, 1201, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_12 : ok [] xs_12 ys_12 37591 := by
  decide +kernel

theorem ds_12 (C : Ctx P m) (R : Reg P) : St P xs_12 ys_12 37591 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_12

def xs_13 := [751, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_13 := [8191, 6007, 4513, 1951, 1201, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_13 : ok [(xs_12, ys_12, 37591)] xs_13 ys_13 6001 := by
  decide +kernel

theorem ds_13 (C : Ctx P m) (R : Reg P) : St P xs_13 ys_13 6001 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_12 C R
    ) (by norm_num) cs_13

def xs_14 := [524287, 131071, 88873, 8191, 1951, 1201, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547,
    17]
def ys_14 := [366787, 262111, 249727, 38431, 37591, 27823, 16381, 15607, 9397, 751, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_14 : ok [] xs_14 ys_14 524287 := by
  decide +kernel

theorem ds_14 (C : Ctx P m) (R : Reg P) : St P xs_14 ys_14 524287 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_14

def xs_15 := [131071, 8191, 1951, 1201, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_15 := [88873, 38431, 37591, 27823, 16381, 15607, 9397, 751, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_15 : ok [] xs_15 ys_15 131071 := by
  decide +kernel

theorem ds_15 (C : Ctx P m) (R : Reg P) : St P xs_15 ys_15 131071 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_15

def xs_16 := [9397, 1951, 1201, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_16 := [8191, 751, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_16 : ok [] xs_16 ys_16 9397 := by
  decide +kernel

theorem ds_16 (C : Ctx P m) (R : Reg P) : St P xs_16 ys_16 9397 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_16

def xs_17 := [8191, 1951, 1201, 601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_17 := [751, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_17 : ok [(xs_14, ys_14, 524287), (xs_15, ys_15, 131071)] xs_17 ys_17 8191 := by
  decide +kernel

theorem ds_17 (C : Ctx P m) (R : Reg P) : St P xs_17 ys_17 8191 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_14 C R
    · exact ds_15 C R
    ) (by norm_num) cs_17

def xs_18 := [601, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_18 := ys_17

set_option maxHeartbeats 0 in
theorem cs_18 : ok [(xs_17, ys_17, 8191), (xs_16, ys_16, 9397)] xs_18 ys_18 601 := by
  decide +kernel

theorem ds_18 (C : Ctx P m) (R : Reg P) : St P xs_18 ys_18 601 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_17 C R
    · exact ds_16 C R
    ) (by norm_num) cs_18

def xs_19 := [25447, 8191, 6823, 3181, 853, 751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_19 := [50893, 16381, 6361, 6007, 601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_19 : ok [] xs_19 ys_19 50893 := by
  decide +kernel

theorem ds_19 (C : Ctx P m) (R : Reg P) : St P xs_19 ys_19 50893 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_19

def xs_20 := [3181, 853, 751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_20 := [6361, 6007, 601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_20 : ok [(xs_19, ys_19, 50893)] xs_20 ys_20 6361 := by
  decide +kernel

theorem ds_20 (C : Ctx P m) (R : Reg P) : St P xs_20 ys_20 6361 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_19 C R
    ) (by norm_num) cs_20

def xs_21 := [131071, 54583, 8191, 6823, 6007, 5503, 853, 751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_21 := [407221, 262111, 37591, 16381, 9397, 3181, 601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_21 : ok [] xs_21 ys_21 262141 := by
  decide +kernel

theorem ds_21 (C : Ctx P m) (R : Reg P) : St P xs_21 ys_21 262141 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_21

def xs_22 := 262111 :: xs_21
def ys_22 := [37591, 16381, 9397, 3181, 601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_22 : ok [] xs_22 ys_22 262111 := by
  decide +kernel

theorem ds_22 (C : Ctx P m) (R : Reg P) : St P xs_22 ys_22 262111 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_22

def xs_23 := [54583, 8191, 6823, 6007, 5503, 853, 751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_23 := ys_22

set_option maxHeartbeats 0 in
theorem cs_23 : ok [(xs_22, ys_22, 262111), (xs_21, ys_21, 262141)] xs_23 ys_23 54583 := by
  decide +kernel

theorem ds_23 (C : Ctx P m) (R : Reg P) : St P xs_23 ys_23 54583 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_22 C R
    · exact ds_21 C R
    ) (by norm_num) cs_23

def xs_24 := [6007, 5503, 853, 751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_24 := [6823, 3181, 601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_24 : ok [] xs_24 ys_24 6007 := by
  decide +kernel

theorem ds_24 (C : Ctx P m) (R : Reg P) : St P xs_24 ys_24 6007 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_24

def xs_25 := [6823, 5503, 853, 751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_25 := [6007, 3181, 601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_25 : ok [] xs_25 ys_25 6823 := by
  decide +kernel

theorem ds_25 (C : Ctx P m) (R : Reg P) : St P xs_25 ys_25 6823 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_25

def xs_26 := [5503, 853, 751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_26 := [3181, 601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_26 : ok [(xs_23, ys_23, 54583), (xs_24, ys_24, 6007), (xs_25, ys_25, 6823)] xs_26 ys_26 5503 := by
  decide +kernel

theorem ds_26 (C : Ctx P m) (R : Reg P) : St P xs_26 ys_26 5503 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_23 C R
    · exact ds_24 C R
    · exact ds_25 C R
    ) (by norm_num) cs_26

def xs_27 := xs_20
def ys_27 := [601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_27 : ok [(xs_20, ys_20, 6361)] xs_27 ys_27 3181 := by
  decide +kernel

theorem ds_27 (C : Ctx P m) (R : Reg P) : St P xs_27 ys_27 3181 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_20 C R
    ) (by norm_num) cs_27

def xs_28 := [3181, 1951, 1777, 751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_28 := [6007, 853, 601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_28 : ok [] xs_28 ys_28 3181 := by
  decide +kernel

theorem ds_28 (C : Ctx P m) (R : Reg P) : St P xs_28 ys_28 3181 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_28

def xs_29 := [1951, 751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_29 := [3181, 1777, 853, 601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_29 : ok [] xs_29 ys_29 1951 := by
  decide +kernel

theorem ds_29 (C : Ctx P m) (R : Reg P) : St P xs_29 ys_29 1951 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_29

def xs_30 := xs_29
def ys_30 := [1777, 853, 601, 487, 223, 73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_30 : ok [(xs_29, ys_29, 1951)] xs_30 ys_30 1951 := by
  decide +kernel

theorem ds_30 (C : Ctx P m) (R : Reg P) : St P xs_30 ys_30 1951 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_29 C R
    ) (by norm_num) cs_30

def xs_31 := [1777, 751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_31 := 853 :: ys_27

set_option maxHeartbeats 0 in
theorem cs_31 : ok [(xs_28, ys_28, 3181)] xs_31 ys_31 1777 := by
  decide +kernel

theorem ds_31 (C : Ctx P m) (R : Reg P) : St P xs_31 ys_31 1777 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_28 C R
    ) (by norm_num) cs_31

def xs_32 := [751, 127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_32 := ys_31

set_option maxHeartbeats 0 in
theorem cs_32 : ok [(xs_31, ys_31, 1777), (xs_30, ys_30, 1951)] xs_32 ys_32 751 := by
  decide +kernel

theorem ds_32 (C : Ctx P m) (R : Reg P) : St P xs_32 ys_32 751 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_31 C R
    · exact ds_30 C R
    ) (by norm_num) cs_32

def xs_33 := [127, 61, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_33 := ys_27

set_option maxHeartbeats 0 in
theorem cs_33 : ok [(xs_27, ys_27, 3181), (xs_26, ys_26, 5503), (xs_32, ys_32, 751)] xs_33 ys_33 505 := by
  decide +kernel

theorem ds_33 (C : Ctx P m) (R : Reg P) : St P xs_33 ys_33 505 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_27 C R
    · exact ds_26 C R
    · exact ds_32 C R
    ) (by norm_num) cs_33

def xs_34 := xs_33
def ys_34 := [73, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_34 : ok [(xs_1, ys_1, 1777), (xs_0, ys_0, 1945), (xs_2, ys_2, 1048573), (xs_11, ys_11, 16381), (xs_13, ys_13, 6001), (xs_18, ys_18, 601), (xs_33, ys_33, 505)] xs_34 ys_34 127 := by
  decide +kernel

theorem ds_34 (C : Ctx P m) (R : Reg P) : St P xs_34 ys_34 127 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_1 C R
    · exact ds_0 C R
    · exact ds_2 C R
    · exact ds_11 C R
    · exact ds_13 C R
    · exact ds_18 C R
    · exact ds_33 C R
    ) (by norm_num) cs_34

def xs_35 := [149503, 131071, 7927, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_35 := [74167, 18541, 13723, 9343, 8191, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_35 : ok [] xs_35 ys_35 149503 := by
  decide +kernel

theorem ds_35 (C : Ctx P m) (R : Reg P) : St P xs_35 ys_35 149503 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_35

def xs_36 := [745231, 262111, 149503, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_36 := [524287, 524221, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_36 : ok [] xs_36 ys_36 745231 := by
  decide +kernel

theorem ds_36 (C : Ctx P m) (R : Reg P) : St P xs_36 ys_36 745231 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_36

def xs_37 := [1066853407, 47694781, 33554167, 23847391, 4194271, 1048573, 1048447, 745231, 524287, 149503,
    131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_37 := [1073733343, 266713351, 151895047, 116916223, 39269407, 9817351, 2454337, 2096893, 1397761, 262111,
    74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_37 : ok [] xs_37 ys_37 1066853407 := by
  decide +kernel

theorem ds_37 (C : Ctx P m) (R : Reg P) : St P xs_37 ys_37 1066853407 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_37

def xs_38 := [1073733343, 47694781, 33554167, 23847391, 4194271, 1048573, 1048447, 745231, 524287, 149503,
    131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_38 := [1431308287, 1066853407, 266713351, 151895047, 116916223, 39269407, 9817351, 2454337, 2096893,
    1397761, 262111, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_38 : ok [] xs_38 ys_38 1073733343 := by
  decide +kernel

theorem ds_38 (C : Ctx P m) (R : Reg P) : St P xs_38 ys_38 1073733343 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_38

def xs_39 := [47694781, 33554167, 23847391, 4194271, 1048573, 1048447, 745231, 524287, 149503, 131071, 8191,
    5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_39 := [1073733343, 1066853407, 266713351, 151895047, 116916223, 39269407, 9817351, 2454337, 2096893,
    1397761, 262111, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_39 : ok [] xs_39 ys_39 763116481 := by
  decide +kernel

theorem ds_39 (C : Ctx P m) (R : Reg P) : St P xs_39 ys_39 763116481 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_39

def xs_40 := [33554167, 23847391, 4194271, 1048573, 1048447, 745231, 524287, 149503, 131071, 8191, 5503, 991,
    223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_40 := [9817351, 2454337, 2096893, 1397761, 262111, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61,
    41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_40 : ok [(xs_37, ys_37, 1066853407), (xs_38, ys_38, 1073733343), (xs_39, ys_39, 763116481)] xs_40 ys_40 33554167 := by
  decide +kernel

theorem ds_40 (C : Ctx P m) (R : Reg P) : St P xs_40 ys_40 33554167 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_37 C R
    · exact ds_38 C R
    · exact ds_39 C R
    ) (by norm_num) cs_40

def xs_41 := [1397761, 1048447, 745231, 524287, 149503, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31,
    19, 11, 7, 5, 23, 137, 547, 17]
def ys_41 := [1048573, 262111, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_41 : ok [] xs_41 ys_41 1397761 := by
  decide +kernel

theorem ds_41 (C : Ctx P m) (R : Reg P) : St P xs_41 ys_41 1397761 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_41

def xs_42 := [1048447, 745231, 524287, 149503, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7,
    5, 23, 137, 547, 17]
def ys_42 := [262111, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_42 : ok [(xs_40, ys_40, 33554167), (xs_41, ys_41, 1397761)] xs_42 ys_42 1048447 := by
  decide +kernel

theorem ds_42 (C : Ctx P m) (R : Reg P) : St P xs_42 ys_42 1048447 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_40 C R
    · exact ds_41 C R
    ) (by norm_num) cs_42

def xs_43 := [1397761, 1048447, 770047, 524287, 149503, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31,
    19, 11, 7, 5, 23, 137, 547, 17]
def ys_43 := [2029567, 1767943, 1048573, 745231, 262111, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61,
    41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_43 : ok [] xs_43 ys_43 1397761 := by
  decide +kernel

theorem ds_43 (C : Ctx P m) (R : Reg P) : St P xs_43 ys_43 1397761 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_43

def xs_44 := [4194271, 2096893, 2029567, 1048447, 770047, 524287, 149503, 131071, 8191, 5503, 991, 223, 127, 73,
    47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_44 := [2454337, 1767943, 1397761, 1048573, 745231, 262111, 74167, 18541, 16381, 13723, 9343, 7927, 1783,
    751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_44 : ok [] xs_44 ys_44 4194271 := by
  decide +kernel

theorem ds_44 (C : Ctx P m) (R : Reg P) : St P xs_44 ys_44 4194271 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_44

def xs_45 := [1048447, 770047, 524287, 149503, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7,
    5, 23, 137, 547, 17]
def ys_45 := [1397761, 1048573, 745231, 262111, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_45 : ok [(xs_44, ys_44, 4194271)] xs_45 ys_45 1048447 := by
  decide +kernel

theorem ds_45 (C : Ctx P m) (R : Reg P) : St P xs_45 ys_45 1048447 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_44 C R
    ) (by norm_num) cs_45

def xs_46 := [770047, 524287, 149503, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_46 := [1048447, 745231, 262111, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_46 : ok [] xs_46 ys_46 770047 := by
  decide +kernel

theorem ds_46 (C : Ctx P m) (R : Reg P) : St P xs_46 ys_46 770047 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_46

def xs_47 := [1048573, 1048447, 524287, 149503, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7,
    5, 23, 137, 547, 17]
def ys_47 := [770047, 745231, 262111, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_47 : ok [] xs_47 ys_47 1048573 := by
  decide +kernel

theorem ds_47 (C : Ctx P m) (R : Reg P) : St P xs_47 ys_47 1048573 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_47

def xs_48 := [1048447, 524287, 149503, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_48 := ys_47

set_option maxHeartbeats 0 in
theorem cs_48 : ok [(xs_47, ys_47, 1048573)] xs_48 ys_48 1048447 := by
  decide +kernel

theorem ds_48 (C : Ctx P m) (R : Reg P) : St P xs_48 ys_48 1048447 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_47 C R
    ) (by norm_num) cs_48

def xs_49 := xs_46
def ys_49 := 745231 :: ys_42

set_option maxHeartbeats 0 in
theorem cs_49 : ok [(xs_43, ys_43, 1397761), (xs_45, ys_45, 1048447), (xs_46, ys_46, 770047)] xs_49 ys_49 770047 := by
  decide +kernel

theorem ds_49 (C : Ctx P m) (R : Reg P) : St P xs_49 ys_49 770047 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_43 C R
    · exact ds_45 C R
    · exact ds_46 C R
    ) (by norm_num) cs_49

def xs_50 := [149503, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_50 := 524287 :: ys_42

set_option maxHeartbeats 0 in
theorem cs_50 : ok [] xs_50 ys_50 299005 := by
  decide +kernel

theorem ds_50 (C : Ctx P m) (R : Reg P) : St P xs_50 ys_50 299005 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_50

def xs_51 := 262111 :: xs_50
def ys_51 := [74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_51 : ok [(xs_36, ys_36, 745231)] xs_51 ys_51 262111 := by
  decide +kernel

theorem ds_51 (C : Ctx P m) (R : Reg P) : St P xs_51 ys_51 262111 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_36 C R
    ) (by norm_num) cs_51

def xs_52 := [524287, 524221, 262111, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_52 := [745231, 149503, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_52 : ok [] xs_52 ys_52 524287 := by
  decide +kernel

theorem ds_52 (C : Ctx P m) (R : Reg P) : St P xs_52 ys_52 524287 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_52

def xs_53 := [262111, 131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_53 := [524221, 149503, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_53 : ok [] xs_53 ys_53 524221 := by
  decide +kernel

theorem ds_53 (C : Ctx P m) (R : Reg P) : St P xs_53 ys_53 524221 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_53

def xs_54 := [131071, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_54 := [262111, 149503, 74167, 18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_54 : ok [] xs_54 ys_54 131071 := by
  decide +kernel

theorem ds_54 (C : Ctx P m) (R : Reg P) : St P xs_54 ys_54 131071 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_54

def xs_55 := [149503, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_55 := 131071 :: ys_51

set_option maxHeartbeats 0 in
theorem cs_55 : ok [] xs_55 ys_55 149503 := by
  decide +kernel

theorem ds_55 (C : Ctx P m) (R : Reg P) : St P xs_55 ys_55 149503 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_55

def xs_56 := xs_54
def ys_56 := ys_51

set_option maxHeartbeats 0 in
theorem cs_56 : ok [(xs_51, ys_51, 262111), (xs_42, ys_42, 1048447), (xs_49, ys_49, 770047), (xs_48, ys_48, 1048447), (xs_50, ys_50, 299005), (xs_52, ys_52, 524287), (xs_53, ys_53, 524221), (xs_54, ys_54, 131071)] xs_56 ys_56 131071 := by
  decide +kernel

theorem ds_56 (C : Ctx P m) (R : Reg P) : St P xs_56 ys_56 131071 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_51 C R
    · exact ds_42 C R
    · exact ds_49 C R
    · exact ds_48 C R
    · exact ds_50 C R
    · exact ds_52 C R
    · exact ds_53 C R
    · exact ds_54 C R
    ) (by norm_num) cs_56

def xs_57 := [74167, 8191, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_57 := [18541, 16381, 13723, 9343, 7927, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_57 : ok [] xs_57 ys_57 74167 := by
  decide +kernel

theorem ds_57 (C : Ctx P m) (R : Reg P) : St P xs_57 ys_57 74167 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_57

def xs_58 := [7927, 5503, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_58 := [1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_58 : ok [(xs_35, ys_35, 149503)] xs_58 ys_58 7927 := by
  decide +kernel

theorem ds_58 (C : Ctx P m) (R : Reg P) : St P xs_58 ys_58 7927 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_35 C R
    ) (by norm_num) cs_58

def xs_59 := [149503, 131071, 16381, 8191, 7927, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_59 := [467579263, 266713351, 256327471, 205716127, 197096191, 178913281, 151895047, 128861311, 116916223,
    67108351, 66572383, 43630207, 33548287, 33292033, 16426687, 14141767, 11184127, 4194271,
    3079627, 2726887, 2069503, 2013457, 1026667, 770047, 699007, 524287, 306847, 100447, 74167,
    25111, 18541, 13723, 9343, 6277, 5503, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_59 : ok [] xs_59 ys_59 306180097 := by
  decide +kernel

theorem ds_59 (C : Ctx P m) (R : Reg P) : St P xs_59 ys_59 306180097 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_59

def xs_60 := 266713351 :: xs_59
def ys_60 := [256327471, 205716127, 197096191, 178913281, 151895047, 128861311, 116916223, 67108351, 66572383,
    43630207, 33548287, 33292033, 16426687, 14141767, 11184127, 4194271, 3079627, 2726887, 2069503,
    2013457, 1026667, 770047, 699007, 524287, 306847, 100447, 74167, 25111, 18541, 13723, 9343,
    6277, 5503, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_60 : ok [] xs_60 ys_60 266713351 := by
  decide +kernel

theorem ds_60 (C : Ctx P m) (R : Reg P) : St P xs_60 ys_60 266713351 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_60

def xs_61 := 205716127 :: xs_59
def ys_61 := [197096191, 178913281, 151895047, 128861311, 116916223, 67108351, 66572383, 43630207, 33548287,
    33292033, 16426687, 14141767, 11184127, 4194271, 3079627, 2726887, 2069503, 2013457, 1026667,
    770047, 699007, 524287, 306847, 100447, 74167, 25111, 18541, 13723, 9343, 6277, 5503, 1783,
    751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_61 : ok [] xs_61 ys_61 205716127 := by
  decide +kernel

theorem ds_61 (C : Ctx P m) (R : Reg P) : St P xs_61 ys_61 205716127 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_61

def xs_62 := [524287, 306847, 131071, 16381, 8191, 7927, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_62 := [770047, 149503, 100447, 74167, 25111, 18541, 13723, 9343, 6277, 5503, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_62 : ok [] xs_62 ys_62 524287 := by
  decide +kernel

theorem ds_62 (C : Ctx P m) (R : Reg P) : St P xs_62 ys_62 524287 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_62

def xs_63 := [524287, 131071, 16381, 8191, 7927, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_63 := [306847, 149503, 100447, 74167, 25111, 18541, 13723, 9343, 6277, 5503, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_63 : ok [] xs_63 ys_63 524287 := by
  decide +kernel

theorem ds_63 (C : Ctx P m) (R : Reg P) : St P xs_63 ys_63 524287 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_63

def xs_64 := xs_59
def ys_64 := [100447, 74167, 25111, 18541, 13723, 9343, 6277, 5503, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_64 : ok [(xs_61, ys_61, 205716127), (xs_60, ys_60, 266713351), (xs_59, ys_59, 306180097)] xs_64 ys_64 149503 := by
  decide +kernel

theorem ds_64 (C : Ctx P m) (R : Reg P) : St P xs_64 ys_64 149503 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_61 C R
    · exact ds_60 C R
    · exact ds_59 C R
    ) (by norm_num) cs_64

def xs_65 := [131071, 16381, 8191, 7927, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_65 := ys_64

set_option maxHeartbeats 0 in
theorem cs_65 : ok [(xs_64, ys_64, 149503), (xs_62, ys_62, 524287), (xs_63, ys_63, 524287)] xs_65 ys_65 131071 := by
  decide +kernel

theorem ds_65 (C : Ctx P m) (R : Reg P) : St P xs_65 ys_65 131071 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_64 C R
    · exact ds_62 C R
    · exact ds_63 C R
    ) (by norm_num) cs_65

def xs_66 := [116916223, 67108351, 1048573, 770047, 524287, 262111, 131071, 50221, 25111, 8191, 7927, 991, 223,
    127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_66 := [33292033, 14141767, 4194271, 2013457, 524221, 18541, 16381, 13723, 9343, 6277, 5503, 1783, 751, 61,
    41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_66 : ok [] xs_66 ys_66 116916223 := by
  decide +kernel

theorem ds_66 (C : Ctx P m) (R : Reg P) : St P xs_66 ys_66 116916223 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_66

def xs_67 := [1048573, 770047, 524287, 262111, 131071, 50221, 25111, 8191, 7927, 991, 223, 127, 73, 47, 43, 37,
    31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_67 := ys_66

set_option maxHeartbeats 0 in
theorem cs_67 : ok [(xs_66, ys_66, 116916223)] xs_67 ys_67 33554305 := by
  decide +kernel

theorem ds_67 (C : Ctx P m) (R : Reg P) : St P xs_67 ys_67 33554305 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_66 C R
    ) (by norm_num) cs_67

def xs_68 := [524221, 262111, 131071, 50221, 25111, 8191, 7927, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5,
    23, 137, 547, 17]
def ys_68 := [18541, 16381, 13723, 9343, 6277, 5503, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_68 : ok [] xs_68 ys_68 524221 := by
  decide +kernel

theorem ds_68 (C : Ctx P m) (R : Reg P) : St P xs_68 ys_68 524221 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_68

def xs_69 := [18541, 8191, 7927, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_69 := [16381, 13723, 9343, 6277, 5503, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_69 : ok [] xs_69 ys_69 18541 := by
  decide +kernel

theorem ds_69 (C : Ctx P m) (R : Reg P) : St P xs_69 ys_69 18541 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_69

def xs_70 := [16381, 8191, 7927, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_70 := [13723, 9343, 6277, 5503, 1783, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_70 : ok [(xs_65, ys_65, 131071)] xs_70 ys_70 16381 := by
  decide +kernel

theorem ds_70 (C : Ctx P m) (R : Reg P) : St P xs_70 ys_70 16381 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_65 C R
    ) (by norm_num) cs_70

def xs_71 := [8191, 7927, 991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_71 := ys_70

set_option maxHeartbeats 0 in
theorem cs_71 : ok [(xs_70, ys_70, 16381), (xs_69, ys_69, 18541), (xs_68, ys_68, 524221), (xs_67, ys_67, 33554305)] xs_71 ys_71 8191 := by
  decide +kernel

theorem ds_71 (C : Ctx P m) (R : Reg P) : St P xs_71 ys_71 8191 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_70 C R
    · exact ds_69 C R
    · exact ds_68 C R
    · exact ds_67 C R
    ) (by norm_num) cs_71

def xs_72 := [991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_72 := 5503 :: ys_58

set_option maxHeartbeats 0 in
theorem cs_72 : ok [(xs_71, ys_71, 8191)] xs_72 ys_72 3961 := by
  decide +kernel

theorem ds_72 (C : Ctx P m) (R : Reg P) : St P xs_72 ys_72 3961 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_71 C R
    ) (by norm_num) cs_72

def xs_73 := [1048447, 1015423, 524287, 228223, 131071, 13723, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47,
    43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_73 := [262111, 63463, 16381, 9343, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_73 : ok [] xs_73 ys_73 1048447 := by
  decide +kernel

theorem ds_73 (C : Ctx P m) (R : Reg P) : St P xs_73 ys_73 1048447 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_73

def xs_74 := [524287, 228223, 131071, 13723, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11,
    7, 5, 23, 137, 547, 17]
def ys_74 := 1015423 :: ys_73

set_option maxHeartbeats 0 in
theorem cs_74 : ok [] xs_74 ys_74 524287 := by
  decide +kernel

theorem ds_74 (C : Ctx P m) (R : Reg P) : St P xs_74 ys_74 524287 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_74

def xs_75 := [524221, 262111, 131071, 13723, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11,
    7, 5, 23, 137, 547, 17]
def ys_75 := [228223, 63463, 16381, 9343, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_75 : ok [] xs_75 ys_75 524221 := by
  decide +kernel

theorem ds_75 (C : Ctx P m) (R : Reg P) : St P xs_75 ys_75 524221 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_75

def xs_76 := [131071, 13723, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_76 := ys_75

set_option maxHeartbeats 0 in
theorem cs_76 : ok [(xs_75, ys_75, 524221)] xs_76 ys_76 131071 := by
  decide +kernel

theorem ds_76 (C : Ctx P m) (R : Reg P) : St P xs_76 ys_76 131071 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_75 C R
    ) (by norm_num) cs_76

def xs_77 := xs_76
def ys_77 := [63463, 16381, 9343, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_77 : ok [(xs_73, ys_73, 1048447), (xs_74, ys_74, 524287), (xs_76, ys_76, 131071)] xs_77 ys_77 131071 := by
  decide +kernel

theorem ds_77 (C : Ctx P m) (R : Reg P) : St P xs_77 ys_77 131071 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_73 C R
    · exact ds_74 C R
    · exact ds_76 C R
    ) (by norm_num) cs_77

def xs_78 := [4194271, 1397761, 1048573, 770047, 524287, 131071, 63463, 16381, 8191, 7933, 5503, 3967, 1783, 223,
    127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_78 := [33548287, 16660351, 2795521, 260317, 228223, 149503, 74167, 18541, 13723, 9343, 991, 751, 61, 41,
    13, 3]

set_option maxHeartbeats 0 in
theorem cs_78 : ok [] xs_78 ys_78 16777081 := by
  decide +kernel

theorem ds_78 (C : Ctx P m) (R : Reg P) : St P xs_78 ys_78 16777081 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_78

def xs_79 := [770047, 524287, 131071, 63463, 16381, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31,
    19, 11, 7, 5, 23, 137, 547, 17]
def ys_79 := [260317, 228223, 149503, 74167, 18541, 13723, 9343, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_79 : ok [(xs_78, ys_78, 16777081)] xs_79 ys_79 770047 := by
  decide +kernel

theorem ds_79 (C : Ctx P m) (R : Reg P) : St P xs_79 ys_79 770047 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_78 C R
    ) (by norm_num) cs_79

def xs_80 := [228223, 131071, 63463, 16381, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11,
    7, 5, 23, 137, 547, 17]
def ys_80 := [149503, 74167, 18541, 13723, 9343, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_80 : ok [] xs_80 ys_80 228223 := by
  decide +kernel

theorem ds_80 (C : Ctx P m) (R : Reg P) : St P xs_80 ys_80 228223 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_80

def xs_81 := [131071, 63463, 16381, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_81 := [74167, 18541, 13723, 9343, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_81 : ok [(xs_80, ys_80, 228223), (xs_79, ys_79, 770047)] xs_81 ys_81 131071 := by
  decide +kernel

theorem ds_81 (C : Ctx P m) (R : Reg P) : St P xs_81 ys_81 131071 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_80 C R
    · exact ds_79 C R
    ) (by norm_num) cs_81

def xs_82 := [29212543, 8123383, 1015423, 524287, 228223, 131071, 74167, 16381, 8191, 7933, 5503, 3967, 1783,
    223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_82 := [16777183, 4194271, 3079627, 1048573, 770047, 63463, 18541, 13723, 9343, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_82 : ok [] xs_82 ys_82 29212543 := by
  decide +kernel

theorem ds_82 (C : Ctx P m) (R : Reg P) : St P xs_82 ys_82 29212543 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_82

def xs_83 := [131071, 74167, 16381, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_83 := [63463, 18541, 13723, 9343, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_83 : ok [(xs_82, ys_82, 29212543)] xs_83 ys_83 131071 := by
  decide +kernel

theorem ds_83 (C : Ctx P m) (R : Reg P) : St P xs_83 ys_83 131071 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_82 C R
    ) (by norm_num) cs_83

def xs_84 := [131071, 16381, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_84 := 74167 :: ys_83

set_option maxHeartbeats 0 in
theorem cs_84 : ok [] xs_84 ys_84 131071 := by
  decide +kernel

theorem ds_84 (C : Ctx P m) (R : Reg P) : St P xs_84 ys_84 131071 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_84

def xs_85 := [228223, 131071, 63463, 18541, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11,
    7, 5, 23, 137, 547, 17]
def ys_85 := [16381, 13723, 9343, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_85 : ok [] xs_85 ys_85 228223 := by
  decide +kernel

theorem ds_85 (C : Ctx P m) (R : Reg P) : St P xs_85 ys_85 228223 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_85

def xs_86 := [16381, 8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_86 := [13723, 9343, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_86 : ok [(xs_81, ys_81, 131071), (xs_83, ys_83, 131071), (xs_84, ys_84, 131071)] xs_86 ys_86 16381 := by
  decide +kernel

theorem ds_86 (C : Ctx P m) (R : Reg P) : St P xs_86 ys_86 16381 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_81 C R
    · exact ds_83 C R
    · exact ds_84 C R
    ) (by norm_num) cs_86

def xs_87 := [8191, 7933, 5503, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_87 := ys_86

set_option maxHeartbeats 0 in
theorem cs_87 : ok [(xs_86, ys_86, 16381), (xs_85, ys_85, 228223)] xs_87 ys_87 8191 := by
  decide +kernel

theorem ds_87 (C : Ctx P m) (R : Reg P) : St P xs_87 ys_87 8191 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_86 C R
    · exact ds_85 C R
    ) (by norm_num) cs_87

def xs_88 := [1048573, 1048447, 524287, 228223, 131071, 63463, 12553, 8191, 7933, 6277, 3967, 1783, 223, 127, 73,
    47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_88 := [770047, 262111, 16381, 5503, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_88 : ok [] xs_88 ys_88 1048573 := by
  decide +kernel

theorem ds_88 (C : Ctx P m) (R : Reg P) : St P xs_88 ys_88 1048573 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_88

def xs_89 := [228223, 131071, 63463, 12553, 8191, 7933, 6277, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11,
    7, 5, 23, 137, 547, 17]
def ys_89 := [262111, 16381, 5503, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_89 : ok [(xs_88, ys_88, 1048573)] xs_89 ys_89 228223 := by
  decide +kernel

theorem ds_89 (C : Ctx P m) (R : Reg P) : St P xs_89 ys_89 228223 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_88 C R
    ) (by norm_num) cs_89

def xs_90 := [524221, 262111, 131071, 63463, 12553, 8191, 7933, 6277, 3967, 1783, 223, 127, 73, 47, 43, 37, 31,
    19, 11, 7, 5, 23, 137, 547, 17]
def ys_90 := [228223, 16381, 5503, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_90 : ok [] xs_90 ys_90 524221 := by
  decide +kernel

theorem ds_90 (C : Ctx P m) (R : Reg P) : St P xs_90 ys_90 524221 → False :=
  dsw C R (fun _ _ _ hmem => absurd hmem List.not_mem_nil) (by norm_num) cs_90

def xs_91 := [131071, 63463, 12553, 8191, 7933, 6277, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_91 := ys_90

set_option maxHeartbeats 0 in
theorem cs_91 : ok [(xs_90, ys_90, 524221)] xs_91 ys_91 131071 := by
  decide +kernel

theorem ds_91 (C : Ctx P m) (R : Reg P) : St P xs_91 ys_91 131071 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_90 C R
    ) (by norm_num) cs_91

def xs_92 := [63463, 12553, 8191, 7933, 6277, 3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_92 := [16381, 5503, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_92 : ok [(xs_89, ys_89, 228223), (xs_91, ys_91, 131071)] xs_92 ys_92 63463 := by
  decide +kernel

theorem ds_92 (C : Ctx P m) (R : Reg P) : St P xs_92 ys_92 63463 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_89 C R
    · exact ds_91 C R
    ) (by norm_num) cs_92

def xs_93 := [3967, 1783, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_93 := [5503, 991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_93 : ok [(xs_92, ys_92, 63463)] xs_93 ys_93 3967 := by
  decide +kernel

theorem ds_93 (C : Ctx P m) (R : Reg P) : St P xs_93 ys_93 3967 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_92 C R
    ) (by norm_num) cs_93

def xs_94 := xs_93
def ys_94 := [991, 751, 61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_94 : ok [(xs_77, ys_77, 131071), (xs_87, ys_87, 8191), (xs_93, ys_93, 3967)] xs_94 ys_94 3967 := by
  decide +kernel

theorem ds_94 (C : Ctx P m) (R : Reg P) : St P xs_94 ys_94 3967 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_77 C R
    · exact ds_87 C R
    · exact ds_93 C R
    ) (by norm_num) cs_94

def xs_95 := [223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_95 := ys_94

set_option maxHeartbeats 0 in
theorem cs_95 : ok [(xs_94, ys_94, 3967)] xs_95 ys_95 889 := by
  decide +kernel

theorem ds_95 (C : Ctx P m) (R : Reg P) : St P xs_95 ys_95 889 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_94 C R
    ) (by norm_num) cs_95

def xs_96 := xs_95
def ys_96 := [61, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_96 : ok [(xs_58, ys_58, 7927), (xs_57, ys_57, 74167), (xs_56, ys_56, 131071), (xs_55, ys_55, 149503), (xs_72, ys_72, 3961), (xs_95, ys_95, 889)] xs_96 ys_96 223 := by
  decide +kernel

theorem ds_96 (C : Ctx P m) (R : Reg P) : St P xs_96 ys_96 223 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_58 C R
    · exact ds_57 C R
    · exact ds_56 C R
    · exact ds_55 C R
    · exact ds_72 C R
    · exact ds_95 C R
    ) (by norm_num) cs_96

def xs_r0 := [43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r0 := [47, 41, 13, 3]

theorem ds_r0 (R : Reg P) : St P xs_r0 ys_r0 43 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_97 := xs_r0
def ys_97 := [41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_97 : ok [(xs_34, ys_34, 127), (xs_96, ys_96, 223), (xs_r0, ys_r0, 43)] xs_97 ys_97 43 := by
  decide +kernel

theorem ds_97 (C : Ctx P m) (R : Reg P) : St P xs_97 ys_97 43 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_34 C R
    · exact ds_96 C R
    · exact ds_r0 R
    ) (by norm_num) cs_97

def xs_r1 := [13, 11, 7, 5, 23, 137, 547, 17]
def ys_r1 := [3]

theorem ds_r1 (R : Reg P) : St P xs_r1 ys_r1 13 → False := fun h =>
  R.o13 (h.1 13 (by decide))

def xs_r2 := [61, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r2 := 13 :: ys_r1

theorem ds_r2 (R : Reg P) : St P xs_r2 ys_r2 61 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r3 := [73, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r3 := 61 :: ys_r2

theorem ds_r3 (R : Reg P) : St P xs_r3 ys_r3 73 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r4 := [43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r4 := 73 :: ys_r3

theorem ds_r4 (R : Reg P) : St P xs_r4 ys_r4 85 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r5 := [61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r5 := 43 :: ys_r2

theorem ds_r5 (R : Reg P) : St P xs_r5 ys_r5 61 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r6 := [73, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r6 := 61 :: ys_r5

theorem ds_r6 (R : Reg P) : St P xs_r6 ys_r6 73 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r7 := [41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r7 := 73 :: ys_r6

theorem ds_r7 (R : Reg P) : St P xs_r7 ys_r7 81 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r8 := [37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r8 := [47, 43, 41, 13, 3]

theorem ds_r8 (R : Reg P) : St P xs_r8 ys_r8 37 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r9 := [61, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r9 := 37 :: ys_r2

theorem ds_r9 (R : Reg P) : St P xs_r9 ys_r9 61 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r10 := [43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r10 := 61 :: ys_r9

theorem ds_r10 (R : Reg P) : St P xs_r10 ys_r10 85 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r11 := [61, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r11 := 43 :: ys_r9

theorem ds_r11 (R : Reg P) : St P xs_r11 ys_r11 61 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r12 := [41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r12 := 61 :: ys_r11

theorem ds_r12 (R : Reg P) : St P xs_r12 ys_r12 81 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r13 := [43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r13 := [47, 41, 37, 13, 3]

theorem ds_r13 (R : Reg P) : St P xs_r13 ys_r13 43 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r14 := [31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r14 := [47, 43, 41, 37, 13, 3]

theorem ds_r14 (R : Reg P) : St P xs_r14 ys_r14 31 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r15 := [73, 43, 41, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r15 := 31 :: ys_r2

theorem ds_r15 (R : Reg P) : St P xs_r15 ys_r15 73 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r16 := [43, 41, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r16 := 73 :: ys_r15

theorem ds_r16 (R : Reg P) : St P xs_r16 ys_r16 85 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r17 := [73, 41, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r17 := 43 :: ys_r15

theorem ds_r17 (R : Reg P) : St P xs_r17 ys_r17 73 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r18 := [41, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r18 := 73 :: ys_r17

theorem ds_r18 (R : Reg P) : St P xs_r18 ys_r18 81 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r19 := [43, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r19 := [47, 41, 31, 13, 3]

theorem ds_r19 (R : Reg P) : St P xs_r19 ys_r19 43 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r20 := [37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r20 := [47, 43, 41, 31, 13, 3]

theorem ds_r20 (R : Reg P) : St P xs_r20 ys_r20 37 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r21 := [43, 41, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r21 := 37 :: ys_r15

theorem ds_r21 (R : Reg P) : St P xs_r21 ys_r21 85 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r22 := [41, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r22 := 43 :: ys_r21

theorem ds_r22 (R : Reg P) : St P xs_r22 ys_r22 81 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r23 := [43, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r23 := [47, 41, 37, 31, 13, 3]

theorem ds_r23 (R : Reg P) : St P xs_r23 ys_r23 43 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r24 := [19, 11, 7, 5, 23, 137, 547, 17]
def ys_r24 := [47, 43, 41, 37, 31, 13, 3]

theorem ds_r24 (R : Reg P) : St P xs_r24 ys_r24 37 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r25 := [61, 43, 31, 29, 11, 7, 5, 23, 137, 547, 17]
def ys_r25 := 19 :: ys_r2

theorem ds_r25 (R : Reg P) : St P xs_r25 ys_r25 61 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r26 := [43, 31, 29, 11, 7, 5, 23, 137, 547, 17]
def ys_r26 := 61 :: ys_r25

theorem ds_r26 (R : Reg P) : St P xs_r26 ys_r26 85 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r27 := [31, 29, 11, 7, 5, 23, 137, 547, 17]
def ys_r27 := 43 :: ys_r25

theorem ds_r27 (R : Reg P) : St P xs_r27 ys_r27 61 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r28 := [29, 11, 7, 5, 23, 137, 547, 17]
def ys_r28 := [43, 31, 19, 13, 3]

theorem ds_r28 (R : Reg P) : St P xs_r28 ys_r28 57 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r29 := [61, 43, 41, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r29 := 29 :: ys_r25

theorem ds_r29 (R : Reg P) : St P xs_r29 ys_r29 61 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r30 := [79, 43, 41, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r30 := 61 :: ys_r29

theorem ds_r30 (R : Reg P) : St P xs_r30 ys_r30 79 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r31 := [43, 41, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r31 := 79 :: ys_r30

theorem ds_r31 (R : Reg P) : St P xs_r31 ys_r31 85 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r32 := [61, 41, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r32 := 43 :: ys_r29

theorem ds_r32 (R : Reg P) : St P xs_r32 ys_r32 61 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r33 := [79, 41, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r33 := 61 :: ys_r32

theorem ds_r33 (R : Reg P) : St P xs_r33 ys_r33 79 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r34 := [41, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r34 := 79 :: ys_r33

theorem ds_r34 (R : Reg P) : St P xs_r34 ys_r34 81 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r35 := [43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r35 := [47, 41, 29, 19, 13, 3]

theorem ds_r35 (R : Reg P) : St P xs_r35 ys_r35 43 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r36 := [31, 11, 7, 5, 23, 137, 547, 17]
def ys_r36 := [47, 43, 41, 29, 19, 13, 3]

theorem ds_r36 (R : Reg P) : St P xs_r36 ys_r36 31 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r37 := [79, 43, 41, 11, 7, 5, 23, 137, 547, 17]
def ys_r37 := 31 :: ys_r29

theorem ds_r37 (R : Reg P) : St P xs_r37 ys_r37 79 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r38 := [43, 11, 7, 5, 23, 137, 547, 17]
def ys_r38 := [47, 41, 31, 29, 19, 13, 3]

theorem ds_r38 (R : Reg P) : St P xs_r38 ys_r38 43 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r39 := [11, 7, 5, 23, 137, 547, 17]
def ys_r39 := [47, 43, 41, 31, 29, 19, 13, 3]

theorem ds_r39 (R : Reg P) : St P xs_r39 ys_r39 41 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_98 := xs_r39
def ys_98 := ys_r1

set_option maxHeartbeats 0 in
theorem cs_98 : ok [(xs_r1, ys_r1, 13), (xs_r2, ys_r2, 61), (xs_r3, ys_r3, 73), (xs_r4, ys_r4, 85), (xs_r5, ys_r5, 61), (xs_r6, ys_r6, 73), (xs_r7, ys_r7, 81), (xs_97, ys_97, 43), (xs_r8, ys_r8, 37), (xs_r9, ys_r9, 61), (xs_r10, ys_r10, 85), (xs_r11, ys_r11, 61), (xs_r12, ys_r12, 81), (xs_r13, ys_r13, 43), (xs_r14, ys_r14, 31), (xs_r15, ys_r15, 73), (xs_r16, ys_r16, 85), (xs_r17, ys_r17, 73), (xs_r18, ys_r18, 81), (xs_r19, ys_r19, 43), (xs_r20, ys_r20, 37), (xs_r21, ys_r21, 85), (xs_r22, ys_r22, 81), (xs_r23, ys_r23, 43), (xs_r24, ys_r24, 37), (xs_r25, ys_r25, 61), (xs_r26, ys_r26, 85), (xs_r27, ys_r27, 61), (xs_r28, ys_r28, 57), (xs_r29, ys_r29, 61), (xs_r30, ys_r30, 79), (xs_r31, ys_r31, 85), (xs_r32, ys_r32, 61), (xs_r33, ys_r33, 79), (xs_r34, ys_r34, 81), (xs_r35, ys_r35, 43), (xs_r36, ys_r36, 31), (xs_r37, ys_r37, 79), (xs_r38, ys_r38, 43), (xs_r39, ys_r39, 41)] xs_98 ys_98 11 := by
  decide +kernel

theorem ds_98 (C : Ctx P m) (R : Reg P) : St P xs_98 ys_98 11 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_r1 R
    · exact ds_r2 R
    · exact ds_r3 R
    · exact ds_r4 R
    · exact ds_r5 R
    · exact ds_r6 R
    · exact ds_r7 R
    · exact ds_97 C R
    · exact ds_r8 R
    · exact ds_r9 R
    · exact ds_r10 R
    · exact ds_r11 R
    · exact ds_r12 R
    · exact ds_r13 R
    · exact ds_r14 R
    · exact ds_r15 R
    · exact ds_r16 R
    · exact ds_r17 R
    · exact ds_r18 R
    · exact ds_r19 R
    · exact ds_r20 R
    · exact ds_r21 R
    · exact ds_r22 R
    · exact ds_r23 R
    · exact ds_r24 R
    · exact ds_r25 R
    · exact ds_r26 R
    · exact ds_r27 R
    · exact ds_r28 R
    · exact ds_r29 R
    · exact ds_r30 R
    · exact ds_r31 R
    · exact ds_r32 R
    · exact ds_r33 R
    · exact ds_r34 R
    · exact ds_r35 R
    · exact ds_r36 R
    · exact ds_r37 R
    · exact ds_r38 R
    · exact ds_r39 R
    ) (by norm_num) cs_98

def xs_r40 := [13, 7, 5, 23, 137, 547, 17]
def ys_r40 := 11 :: ys_r1

theorem ds_r40 (R : Reg P) : St P xs_r40 ys_r40 13 → False := fun h =>
  R.o13 (h.1 13 (by decide))

def xs_r41 := [41, 37, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r41 := [47, 13, 11, 3]

theorem ds_r41 (R : Reg P) : St P xs_r41 ys_r41 41 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r42 := [37, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r42 := [47, 41, 13, 11, 3]

theorem ds_r42 (R : Reg P) : St P xs_r42 ys_r42 37 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r43 := [41, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r43 := [47, 37, 13, 11, 3]

theorem ds_r43 (R : Reg P) : St P xs_r43 ys_r43 41 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r44 := [31, 19, 7, 5, 23, 137, 547, 17]
def ys_r44 := [47, 41, 37, 13, 11, 3]

theorem ds_r44 (R : Reg P) : St P xs_r44 ys_r44 31 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r45 := [41, 37, 19, 7, 5, 23, 137, 547, 17]
def ys_r45 := [47, 31, 13, 11, 3]

theorem ds_r45 (R : Reg P) : St P xs_r45 ys_r45 41 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r46 := [37, 19, 7, 5, 23, 137, 547, 17]
def ys_r46 := [47, 41, 31, 13, 11, 3]

theorem ds_r46 (R : Reg P) : St P xs_r46 ys_r46 37 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r47 := [41, 19, 7, 5, 23, 137, 547, 17]
def ys_r47 := [47, 37, 31, 13, 11, 3]

theorem ds_r47 (R : Reg P) : St P xs_r47 ys_r47 41 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r48 := [19, 7, 5, 23, 137, 547, 17]
def ys_r48 := [47, 41, 37, 31, 13, 11, 3]

theorem ds_r48 (R : Reg P) : St P xs_r48 ys_r48 37 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r49 := [61, 41, 31, 29, 7, 5, 23, 137, 547, 17]
def ys_r49 := [19, 13, 11, 3]

theorem ds_r49 (R : Reg P) : St P xs_r49 ys_r49 61 → False := fun h =>
  absurd (h.2.2.2 47 R.i47 (by decide)) (by decide)

def xs_r50 := [31, 29, 7, 5, 23, 137, 547, 17]
def ys_r50 := [47, 41, 19, 13, 11, 3]

theorem ds_r50 (R : Reg P) : St P xs_r50 ys_r50 31 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r51 := [29, 7, 5, 23, 137, 547, 17]
def ys_r51 := [47, 41, 31, 19, 13, 11, 3]

theorem ds_r51 (R : Reg P) : St P xs_r51 ys_r51 29 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r52 := [41, 31, 7, 5, 23, 137, 547, 17]
def ys_r52 := [47, 29, 19, 13, 11, 3]

theorem ds_r52 (R : Reg P) : St P xs_r52 ys_r52 41 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r53 := [31, 7, 5, 23, 137, 547, 17]
def ys_r53 := [47, 41, 29, 19, 13, 11, 3]

theorem ds_r53 (R : Reg P) : St P xs_r53 ys_r53 31 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r54 := [41, 7, 5, 23, 137, 547, 17]
def ys_r54 := [47, 31, 29, 19, 13, 11, 3]

theorem ds_r54 (R : Reg P) : St P xs_r54 ys_r54 41 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r55 := [7, 5, 23, 137, 547, 17]
def ys_r55 := [47, 41, 31, 29, 19, 13, 11, 3]

theorem ds_r55 (R : Reg P) : St P xs_r55 ys_r55 25 → False := fun h =>
  h.2.2.1 47 (by decide) R.i47

def xs_r56 := [5, 23, 137, 547, 17]
def ys_r56 := 7 :: ys_r1

theorem ds_r56 (R : Reg P) : St P xs_r56 ys_r56 5 → False := fun h =>
  h.2.2.1 7 (by decide) R.i7

def xs_r57 := [23, 137, 547, 17]
def ys_r57 := 5 :: ys_r1

theorem ds_r57 (R : Reg P) : St P xs_r57 ys_r57 5 → False := fun h =>
  h.2.2.1 5 (by decide) R.i5

def xs_99 := [23, 137, 547, 17]
def ys_99 := [3]

set_option maxHeartbeats 0 in
theorem cs_99 : ok [(xs_98, ys_98, 11), (xs_r40, ys_r40, 13), (xs_r41, ys_r41, 41), (xs_r42, ys_r42, 37), (xs_r43, ys_r43, 41), (xs_r44, ys_r44, 31), (xs_r45, ys_r45, 41), (xs_r46, ys_r46, 37), (xs_r47, ys_r47, 41), (xs_r48, ys_r48, 37), (xs_r49, ys_r49, 61), (xs_r50, ys_r50, 31), (xs_r51, ys_r51, 29), (xs_r52, ys_r52, 41), (xs_r53, ys_r53, 31), (xs_r54, ys_r54, 41), (xs_r55, ys_r55, 25), (xs_r56, ys_r56, 5), (xs_r57, ys_r57, 5)] xs_99 ys_99 3 := by
  decide +kernel

theorem ds_99 (C : Ctx P m) (R : Reg P) : St P xs_99 ys_99 3 → False :=
  dsw C R (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_98 C R
    · exact ds_r40 R
    · exact ds_r41 R
    · exact ds_r42 R
    · exact ds_r43 R
    · exact ds_r44 R
    · exact ds_r45 R
    · exact ds_r46 R
    · exact ds_r47 R
    · exact ds_r48 R
    · exact ds_r49 R
    · exact ds_r50 R
    · exact ds_r51 R
    · exact ds_r52 R
    · exact ds_r53 R
    · exact ds_r54 R
    · exact ds_r55 R
    · exact ds_r56 R
    · exact ds_r57 R
    ) (by norm_num) cs_99

-- Section 8. The step.

set_option maxHeartbeats 1000000 in
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  refine ⟨63, fun n h hS he ha h5 h7 h13 h47 => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have hq3 : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have hq5 : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h5, h.2.ne'⟩⟩, by decide⟩
  have hq7 : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h7, h.2.ne'⟩⟩, by decide⟩
  have hq47 : 47 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h47, h.2.ne'⟩⟩, by decide⟩
  have hq13 : 13 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => h13 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E hq3 hq5 hq7 hq47 hq13
  generalize padicValNat 2 n = m at E ha hm
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h17m : 17 ∣ 2 ^ m + 1 := seventeen_dvd_two_pow_add_one ha
  have h547d : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have hq17 := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) h17m
  have hq547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have hq137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 hq547 (by norm_num)
  have hq23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 hq137 (by norm_num)
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 8 ∣ 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := E ▸ (hd.mul_left _)
    have h2 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)) (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact hq3 (h5 ▸ hp)
  have e1 : (1 + 3 ^ 7 : ℕ) = 2188 := by norm_num
  have e2 : (3 ^ 7 : ℕ) = 2187 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (hn3 hc3) p hp hd
      s3 := fun c hc hc2 hc3 p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc3 p hp => S6 c hc hc2 (hn3 hc3) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
      hc17 := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) h17m
      led := hled
      hm := hm }
  have R : Reg P := ⟨hq5, hq7, hq47, hq13⟩
  refine ds_99 C R ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hpN => ?_⟩
  · simp only [xs_99, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [ys_99, List.mem_singleton] at hy
    rw [hy]
    assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end

end OMA.P_Erdos1052_z3e7_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_z3e7_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1.step_proof
