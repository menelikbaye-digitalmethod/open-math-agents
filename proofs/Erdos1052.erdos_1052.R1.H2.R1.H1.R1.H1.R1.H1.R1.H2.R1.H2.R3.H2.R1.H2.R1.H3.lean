import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H3

Hypothesis H3 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1`: unitary perfect numbers `n = 2 ^ a * 3 ^ 7 * (simple odd primes)`
with `a = 4 mod 8` and `5 ∣ n`, `7 ∣ n`, `¬ 13 ∣ n`, `¬ 47 ∣ n`, `¬ 191 ∣ n`, `1783 ∣ n` have `a ≤ 63`. The search starts at the root of the step's search tree and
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
42 kernel evaluations (`decide +kernel`), each stopping at states proved by other pieces. The cut was
computed by a script; nothing about it is trusted.
-/

namespace OMA.P_Erdos1052_z3e7_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3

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
  i1783 : 1783 ∈ P
  o13 : 13 ∉ P
  o47 : 47 ∉ P
  o191 : 191 ∉ P

theorem dsY {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (R : Reg P) {p : ℕ} (hp : p ∈ P) (hy : p ∈ Y) :
    St P X Y N → False := fun h => h.2.2.1 p hy hp

theorem dsX {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (R : Reg P) {p : ℕ} (hp : p ∉ P) (hx : p ∈ X) :
    St P X Y N → False := fun h => hp (h.1 p hx)

theorem dsNotX {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (R : Reg P) {p : ℕ} (hp : p ∈ P) (hlt : p < N)
    (hx : p ∉ X) : St P X Y N → False := fun h => absurd (h.2.2.2 p hp hlt) hx

-- Section 7. The pieces of the search (written by a script; each `c` theorem is one kernel evaluation).

def xs_0 : List ℕ := [15583, 5503, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_0 : List ℕ := [195967, 149503, 131071, 74167, 48991, 18541, 9343, 8191, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_0 : search []
    100000 xs_0 ys_0 124657 (opens xs_0) (succProd xs_0) xs_0.prod (cands xs_0 124657) = true := by
  decide +kernel

theorem ds_0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_0 ys_0 124657 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_0

def xs_1 : List ℕ := [1048447, 524287, 48991, 9343, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7,
    5, 23, 137, 547, 17]
def ys_1 : List ℕ := [11184127, 2096893, 1811527, 1048573, 803497, 699007, 262111, 228223, 153337, 131071, 16381, 15583,
    6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_1 : search []
    100000 xs_1 ys_1 8387569 (opens xs_1) (succProd xs_1) xs_1.prod (cands xs_1 8387569) = true := by
  decide +kernel

theorem ds_1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_1 ys_1 8387569 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_1

def xs_2 : List ℕ := [11184127, 1048573, 524287, 48991, 9343, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31,
    19, 11, 7, 5, 23, 137, 547, 17]
def ys_2 : List ℕ := [1811527, 1048447, 803497, 699007, 262111, 228223, 153337, 131071, 16381, 15583, 6277, 5503, 3061,
    257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_2 : search []
    100000 xs_2 ys_2 11184127 (opens xs_2) (succProd xs_2) xs_2.prod (cands xs_2 11184127) = true := by
  decide +kernel

theorem ds_2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_2 ys_2 11184127 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_2

def xs_3 : List ℕ := [524287, 48991, 9343, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_3 : List ℕ := [262111, 228223, 153337, 131071, 16381, 15583, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_3 : search [(xs_1, ys_1, 8387569), (xs_2, ys_2, 11184127)]
    100000 xs_3 ys_3 524287 (opens xs_3) (succProd xs_3) xs_3.prod (cands xs_3 524287) = true := by
  decide +kernel

theorem ds_3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_3 ys_3 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_1 C R
    · exact ds_2 C R
    ) _ _ _ _ (by norm_num) cs_3

def xs_4 : List ℕ := [262111, 228223, 195967, 131071, 9343, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19,
    11, 7, 5, 23, 137, 547, 17]
def ys_4 : List ℕ := [153337, 48991, 16381, 15583, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_4 : search []
    100000 xs_4 ys_4 262111 (opens xs_4) (succProd xs_4) xs_4.prod (cands xs_4 262111) = true := by
  decide +kernel

theorem ds_4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_4 ys_4 262111 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_4

def xs_5 : List ℕ := [195967, 131071, 9343, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_5 : List ℕ := [153337, 48991, 16381, 15583, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_5 : search [(xs_4, ys_4, 262111)]
    100000 xs_5 ys_5 195967 (opens xs_5) (succProd xs_5) xs_5.prod (cands xs_5 195967) = true := by
  decide +kernel

theorem ds_5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_5 ys_5 195967 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_4 C R
    ) _ _ _ _ (by norm_num) cs_5

def xs_6 : List ℕ := [131071, 9343, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547,
    17]
def ys_6 : List ℕ := [153337, 48991, 16381, 15583, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_6 : search [(xs_5, ys_5, 195967)]
    100000 xs_6 ys_6 131071 (opens xs_6) (succProd xs_6) xs_6.prod (cands xs_6 131071) = true := by
  decide +kernel

theorem ds_6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_6 ys_6 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_5 C R
    ) _ _ _ _ (by norm_num) cs_6

def xs_7 : List ℕ := [9343, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_7 : List ℕ := [131071, 48991, 16381, 15583, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_7 : search []
    100000 xs_7 ys_7 74737 (opens xs_7) (succProd xs_7) xs_7.prod (cands xs_7 74737) = true := by
  decide +kernel

theorem ds_7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_7 ys_7 74737 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_7

def xs_8 : List ℕ := [3135487, 1994623, 228223, 16381, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31,
    19, 11, 7, 5, 23, 137, 547, 17]
def ys_8 : List ℕ := [699007, 524287, 195967, 153337, 149503, 131071, 100447, 74167, 48991, 25111, 18541, 9343, 6277,
    5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_8 : search []
    100000 xs_8 ys_8 3135487 (opens xs_8) (succProd xs_8) xs_8.prod (cands xs_8 3135487) = true := by
  decide +kernel

theorem ds_8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_8 ys_8 3135487 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_8

def xs_9 : List ℕ := [16381, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547,
    17]
def ys_9 : List ℕ := [195967, 153337, 149503, 131071, 100447, 74167, 48991, 25111, 18541, 9343, 6277, 5503, 3061, 257,
    191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_9 : search [(xs_8, ys_8, 3135487)]
    100000 xs_9 ys_9 131041 (opens xs_9) (succProd xs_9) xs_9.prod (cands xs_9 131041) = true := by
  decide +kernel

theorem ds_9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_9 ys_9 131041 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_8 C R
    ) _ _ _ _ (by norm_num) cs_9

def xs_10 : List ℕ := [1994623, 1048573, 1048447, 524287, 131071, 18541, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73,
    61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_10 : List ℕ := [2373247, 2096893, 262111, 228223, 195967, 153337, 48991, 16381, 9343, 6277, 5503, 3061, 257, 191,
    167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_10 : search []
    100000 xs_10 ys_10 1994623 (opens xs_10) (succProd xs_10) xs_10.prod (cands xs_10 1994623) = true := by
  decide +kernel

theorem ds_10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_10 ys_10 1994623 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_10

def xs_11 : List ℕ := [2096893, 1994623, 1048447, 524287, 131071, 18541, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73,
    61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_11 : List ℕ := [1048573, 262111, 228223, 195967, 153337, 48991, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83,
    47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_11 : search []
    100000 xs_11 ys_11 2096893 (opens xs_11) (succProd xs_11) xs_11.prod (cands xs_11 2096893) = true := by
  decide +kernel

theorem ds_11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_11 ys_11 2096893 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_11

def xs_12 : List ℕ := [1048573, 1048447, 524287, 131071, 18541, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43,
    37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_12 : List ℕ := [262111, 228223, 195967, 153337, 48991, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41,
    13, 3]

set_option maxHeartbeats 0 in
theorem cs_12 : search [(xs_10, ys_10, 1994623)]
    100000 xs_12 ys_12 1048573 (opens xs_12) (succProd xs_12) xs_12.prod (cands xs_12 1048573) = true := by
  decide +kernel

theorem ds_12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_12 ys_12 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_10 C R
    ) _ _ _ _ (by norm_num) cs_12

def xs_13 : List ℕ := [524287, 131071, 18541, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7,
    5, 23, 137, 547, 17]
def ys_13 : List ℕ := [262111, 228223, 195967, 153337, 48991, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41,
    13, 3]

set_option maxHeartbeats 0 in
theorem cs_13 : search [(xs_12, ys_12, 1048573), (xs_11, ys_11, 2096893)]
    100000 xs_13 ys_13 524287 (opens xs_13) (succProd xs_13) xs_13.prod (cands xs_13 524287) = true := by
  decide +kernel

theorem ds_13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_13 ys_13 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_12 C R
    · exact ds_11 C R
    ) _ _ _ _ (by norm_num) cs_13

def xs_14 : List ℕ := [131071, 18541, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_14 : List ℕ := [228223, 195967, 153337, 48991, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_14 : search [(xs_13, ys_13, 524287)]
    100000 xs_14 ys_14 131071 (opens xs_14) (succProd xs_14) xs_14.prod (cands xs_14 131071) = true := by
  decide +kernel

theorem ds_14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_14 ys_14 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_13 C R
    ) _ _ _ _ (by norm_num) cs_14

def xs_15 : List ℕ := [228223, 195967, 18541, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7,
    5, 23, 137, 547, 17]
def ys_15 : List ℕ := [153337, 131071, 48991, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_15 : search []
    100000 xs_15 ys_15 228223 (opens xs_15) (succProd xs_15) xs_15.prod (cands xs_15 228223) = true := by
  decide +kernel

theorem ds_15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_15 ys_15 228223 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_15

def xs_16 : List ℕ := [228223, 18541, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_16 : List ℕ := [195967, 153337, 131071, 48991, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_16 : search []
    100000 xs_16 ys_16 228223 (opens xs_16) (succProd xs_16) xs_16.prod (cands xs_16 228223) = true := by
  decide +kernel

theorem ds_16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_16 ys_16 228223 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_16

def xs_17 : List ℕ := [153337, 18541, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_17 : List ℕ := [131071, 48991, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_17 : search []
    100000 xs_17 ys_17 153337 (opens xs_17) (succProd xs_17) xs_17.prod (cands xs_17 153337) = true := by
  decide +kernel

theorem ds_17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_17 ys_17 153337 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_17

def xs_18 : List ℕ := [131071, 18541, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_18 : List ℕ := [48991, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_18 : search [(xs_14, ys_14, 131071)]
    100000 xs_18 ys_18 131071 (opens xs_18) (succProd xs_18) xs_18.prod (cands xs_18 131071) = true := by
  decide +kernel

theorem ds_18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_18 ys_18 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_14 C R
    ) _ _ _ _ (by norm_num) cs_18

def xs_19 : List ℕ := [50221, 25111, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_19 : List ℕ := [195967, 131071, 48991, 18541, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_19 : search []
    100000 xs_19 ys_19 100441 (opens xs_19) (succProd xs_19) xs_19.prod (cands xs_19 100441) = true := by
  decide +kernel

theorem ds_19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_19 ys_19 100441 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_19

def xs_20 : List ℕ := [4194271, 1994623, 1048573, 524287, 524221, 262111, 228223, 195967, 131071, 25111, 15583, 8191,
    1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_20 : List ℕ := [29212543, 50221, 48991, 18541, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_20 : search []
    100000 xs_20 ys_20 16777081 (opens xs_20) (succProd xs_20) xs_20.prod (cands xs_20 16777081) = true := by
  decide +kernel

theorem ds_20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_20 ys_20 16777081 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_20

def xs_21 : List ℕ := [195967, 131071, 25111, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7,
    5, 23, 137, 547, 17]
def ys_21 : List ℕ := [50221, 48991, 18541, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_21 : search [(xs_20, ys_20, 16777081)]
    100000 xs_21 ys_21 195967 (opens xs_21) (succProd xs_21) xs_21.prod (cands xs_21 195967) = true := by
  decide +kernel

theorem ds_21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_21 ys_21 195967 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_20 C R
    ) _ _ _ _ (by norm_num) cs_21

def xs_22 : List ℕ := [25111, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547,
    17]
def ys_22 : List ℕ := [48991, 18541, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_22 : search [(xs_19, ys_19, 100441), (xs_21, ys_21, 195967)]
    100000 xs_22 ys_22 25111 (opens xs_22) (succProd xs_22) xs_22.prod (cands xs_22 25111) = true := by
  decide +kernel

theorem ds_22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_22 ys_22 25111 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_19 C R
    · exact ds_21 C R
    ) _ _ _ _ (by norm_num) cs_22

def xs_23 : List ℕ := [48991, 15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547,
    17]
def ys_23 : List ℕ := [25111, 18541, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_23 : search []
    100000 xs_23 ys_23 48991 (opens xs_23) (succProd xs_23) xs_23.prod (cands xs_23 48991) = true := by
  decide +kernel

theorem ds_23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_23 ys_23 48991 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_23

def xs_24 : List ℕ := [15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_24 : List ℕ := [18541, 16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_24 : search [(xs_22, ys_22, 25111), (xs_23, ys_23, 48991)]
    100000 xs_24 ys_24 15583 (opens xs_24) (succProd xs_24) xs_24.prod (cands xs_24 15583) = true := by
  decide +kernel

theorem ds_24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_24 ys_24 15583 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_22 C R
    · exact ds_23 C R
    ) _ _ _ _ (by norm_num) cs_24

def xs_25 : List ℕ := [15583, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_25 : List ℕ := [16381, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_25 : search [(xs_18, ys_18, 131071), (xs_17, ys_17, 153337), (xs_15, ys_15, 228223), (xs_16, ys_16, 228223), (xs_24, ys_24, 15583)]
    100000 xs_25 ys_25 15583 (opens xs_25) (succProd xs_25) xs_25.prod (cands xs_25 15583) = true := by
  decide +kernel

theorem ds_25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_25 ys_25 15583 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_18 C R
    · exact ds_17 C R
    · exact ds_15 C R
    · exact ds_16 C R
    · exact ds_24 C R
    ) _ _ _ _ (by norm_num) cs_25

def xs_26 : List ℕ := [29212543, 4194271, 3135487, 1048573, 524287, 228223, 131071, 18541, 16381, 8191, 1783, 1531, 487,
    383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_26 : List ℕ := [9492991, 6378103, 2373247, 195967, 153337, 48991, 15583, 9343, 6277, 5503, 3061, 257, 191, 167, 83,
    47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_26 : search []
    100000 xs_26 ys_26 29212543 (opens xs_26) (succProd xs_26) xs_26.prod (cands xs_26 29212543) = true := by
  decide +kernel

theorem ds_26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_26 ys_26 29212543 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_26

def xs_27 : List ℕ := [1048573, 524287, 228223, 131071, 18541, 16381, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43,
    37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_27 : List ℕ := [2373247, 195967, 153337, 48991, 15583, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_27 : search [(xs_26, ys_26, 29212543)]
    100000 xs_27 ys_27 2097145 (opens xs_27) (succProd xs_27) xs_27.prod (cands xs_27 2097145) = true := by
  decide +kernel

theorem ds_27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_27 ys_27 2097145 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_26 C R
    ) _ _ _ _ (by norm_num) cs_27

def xs_28 : List ℕ := [131071, 18541, 16381, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23,
    137, 547, 17]
def ys_28 : List ℕ := [195967, 153337, 48991, 15583, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_28 : search [(xs_27, ys_27, 2097145)]
    100000 xs_28 ys_28 131071 (opens xs_28) (succProd xs_28) xs_28.prod (cands xs_28 131071) = true := by
  decide +kernel

theorem ds_28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_28 ys_28 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_27 C R
    ) _ _ _ _ (by norm_num) cs_28

def xs_29 : List ℕ := [16777183, 524287, 131071, 50221, 25111, 16381, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43,
    37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_29 : List ℕ := [23859103, 4194271, 3135487, 1811527, 1048573, 228223, 195967, 48991, 18541, 15583, 9343, 6277,
    5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_29 : search []
    100000 xs_29 ys_29 16777183 (opens xs_29) (succProd xs_29) xs_29.prod (cands xs_29 16777183) = true := by
  decide +kernel

theorem ds_29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_29 ys_29 16777183 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cs_29

def xs_30 : List ℕ := [524287, 131071, 50221, 25111, 16381, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19,
    11, 7, 5, 23, 137, 547, 17]
def ys_30 : List ℕ := [228223, 195967, 48991, 18541, 15583, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_30 : search [(xs_29, ys_29, 16777183)]
    100000 xs_30 ys_30 524287 (opens xs_30) (succProd xs_30) xs_30.prod (cands xs_30 524287) = true := by
  decide +kernel

theorem ds_30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_30 ys_30 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_29 C R
    ) _ _ _ _ (by norm_num) cs_30

def xs_31 : List ℕ := [18541, 16381, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547,
    17]
def ys_31 : List ℕ := [15583, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_31 : search [(xs_28, ys_28, 131071)]
    100000 xs_31 ys_31 18541 (opens xs_31) (succProd xs_31) xs_31.prod (cands xs_31 18541) = true := by
  decide +kernel

theorem ds_31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_31 ys_31 18541 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_28 C R
    ) _ _ _ _ (by norm_num) cs_31

def xs_32 : List ℕ := [16381, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_32 : List ℕ := [15583, 9343, 6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_32 : search [(xs_31, ys_31, 18541), (xs_30, ys_30, 524287)]
    100000 xs_32 ys_32 16381 (opens xs_32) (succProd xs_32) xs_32.prod (cands xs_32 16381) = true := by
  decide +kernel

theorem ds_32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_32 ys_32 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_31 C R
    · exact ds_30 C R
    ) _ _ _ _ (by norm_num) cs_32

def xs_33 : List ℕ := [9343, 8191, 1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_33 : List ℕ := [6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_33 : search [(xs_3, ys_3, 524287), (xs_6, ys_6, 131071), (xs_7, ys_7, 74737)]
    100000 xs_33 ys_33 9343 (opens xs_33) (succProd xs_33) xs_33.prod (cands xs_33 9343) = true := by
  decide +kernel

theorem ds_33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_33 ys_33 9343 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_3 C R
    · exact ds_6 C R
    · exact ds_7 C R
    ) _ _ _ _ (by norm_num) cs_33

def xs_34 : List ℕ := [1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_34 : List ℕ := [6277, 5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_34 : search [(xs_33, ys_33, 9343), (xs_9, ys_9, 131041), (xs_25, ys_25, 15583), (xs_32, ys_32, 16381)]
    100000 xs_34 ys_34 3565 (opens xs_34) (succProd xs_34) xs_34.prod (cands xs_34 3565) = true := by
  decide +kernel

theorem ds_34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_34 ys_34 3565 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_33 C R
    · exact ds_9 C R
    · exact ds_25 C R
    · exact ds_32 C R
    ) _ _ _ _ (by norm_num) cs_34

def xs_35 : List ℕ := [1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_35 : List ℕ := [5503, 3061, 257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_35 : search [(xs_34, ys_34, 3565)]
    100000 xs_35 ys_35 3565 (opens xs_35) (succProd xs_35) xs_35.prod (cands xs_35 3565) = true := by
  decide +kernel

theorem ds_35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_35 ys_35 3565 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ds_34 C R
    ) _ _ _ _ (by norm_num) cs_35

def xs_r0 : List ℕ := [1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r0 : List ℕ := [1783, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_r1 : List ℕ := [487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r1 : List ℕ := [1783, 1531, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_36 : List ℕ := [487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_36 : List ℕ := [257, 191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_36 : search [(xs_0, ys_0, 124657), (xs_35, ys_35, 3565), (xs_r0, ys_r0, 1531), (xs_r1, ys_r1, 973)]
    100000 xs_36 ys_36 487 (opens xs_36) (succProd xs_36) xs_36.prod (cands xs_36 487) = true := by
  decide +kernel

theorem ds_36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_36 ys_36 487 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_0 C R
    · exact ds_35 C R
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    ) _ _ _ _ (by norm_num) cs_36

def xs_r2 : List ℕ := [487, 257, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r2 : List ℕ := [1783, 191, 167, 83, 47, 41, 13, 3]

def xs_r3 : List ℕ := [257, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r3 : List ℕ := [1783, 487, 191, 167, 83, 47, 41, 13, 3]

def xs_r4 : List ℕ := [1531, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r4 : List ℕ := [1783, 487, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_r5 : List ℕ := [383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r5 : List ℕ := [1783, 1531, 487, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_r6 : List ℕ := [761, 487, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r6 : List ℕ := [1783, 383, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_r7 : List ℕ := [1031, 487, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r7 : List ℕ := [1783, 761, 383, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_r8 : List ℕ := [1523, 487, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r8 : List ℕ := [1783, 1031, 761, 383, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_r9 : List ℕ := [487, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r9 : List ℕ := [1783, 1523, 1031, 761, 383, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_r10 : List ℕ := [761, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r10 : List ℕ := [1783, 487, 383, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_r11 : List ℕ := [1031, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r11 : List ℕ := [1783, 761, 487, 383, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_r12 : List ℕ := [1523, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r12 : List ℕ := [1783, 1031, 761, 487, 383, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_r13 : List ℕ := [223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r13 : List ℕ := [1783, 1523, 1031, 761, 487, 383, 257, 191, 167, 83, 47, 41, 13, 3]

def xs_37 : List ℕ := [223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_37 : List ℕ := [191, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_37 : search [(xs_r2, ys_r2, 973), (xs_r3, ys_r3, 1025), (xs_36, ys_36, 487), (xs_r4, ys_r4, 1531), (xs_r5, ys_r5, 1529), (xs_r6, ys_r6, 1521), (xs_r7, ys_r7, 1031), (xs_r8, ys_r8, 1523), (xs_r9, ys_r9, 973), (xs_r10, ys_r10, 1521), (xs_r11, ys_r11, 1031), (xs_r12, ys_r12, 1523), (xs_r13, ys_r13, 1777)]
    100000 xs_37 ys_37 223 (opens xs_37) (succProd xs_37) xs_37.prod (cands xs_37 223) = true := by
  decide +kernel

theorem ds_37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_37 ys_37 223 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact ds_36 C R
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    ) _ _ _ _ (by norm_num) cs_37

def xs_r14 : List ℕ := [47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r14 : List ℕ := [41, 13, 3]

def xs_r15 : List ℕ := [487, 331, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r15 : List ℕ := [661, 127, 47, 41, 13, 3]

def xs_r16 : List ℕ := [1951, 1321, 661, 331, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r16 : List ℕ := [487, 127, 47, 41, 13, 3]

def xs_r17 : List ℕ := [1321, 661, 331, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r17 : List ℕ := [1951, 487, 127, 47, 41, 13, 3]

def xs_r18 : List ℕ := [1951, 661, 331, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r18 : List ℕ := [1321, 487, 127, 47, 41, 13, 3]

def xs_r19 : List ℕ := [661, 331, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r19 : List ℕ := [1951, 1321, 487, 127, 47, 41, 13, 3]

def xs_r20 : List ℕ := [1951, 331, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r20 : List ℕ := [661, 487, 127, 47, 41, 13, 3]

def xs_r21 : List ℕ := [331, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r21 : List ℕ := [1951, 661, 487, 127, 47, 41, 13, 3]

def xs_r22 : List ℕ := [1327, 487, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r22 : List ℕ := [331, 127, 47, 41, 13, 3]

def xs_r23 : List ℕ := [487, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r23 : List ℕ := [1327, 331, 127, 47, 41, 13, 3]

def xs_r24 : List ℕ := [1951, 1327, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r24 : List ℕ := [487, 331, 127, 47, 41, 13, 3]

def xs_r25 : List ℕ := [1951, 83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r25 : List ℕ := [1327, 487, 331, 127, 47, 41, 13, 3]

def xs_r26 : List ℕ := [487, 167, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r26 : List ℕ := [83, 47, 41, 13, 3]

def xs_r27 : List ℕ := [1951, 167, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r27 : List ℕ := [487, 83, 47, 41, 13, 3]

def xs_r28 : List ℕ := [167, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r28 : List ℕ := [1951, 487, 83, 47, 41, 13, 3]

def xs_r29 : List ℕ := [191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r29 : List ℕ := [167, 83, 47, 41, 13, 3]

def xs_r30 : List ℕ := [1021, 487, 257, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r30 : List ℕ := [223, 191, 167, 83, 47, 41, 13, 3]

def xs_r31 : List ℕ := [487, 257, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r31 : List ℕ := [1777, 1021, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r32 : List ℕ := [1951, 1021, 257, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r32 : List ℕ := [853, 487, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r33 : List ℕ := [1021, 257, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r33 : List ℕ := [1951, 853, 487, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r34 : List ℕ := [1951, 1777, 257, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r34 : List ℕ := [1021, 853, 487, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r35 : List ℕ := [1951, 257, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r35 : List ℕ := [1777, 1021, 853, 487, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r36 : List ℕ := [257, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r36 : List ℕ := [1951, 1777, 1021, 853, 487, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r37 : List ℕ := [1531, 1201, 601, 487, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r37 : List ℕ := [257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r38 : List ℕ := [1201, 601, 487, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r38 : List ℕ := [1531, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r39 : List ℕ := [1531, 601, 487, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r39 : List ℕ := [1201, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r40 : List ℕ := [601, 487, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r40 : List ℕ := [1531, 1201, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r41 : List ℕ := [1531, 1021, 487, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r41 : List ℕ := [601, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r42 : List ℕ := [1021, 487, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r42 : List ℕ := [1531, 601, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r43 : List ℕ := [3061, 1777, 1531, 487, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r43 : List ℕ := [1021, 601, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r44 : List ℕ := [487, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r44 : List ℕ := [1777, 1531, 1021, 601, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r45 : List ℕ := [1951, 1531, 1201, 601, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r45 : List ℕ := [487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r46 : List ℕ := [1951, 1201, 601, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r46 : List ℕ := [1531, 487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r47 : List ℕ := [1201, 601, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r47 : List ℕ := [1951, 1531, 487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r48 : List ℕ := [1951, 1531, 601, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r48 : List ℕ := [1201, 487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r49 : List ℕ := [1951, 601, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r49 : List ℕ := [1531, 1201, 487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r50 : List ℕ := [1951, 1531, 1021, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r50 : List ℕ := [853, 601, 487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r51 : List ℕ := [1951, 1021, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r51 : List ℕ := [1531, 853, 601, 487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r52 : List ℕ := [1951, 1777, 1531, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r52 : List ℕ := [1021, 853, 601, 487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r53 : List ℕ := [1951, 1531, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r53 : List ℕ := [1777, 1021, 853, 601, 487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r54 : List ℕ := [1951, 1777, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r54 : List ℕ := [1531, 1021, 853, 601, 487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r55 : List ℕ := [1951, 383, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r55 : List ℕ := [1777, 1531, 1021, 853, 601, 487, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r56 : List ℕ := [1201, 761, 601, 487, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r56 : List ℕ := [383, 257, 223, 191, 167, 83, 47, 41, 13, 3]

def xs_r57 : List ℕ := [191, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r57 : List ℕ := [167, 127, 83, 47, 41, 13, 3]

def xs_r58 : List ℕ := [487, 257, 223, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r58 : List ℕ := [1783, 191, 167, 127, 83, 47, 41, 13, 3]

def xs_r59 : List ℕ := [257, 223, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r59 : List ℕ := [1783, 487, 191, 167, 127, 83, 47, 41, 13, 3]

def xs_r60 : List ℕ := [1531, 487, 383, 223, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r60 : List ℕ := [1783, 257, 191, 167, 127, 83, 47, 41, 13, 3]

def xs_r61 : List ℕ := [487, 383, 223, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r61 : List ℕ := [1783, 1531, 257, 191, 167, 127, 83, 47, 41, 13, 3]

def xs_r62 : List ℕ := [1031, 487, 223, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r62 : List ℕ := [1783, 383, 257, 191, 167, 127, 83, 47, 41, 13, 3]

def xs_r63 : List ℕ := [487, 223, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r63 : List ℕ := [1783, 1031, 383, 257, 191, 167, 127, 83, 47, 41, 13, 3]

def xs_r64 : List ℕ := [1321, 661, 487, 331, 127, 83, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r64 : List ℕ := [73, 47, 41, 13, 3]

def xs_r65 : List ℕ := [487, 331, 127, 83, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r65 : List ℕ := [661, 73, 47, 41, 13, 3]

def xs_r66 : List ℕ := [1951, 1321, 661, 331, 127, 83, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r66 : List ℕ := [487, 73, 47, 41, 13, 3]

def xs_r67 : List ℕ := [191, 127, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r67 : List ℕ := [167, 83, 73, 47, 41, 13, 3]

def xs_r68 : List ℕ := [487, 257, 223, 127, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r68 : List ℕ := [1783, 191, 167, 83, 73, 47, 41, 13, 3]

def xs_r69 : List ℕ := [487, 383, 223, 127, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r69 : List ℕ := [1783, 1531, 257, 191, 167, 83, 73, 47, 41, 13, 3]

def xs_r70 : List ℕ := [191, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r70 : List ℕ := [167, 127, 83, 73, 47, 41, 13, 3]

def xs_r71 : List ℕ := [191, 127, 73, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r71 : List ℕ := [167, 83, 61, 47, 41, 13, 3]

def xs_r72 : List ℕ := [191, 73, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r72 : List ℕ := [167, 127, 83, 61, 47, 41, 13, 3]

def xs_r73 : List ℕ := [191, 127, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r73 : List ℕ := [167, 83, 73, 61, 47, 41, 13, 3]

def xs_r74 : List ℕ := [191, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r74 : List ℕ := [167, 127, 83, 73, 61, 47, 41, 13, 3]

def xs_38 : List ℕ := [43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_38 : List ℕ := [41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_38 : search [(xs_r14, ys_r14, 47), (xs_r15, ys_r15, 1945), (xs_r16, ys_r16, 1951), (xs_r17, ys_r17, 2641), (xs_r18, ys_r18, 1951), (xs_r19, ys_r19, 2641), (xs_r20, ys_r20, 1951), (xs_r21, ys_r21, 2641), (xs_r22, ys_r22, 2653), (xs_r23, ys_r23, 1945), (xs_r24, ys_r24, 1951), (xs_r25, ys_r25, 1951), (xs_r26, ys_r26, 1945), (xs_r27, ys_r27, 1951), (xs_r28, ys_r28, 2657), (xs_r29, ys_r29, 191), (xs_37, ys_37, 223), (xs_r30, ys_r30, 2041), (xs_r31, ys_r31, 1945), (xs_r32, ys_r32, 1951), (xs_r33, ys_r33, 2041), (xs_r34, ys_r34, 1951), (xs_r35, ys_r35, 1951), (xs_r36, ys_r36, 2049), (xs_r37, ys_r37, 3061), (xs_r38, ys_r38, 2401), (xs_r39, ys_r39, 3061), (xs_r40, ys_r40, 2401), (xs_r41, ys_r41, 3061), (xs_r42, ys_r42, 2041), (xs_r43, ys_r43, 3061), (xs_r44, ys_r44, 1945), (xs_r45, ys_r45, 1951), (xs_r46, ys_r46, 1951), (xs_r47, ys_r47, 2401), (xs_r48, ys_r48, 1951), (xs_r49, ys_r49, 1951), (xs_r50, ys_r50, 1951), (xs_r51, ys_r51, 1951), (xs_r52, ys_r52, 1951), (xs_r53, ys_r53, 1951), (xs_r54, ys_r54, 1951), (xs_r55, ys_r55, 1951), (xs_r56, ys_r56, 2401), (xs_r57, ys_r57, 191), (xs_r58, ys_r58, 973), (xs_r59, ys_r59, 1025), (xs_r60, ys_r60, 1531), (xs_r61, ys_r61, 973), (xs_r62, ys_r62, 1031), (xs_r63, ys_r63, 973), (xs_r64, ys_r64, 2641), (xs_r65, ys_r65, 1945), (xs_r66, ys_r66, 1951), (xs_r67, ys_r67, 191), (xs_r68, ys_r68, 973), (xs_r69, ys_r69, 973), (xs_r70, ys_r70, 191), (xs_r71, ys_r71, 191), (xs_r72, ys_r72, 191), (xs_r73, ys_r73, 191), (xs_r74, ys_r74, 191)]
    100000 xs_38 ys_38 43 (opens xs_38) (succProd xs_38) xs_38.prod (cands xs_38 43) = true := by
  decide +kernel

theorem ds_38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_38 ys_38 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact dsX R R.o47 (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsX R R.o191 (by decide)
    · exact ds_37 C R
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsY R R.i1783 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    ) _ _ _ _ (by norm_num) cs_38

def xs_r75 : List ℕ := [127, 61, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r75 : List ℕ := [1951, 487, 163, 73, 13, 3]

def xs_r76 : List ℕ := [1951, 1303, 163, 61, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r76 : List ℕ := [487, 127, 73, 13, 3]

def xs_r77 : List ℕ := [1303, 163, 61, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r77 : List ℕ := [1951, 487, 127, 73, 13, 3]

def xs_r78 : List ℕ := [1951, 163, 61, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r78 : List ℕ := [1303, 487, 127, 73, 13, 3]

def xs_r79 : List ℕ := [163, 61, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r79 : List ℕ := [1951, 1303, 487, 127, 73, 13, 3]

def xs_r80 : List ℕ := [487, 61, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r80 : List ℕ := [163, 127, 73, 13, 3]

def xs_r81 : List ℕ := [991, 127, 73, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r81 : List ℕ := [163, 61, 13, 3]

def xs_r82 : List ℕ := [127, 73, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r82 : List ℕ := [991, 163, 61, 13, 3]

def xs_r83 : List ℕ := [1303, 991, 163, 73, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r83 : List ℕ := [127, 61, 13, 3]

def xs_r84 : List ℕ := [991, 163, 73, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r84 : List ℕ := [1303, 127, 61, 13, 3]

def xs_r85 : List ℕ := [1303, 163, 73, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r85 : List ℕ := [991, 127, 61, 13, 3]

def xs_r86 : List ℕ := [163, 73, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r86 : List ℕ := [1303, 991, 127, 61, 13, 3]

def xs_r87 : List ℕ := [1303, 487, 163, 127, 73, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r87 : List ℕ := [43, 13, 3]

def xs_r88 : List ℕ := [487, 163, 127, 73, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r88 : List ℕ := [1303, 43, 13, 3]

def xs_r89 : List ℕ := [1951, 1303, 163, 127, 73, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r89 : List ℕ := [487, 43, 13, 3]

def xs_r90 : List ℕ := [1303, 163, 127, 73, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r90 : List ℕ := [1951, 487, 43, 13, 3]

def xs_r91 : List ℕ := [1951, 163, 127, 73, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r91 : List ℕ := [1303, 487, 43, 13, 3]

def xs_r92 : List ℕ := [163, 127, 73, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r92 : List ℕ := [1951, 1303, 487, 43, 13, 3]

def xs_r93 : List ℕ := [47, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r93 : List ℕ := [43, 41, 13, 3]

def xs_r94 : List ℕ := [191, 127, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r94 : List ℕ := [167, 131, 83, 47, 43, 41, 13, 3]

def xs_r95 : List ℕ := [191, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r95 : List ℕ := [167, 131, 127, 83, 47, 43, 41, 13, 3]

def xs_r96 : List ℕ := [191, 127, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r96 : List ℕ := [167, 131, 83, 73, 47, 43, 41, 13, 3]

def xs_r97 : List ℕ := [191, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r97 : List ℕ := [167, 131, 127, 83, 73, 47, 43, 41, 13, 3]

def xs_r98 : List ℕ := [191, 127, 73, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r98 : List ℕ := [167, 131, 83, 61, 47, 43, 41, 13, 3]

def xs_r99 : List ℕ := [191, 73, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r99 : List ℕ := [167, 131, 127, 83, 61, 47, 43, 41, 13, 3]

def xs_r100 : List ℕ := [191, 127, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r100 : List ℕ := [167, 131, 83, 73, 61, 47, 43, 41, 13, 3]

def xs_r101 : List ℕ := [191, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r101 : List ℕ := [167, 131, 127, 83, 73, 61, 47, 43, 41, 13, 3]

def xs_39 : List ℕ := [37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_39 : List ℕ := [13, 3]

set_option maxHeartbeats 0 in
theorem cs_39 : search [(xs_r75, ys_r75, 2017), (xs_r76, ys_r76, 1951), (xs_r77, ys_r77, 2605), (xs_r78, ys_r78, 1951), (xs_r79, ys_r79, 2593), (xs_r80, ys_r80, 1945), (xs_r81, ys_r81, 1981), (xs_r82, ys_r82, 2017), (xs_r83, ys_r83, 2605), (xs_r84, ys_r84, 1981), (xs_r85, ys_r85, 2605), (xs_r86, ys_r86, 2593), (xs_r87, ys_r87, 2605), (xs_r88, ys_r88, 1945), (xs_r89, ys_r89, 1951), (xs_r90, ys_r90, 2605), (xs_r91, ys_r91, 1951), (xs_r92, ys_r92, 2593), (xs_38, ys_38, 43), (xs_r93, ys_r93, 47), (xs_r94, ys_r94, 191), (xs_r95, ys_r95, 191), (xs_r96, ys_r96, 191), (xs_r97, ys_r97, 191), (xs_r98, ys_r98, 191), (xs_r99, ys_r99, 191), (xs_r100, ys_r100, 191), (xs_r101, ys_r101, 191)]
    100000 xs_39 ys_39 37 (opens xs_39) (succProd xs_39) xs_39.prod (cands xs_39 37) = true := by
  decide +kernel

theorem ds_39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_39 ys_39 37 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact dsNotX R R.i1783 (by decide) (by decide)
    · exact ds_38 C R
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    ) _ _ _ _ (by norm_num) cs_39

def xs_r102 : List ℕ := [47, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r102 : List ℕ := [41, 37, 13, 3]

def xs_r103 : List ℕ := [191, 151, 127, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r103 : List ℕ := [167, 113, 83, 47, 41, 37, 13, 3]

def xs_r104 : List ℕ := [191, 127, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r104 : List ℕ := [167, 151, 113, 83, 47, 41, 37, 13, 3]

def xs_r105 : List ℕ := [191, 151, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r105 : List ℕ := [167, 127, 113, 83, 47, 41, 37, 13, 3]

def xs_r106 : List ℕ := [191, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r106 : List ℕ := [167, 151, 127, 113, 83, 47, 41, 37, 13, 3]

def xs_r107 : List ℕ := [191, 151, 127, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r107 : List ℕ := [167, 113, 83, 61, 47, 41, 37, 13, 3]

def xs_r108 : List ℕ := [191, 127, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r108 : List ℕ := [167, 151, 113, 83, 61, 47, 41, 37, 13, 3]

def xs_r109 : List ℕ := [191, 151, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r109 : List ℕ := [167, 127, 113, 83, 61, 47, 41, 37, 13, 3]

def xs_r110 : List ℕ := [191, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r110 : List ℕ := [167, 151, 127, 113, 83, 61, 47, 41, 37, 13, 3]

def xs_r111 : List ℕ := [47, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r111 : List ℕ := [43, 41, 37, 13, 3]

def xs_r112 : List ℕ := [191, 151, 127, 61, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r112 : List ℕ := [167, 131, 113, 83, 47, 43, 41, 37, 13, 3]

def xs_r113 : List ℕ := [191, 127, 61, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r113 : List ℕ := [167, 151, 131, 113, 83, 47, 43, 41, 37, 13, 3]

def xs_r114 : List ℕ := [191, 151, 61, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r114 : List ℕ := [167, 131, 127, 113, 83, 47, 43, 41, 37, 13, 3]

def xs_r115 : List ℕ := [191, 151, 127, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r115 : List ℕ := [167, 131, 113, 83, 61, 47, 43, 41, 37, 13, 3]

def xs_r116 : List ℕ := [47, 43, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r116 : List ℕ := [41, 31, 13, 3]

def xs_r117 : List ℕ := [191, 127, 73, 43, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r117 : List ℕ := [167, 83, 47, 41, 31, 13, 3]

def xs_r118 : List ℕ := [191, 73, 43, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r118 : List ℕ := [167, 127, 83, 47, 41, 31, 13, 3]

def xs_r119 : List ℕ := [191, 127, 43, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r119 : List ℕ := [167, 83, 73, 47, 41, 31, 13, 3]

def xs_r120 : List ℕ := [47, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r120 : List ℕ := [43, 41, 31, 13, 3]

def xs_r121 : List ℕ := [47, 43, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r121 : List ℕ := [41, 37, 31, 13, 3]

def xs_r122 : List ℕ := [47, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r122 : List ℕ := [43, 41, 37, 31, 13, 3]

def xs_40 : List ℕ := [19, 11, 7, 5, 23, 137, 547, 17]
def ys_40 : List ℕ := [13, 3]

set_option maxHeartbeats 0 in
theorem cs_40 : search [(xs_39, ys_39, 37), (xs_r102, ys_r102, 47), (xs_r103, ys_r103, 191), (xs_r104, ys_r104, 191), (xs_r105, ys_r105, 191), (xs_r106, ys_r106, 191), (xs_r107, ys_r107, 191), (xs_r108, ys_r108, 191), (xs_r109, ys_r109, 191), (xs_r110, ys_r110, 191), (xs_r111, ys_r111, 47), (xs_r112, ys_r112, 191), (xs_r113, ys_r113, 191), (xs_r114, ys_r114, 191), (xs_r115, ys_r115, 191), (xs_r116, ys_r116, 47), (xs_r117, ys_r117, 191), (xs_r118, ys_r118, 191), (xs_r119, ys_r119, 191), (xs_r120, ys_r120, 47), (xs_r121, ys_r121, 47), (xs_r122, ys_r122, 47)]
    100000 xs_40 ys_40 19 (opens xs_40) (succProd xs_40) xs_40.prod (cands xs_40 19) = true := by
  decide +kernel

theorem ds_40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_40 ys_40 19 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_39 C R
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    ) _ _ _ _ (by norm_num) cs_40

def xs_r123 : List ℕ := [13, 11, 7, 5, 23, 137, 547, 17]
def ys_r123 : List ℕ := [3]

def xs_r124 : List ℕ := [47, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r124 : List ℕ := [41, 29, 19, 13, 3]

def xs_r125 : List ℕ := [191, 157, 127, 79, 61, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r125 : List ℕ := [167, 83, 59, 47, 41, 29, 19, 13, 3]

def xs_r126 : List ℕ := [47, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r126 : List ℕ := [43, 41, 29, 19, 13, 3]

def xs_r127 : List ℕ := [47, 43, 11, 7, 5, 23, 137, 547, 17]
def ys_r127 : List ℕ := [41, 31, 29, 19, 13, 3]

def xs_r128 : List ℕ := [47, 11, 7, 5, 23, 137, 547, 17]
def ys_r128 : List ℕ := [43, 41, 31, 29, 19, 13, 3]

def xs_r129 : List ℕ := [13, 7, 5, 23, 137, 547, 17]
def ys_r129 : List ℕ := [11, 3]

def xs_r130 : List ℕ := [47, 41, 37, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r130 : List ℕ := [13, 11, 3]

def xs_r131 : List ℕ := [47, 37, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r131 : List ℕ := [41, 13, 11, 3]

def xs_r132 : List ℕ := [47, 41, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r132 : List ℕ := [37, 13, 11, 3]

def xs_r133 : List ℕ := [47, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r133 : List ℕ := [41, 37, 13, 11, 3]

def xs_r134 : List ℕ := [47, 41, 37, 19, 7, 5, 23, 137, 547, 17]
def ys_r134 : List ℕ := [31, 13, 11, 3]

def xs_r135 : List ℕ := [47, 37, 19, 7, 5, 23, 137, 547, 17]
def ys_r135 : List ℕ := [41, 31, 13, 11, 3]

def xs_r136 : List ℕ := [47, 41, 19, 7, 5, 23, 137, 547, 17]
def ys_r136 : List ℕ := [37, 31, 13, 11, 3]

def xs_r137 : List ℕ := [47, 19, 7, 5, 23, 137, 547, 17]
def ys_r137 : List ℕ := [41, 37, 31, 13, 11, 3]

def xs_r138 : List ℕ := [47, 31, 29, 7, 5, 23, 137, 547, 17]
def ys_r138 : List ℕ := [41, 19, 13, 11, 3]

def xs_r139 : List ℕ := [47, 29, 7, 5, 23, 137, 547, 17]
def ys_r139 : List ℕ := [41, 31, 19, 13, 11, 3]

def xs_r140 : List ℕ := [47, 41, 31, 7, 5, 23, 137, 547, 17]
def ys_r140 : List ℕ := [29, 19, 13, 11, 3]

def xs_r141 : List ℕ := [47, 31, 7, 5, 23, 137, 547, 17]
def ys_r141 : List ℕ := [41, 29, 19, 13, 11, 3]

def xs_r142 : List ℕ := [47, 7, 5, 23, 137, 547, 17]
def ys_r142 : List ℕ := [41, 31, 29, 19, 13, 11, 3]

def xs_r143 : List ℕ := [5, 23, 137, 547, 17]
def ys_r143 : List ℕ := [7, 3]

def xs_r144 : List ℕ := [23, 137, 547, 17]
def ys_r144 : List ℕ := [5, 3]

def xs_41 : List ℕ := [23, 137, 547, 17]
def ys_41 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem cs_41 : search [(xs_r123, ys_r123, 13), (xs_40, ys_40, 19), (xs_r124, ys_r124, 47), (xs_r125, ys_r125, 191), (xs_r126, ys_r126, 47), (xs_r127, ys_r127, 47), (xs_r128, ys_r128, 47), (xs_r129, ys_r129, 13), (xs_r130, ys_r130, 47), (xs_r131, ys_r131, 47), (xs_r132, ys_r132, 47), (xs_r133, ys_r133, 47), (xs_r134, ys_r134, 47), (xs_r135, ys_r135, 47), (xs_r136, ys_r136, 47), (xs_r137, ys_r137, 47), (xs_r138, ys_r138, 47), (xs_r139, ys_r139, 47), (xs_r140, ys_r140, 47), (xs_r141, ys_r141, 47), (xs_r142, ys_r142, 47), (xs_r143, ys_r143, 5), (xs_r144, ys_r144, 5)]
    100000 xs_41 ys_41 3 (opens xs_41) (succProd xs_41) xs_41.prod (cands xs_41 3) = true := by
  decide +kernel

theorem ds_41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_41 ys_41 3 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact dsX R R.o13 (by decide)
    · exact ds_40 C R
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o191 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o13 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsX R R.o47 (by decide)
    · exact dsY R R.i7 (by decide)
    · exact dsY R R.i5 (by decide)
    ) _ _ _ _ (by norm_num) cs_41

-- Section 8. The step.

set_option maxHeartbeats 1000000 in
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.H3 := by
  refine ⟨63, fun n h hS he ha h5 h7 h13 h47 h191 h1783 => ?_⟩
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
  have hq1783 : 1783 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h1783, h.2.ne'⟩⟩, by decide⟩
  have hq13 : 13 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => h13 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have hq47 : 47 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => h47 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have hq191 : 191 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => h191 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E hq3 hq5 hq7 hq1783 hq13 hq47 hq191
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
  have R : Reg P := ⟨hq5, hq7, hq1783, hq13, hq47, hq191⟩
  refine ds_41 C R ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hpN => ?_⟩
  · simp only [xs_41, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [ys_41, List.mem_singleton] at hy
    rw [hy]
    assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3e7_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.H3 :=
  OMA.P_Erdos1052_z3e7_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3.step_proof
