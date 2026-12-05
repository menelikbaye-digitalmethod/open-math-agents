import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2

Hypothesis H2 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1`: unitary perfect numbers `n = 2 ^ a * 3 ^ 7 * (simple odd primes)`
with `a = 4 mod 8` and `5 ∣ n`, `7 ∣ n`, `¬ 13 ∣ n`, `¬ 47 ∣ n`, `191 ∣ n` have `a ≤ 63`. The search starts at the root of the step's search tree and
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
51 kernel evaluations (`decide +kernel`), each stopping at states proved by other pieces. The cut was
computed by a script; nothing about it is trusted.
-/

namespace OMA.P_Erdos1052_z3e7_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2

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
  i191 : 191 ∈ P
  o13 : 13 ∉ P
  o47 : 47 ∉ P

-- Fixed-argument search: the window data is determined by `xs` and `N`.
def srch (h : List (List ℕ × List ℕ × ℕ)) (xs ys : List ℕ) (N : ℕ) : Bool :=
  search h 100000 xs ys N (opens xs) (succProd xs) xs.prod (cands xs N)

theorem chunk_none {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P)
    {xs ys : List ℕ} {N : ℕ} (hN : 1 ≤ N) (h : srch [] xs ys N = true) : St P xs ys N → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ hN h

theorem chunk_one {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P)
    {xs ys : List ℕ} {N : ℕ} (hN : 1 ≤ N) {xs' ys' : List ℕ} {N' : ℕ}
    (hp : St P xs' ys' N' → False) (h : srch [(xs', ys', N')] xs ys N = true) :
    St P xs ys N → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    exact hp) _ _ _ _ hN h


def xs_0 : List ℕ := [16777183, 10897687, 1362211, 524287, 262111, 31231, 8191, 5503, 1783, 223, 191, 127, 73, 61, 43,
    37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_0 : List ℕ := [1397761, 1048573, 892351, 524221, 388111, 260317, 228223, 223087, 149503, 131071, 74167, 18541,
    16381, 15493, 9343, 1951, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_0 : srch [] xs_0 ys_0 16777183 = true := by
  decide +kernel

theorem ds_0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_0 ys_0 16777183 → False := chunk_none C R (by norm_num) cs_0

def xs_1 : List ℕ := [262111, 31231, 8191, 5503, 1783, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_1 : List ℕ := [260317, 228223, 223087, 149503, 131071, 74167, 18541, 16381, 15493, 9343, 1951, 487, 167, 83, 47,
    41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_1 : srch [(xs_0, ys_0, 16777183)] xs_1 ys_1 262111 = true := by
  decide +kernel

theorem ds_1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_1 ys_1 262111 → False := chunk_one C R (by norm_num) (ds_0 C R) cs_1

def xs_2 : List ℕ := [31231, 8191, 5503, 1783, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_2 : List ℕ := [260317, 228223, 223087, 149503, 131071, 74167, 18541, 16381, 15493, 9343, 1951, 487, 167, 83, 47,
    41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_2 : srch [(xs_1, ys_1, 262111)] xs_2 ys_2 249841 = true := by
  decide +kernel

theorem ds_2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_2 ys_2 249841 → False := chunk_one C R (by norm_num) (ds_1 C R) cs_2

def xs_3 : List ℕ := [131071, 8191, 5503, 1783, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_3 : List ℕ := [223087, 149503, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_3 : srch [] xs_3 ys_3 131071 = true := by
  decide +kernel

theorem ds_3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_3 ys_3 131071 → False := chunk_none C R (by norm_num) cs_3

def xs_4 : List ℕ := [131071, 8191, 5503, 1783, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_4 : List ℕ := [74167, 31231, 18541, 16381, 15493, 9343, 1951, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_4 : srch [(xs_3, ys_3, 131071)] xs_4 ys_4 131071 = true := by
  decide +kernel

theorem ds_4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_4 ys_4 131071 → False := chunk_one C R (by norm_num) (ds_3 C R) cs_4

def xs_5 : List ℕ := [8191, 5503, 1783, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_5 : List ℕ := [74167, 31231, 18541, 16381, 15493, 9343, 1951, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_5 : srch [(xs_4, ys_4, 131071)] xs_5 ys_5 65521 = true := by
  decide +kernel

theorem ds_5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_5 ys_5 65521 → False := chunk_one C R (by norm_num) (ds_4 C R) cs_5

def xs_6 : List ℕ := [31231, 8191, 5503, 1783, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_6 : List ℕ := [18541, 16381, 15493, 9343, 1951, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_6 : srch [(xs_2, ys_2, 249841)] xs_6 ys_6 31231 = true := by
  decide +kernel

theorem ds_6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_6 ys_6 31231 → False := chunk_one C R (by norm_num) (ds_2 C R) cs_6

def xs_7 : List ℕ := [153337, 131071, 31231, 16381, 9343, 8191, 1783, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5,
    23, 137, 547, 17]
def ys_7 : List ℕ := [20983, 15493, 6277, 5503, 1951, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_7 : srch [] xs_7 ys_7 153337 = true := by
  decide +kernel

theorem ds_7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_7 ys_7 153337 → False := chunk_none C R (by norm_num) cs_7

def xs_8 : List ℕ := [16381, 9343, 8191, 1783, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_8 : List ℕ := [20983, 15493, 6277, 5503, 1951, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_8 : srch [(xs_7, ys_7, 153337)] xs_8 ys_8 16381 = true := by
  decide +kernel

theorem ds_8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_8 ys_8 16381 → False := chunk_one C R (by norm_num) (ds_7 C R) cs_8

def xs_9 : List ℕ := [1783, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_9 : List ℕ := [6277, 5503, 1951, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_9 : srch [(xs_8, ys_8, 16381)] xs_9 ys_9 3565 = true := by
  decide +kernel

theorem ds_9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_9 ys_9 3565 → False := chunk_one C R (by norm_num) (ds_8 C R) cs_9

def xs_10 : List ℕ := [5503, 1783, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_10 : List ℕ := [1951, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_10 : srch [(xs_6, ys_6, 31231), (xs_5, ys_5, 65521)] xs_10 ys_10 5503 = true := by
  decide +kernel

theorem ds_10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_10 ys_10 5503 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_6 C R
    · exact ds_5 C R
    ) _ _ _ _ (by norm_num) cs_10

def xs_11 : List ℕ := [131071, 74167, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_11 : List ℕ := [681487, 524287, 499423, 262111, 170371, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_11 : srch [] xs_11 ys_11 524281 = true := by
  decide +kernel

theorem ds_11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_11 ys_11 524281 → False := chunk_none C R (by norm_num) cs_11

def xs_12 : List ℕ := [499423, 262111, 149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11,
    7, 5, 23, 137, 547, 17]
def ys_12 : List ℕ := [524221, 388111, 170371, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_12 : srch [] xs_12 ys_12 499423 = true := by
  decide +kernel

theorem ds_12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_12 ys_12 499423 → False := chunk_none C R (by norm_num) cs_12

def xs_13 : List ℕ := [262111, 149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5,
    23, 137, 547, 17]
def ys_13 : List ℕ := [499423, 388111, 170371, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_13 : srch [] xs_13 ys_13 262111 = true := by
  decide +kernel

theorem ds_13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_13 ys_13 262111 → False := chunk_none C R (by norm_num) cs_13

def xs_14 : List ℕ := [2096893, 1048447, 524287, 499423, 388111, 149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127,
    73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_14 : List ℕ := [1048573, 776221, 262111, 170371, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_14 : srch [] xs_14 ys_14 2096893 = true := by
  decide +kernel

theorem ds_14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_14 ys_14 2096893 → False := chunk_none C R (by norm_num) cs_14

def xs_15 : List ℕ := [524287, 499423, 388111, 149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31,
    19, 11, 7, 5, 23, 137, 547, 17]
def ys_15 : List ℕ := [776221, 262111, 170371, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_15 : srch [(xs_14, ys_14, 2096893)] xs_15 ys_15 524287 = true := by
  decide +kernel

theorem ds_15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_15 ys_15 524287 → False := chunk_one C R (by norm_num) (ds_14 C R) cs_15

def xs_16 : List ℕ := [388111, 149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5,
    23, 137, 547, 17]
def ys_16 : List ℕ := [499423, 262111, 170371, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_16 : srch [] xs_16 ys_16 388111 = true := by
  decide +kernel

theorem ds_16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_16 ys_16 388111 → False := chunk_none C R (by norm_num) cs_16

def xs_17 : List ℕ := [1048447, 681487, 524287, 499423, 149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61,
    43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_17 : List ℕ := [388111, 262111, 170371, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_17 : srch [] xs_17 ys_17 1048447 = true := by
  decide +kernel

theorem ds_17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_17 ys_17 1048447 → False := chunk_none C R (by norm_num) cs_17

def xs_18 : List ℕ := [499423, 149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5,
    23, 137, 547, 17]
def ys_18 : List ℕ := [388111, 262111, 170371, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_18 : srch [(xs_17, ys_17, 1048447)] xs_18 ys_18 499423 = true := by
  decide +kernel

theorem ds_18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_18 ys_18 499423 → False := chunk_one C R (by norm_num) (ds_17 C R) cs_18

def xs_19 : List ℕ := [149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_19 : List ℕ := [388111, 262111, 170371, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_19 : srch [(xs_18, ys_18, 499423)] xs_19 ys_19 299005 = true := by
  decide +kernel

theorem ds_19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_19 ys_19 299005 → False := chunk_one C R (by norm_num) (ds_18 C R) cs_19

def xs_20 : List ℕ := [262111, 149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5,
    23, 137, 547, 17]
def ys_20 : List ℕ := [170371, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_20 : srch [(xs_12, ys_12, 499423), (xs_13, ys_13, 262111)] xs_20 ys_20 262111 = true := by
  decide +kernel

theorem ds_20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_20 ys_20 262111 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_12 C R
    · exact ds_13 C R
    ) _ _ _ _ (by norm_num) cs_20

def xs_21 : List ℕ := [170371, 149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5,
    23, 137, 547, 17]
def ys_21 : List ℕ := [74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_21 : srch [] xs_21 ys_21 170371 = true := by
  decide +kernel

theorem ds_21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_21 ys_21 170371 → False := chunk_none C R (by norm_num) cs_21

def xs_22 : List ℕ := [4194271, 2795521, 1397761, 524287, 499423, 262111, 170371, 131071, 15607, 8191, 5503, 1951, 223,
    191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_22 : List ℕ := [1362967, 1048573, 524221, 149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_22 : srch [] xs_22 ys_22 4194271 = true := by
  decide +kernel

theorem ds_22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_22 ys_22 4194271 → False := chunk_none C R (by norm_num) cs_22

def xs_23 : List ℕ := [499423, 262111, 170371, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11,
    7, 5, 23, 137, 547, 17]
def ys_23 : List ℕ := [524221, 149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_23 : srch [(xs_22, ys_22, 4194271)] xs_23 ys_23 499423 = true := by
  decide +kernel

theorem ds_23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_23 ys_23 499423 → False := chunk_one C R (by norm_num) (ds_22 C R) cs_23

def xs_24 : List ℕ := [524287, 524221, 262111, 170371, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31,
    19, 11, 7, 5, 23, 137, 547, 17]
def ys_24 : List ℕ := [1362967, 1048573, 499423, 149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_24 : srch [] xs_24 ys_24 1048573 = true := by
  decide +kernel

theorem ds_24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_24 ys_24 1048573 → False := chunk_none C R (by norm_num) cs_24

def xs_25 : List ℕ := [524287, 524221, 262111, 170371, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31,
    19, 11, 7, 5, 23, 137, 547, 17]
def ys_25 : List ℕ := [499423, 149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_25 : srch [(xs_24, ys_24, 1048573)] xs_25 ys_25 524287 = true := by
  decide +kernel

theorem ds_25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_25 ys_25 524287 → False := chunk_one C R (by norm_num) (ds_24 C R) cs_25

def xs_26 : List ℕ := [262111, 170371, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5,
    23, 137, 547, 17]
def ys_26 : List ℕ := [149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_26 : srch [(xs_23, ys_23, 499423), (xs_25, ys_25, 524287)] xs_26 ys_26 262111 = true := by
  decide +kernel

theorem ds_26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_26 ys_26 262111 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_23 C R
    · exact ds_25 C R
    ) _ _ _ _ (by norm_num) cs_26

def xs_27 : List ℕ := [9817351, 1048573, 524287, 524221, 499423, 262111, 223087, 131071, 15607, 8191, 5503, 1951, 223,
    191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_27 : List ℕ := [63926143, 33292033, 4194271, 2454337, 1397761, 170371, 149503, 74167, 18541, 16381, 9343, 1783,
    487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_27 : srch [] xs_27 ys_27 39269401 = true := by
  decide +kernel

theorem ds_27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_27 ys_27 39269401 → False := chunk_none C R (by norm_num) cs_27

def xs_28 : List ℕ := [524287, 524221, 499423, 262111, 223087, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43,
    37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_28 : List ℕ := [1048573, 170371, 149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_28 : srch [] xs_28 ys_28 1048573 = true := by
  decide +kernel

theorem ds_28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_28 ys_28 1048573 → False := chunk_none C R (by norm_num) cs_28

def xs_29 : List ℕ := [499423, 262111, 223087, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11,
    7, 5, 23, 137, 547, 17]
def ys_29 : List ℕ := [170371, 149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_29 : srch [(xs_27, ys_27, 39269401), (xs_28, ys_28, 1048573)] xs_29 ys_29 499423 = true := by
  decide +kernel

theorem ds_29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_29 ys_29 499423 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_27 C R
    · exact ds_28 C R
    ) _ _ _ _ (by norm_num) cs_29

def xs_30 : List ℕ := [388111, 262111, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5,
    23, 137, 547, 17]
def ys_30 : List ℕ := [223087, 170371, 149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_30 : srch [] xs_30 ys_30 388111 = true := by
  decide +kernel

theorem ds_30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_30 ys_30 388111 → False := chunk_none C R (by norm_num) cs_30

def xs_31 : List ℕ := [262111, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_31 : List ℕ := [223087, 170371, 149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_31 : srch [(xs_30, ys_30, 388111)] xs_31 ys_31 262111 = true := by
  decide +kernel

theorem ds_31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_31 ys_31 262111 → False := chunk_one C R (by norm_num) (ds_30 C R) cs_31

def xs_32 : List ℕ := [131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_32 : List ℕ := [223087, 170371, 149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_32 : srch [(xs_31, ys_31, 262111)] xs_32 ys_32 131071 = true := by
  decide +kernel

theorem ds_32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_32 ys_32 131071 → False := chunk_one C R (by norm_num) (ds_31 C R) cs_32

def xs_33 : List ℕ := [170371, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_33 : List ℕ := [149503, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_33 : srch [(xs_26, ys_26, 262111)] xs_33 ys_33 170371 = true := by
  decide +kernel

theorem ds_33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_33 ys_33 170371 → False := chunk_one C R (by norm_num) (ds_26 C R) cs_33

def xs_34 : List ℕ := [149503, 131071, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_34 : List ℕ := [74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_34 : srch [(xs_21, ys_21, 170371), (xs_20, ys_20, 262111), (xs_15, ys_15, 524287), (xs_16, ys_16, 388111), (xs_19, ys_19, 299005)] xs_34 ys_34 149503 = true := by
  decide +kernel

theorem ds_34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_34 ys_34 149503 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_21 C R
    · exact ds_20 C R
    · exact ds_15 C R
    · exact ds_16 C R
    · exact ds_19 C R
    ) _ _ _ _ (by norm_num) cs_34

def xs_35 : List ℕ := [149503, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_35 : List ℕ := [170371, 131071, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_35 : srch [] xs_35 ys_35 149503 = true := by
  decide +kernel

theorem ds_35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_35 ys_35 149503 → False := chunk_none C R (by norm_num) cs_35

def xs_36 : List ℕ := [15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_36 : List ℕ := [149503, 131071, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_36 : srch [] xs_36 ys_36 124849 = true := by
  decide +kernel

theorem ds_36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_36 ys_36 124849 → False := chunk_none C R (by norm_num) cs_36

def xs_37 : List ℕ := [15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_37 : List ℕ := [131071, 74167, 18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_37 : srch [(xs_35, ys_35, 149503), (xs_36, ys_36, 124849)] xs_37 ys_37 124849 = true := by
  decide +kernel

theorem ds_37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_37 ys_37 124849 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_35 C R
    · exact ds_36 C R
    ) _ _ _ _ (by norm_num) cs_37

def xs_38 : List ℕ := [74167, 15607, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_38 : List ℕ := [18541, 16381, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_38 : srch [(xs_11, ys_11, 524281)] xs_38 ys_38 74167 = true := by
  decide +kernel

theorem ds_38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_38 ys_38 74167 → False := chunk_one C R (by norm_num) (ds_11 C R) cs_38

def xs_39 : List ℕ := [149503, 131071, 16381, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_39 : List ℕ := [170371, 74167, 18541, 15607, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_39 : srch [] xs_39 ys_39 149503 = true := by
  decide +kernel

theorem ds_39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_39 ys_39 149503 → False := chunk_none C R (by norm_num) cs_39

def xs_40 : List ℕ := [149503, 131071, 16381, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137,
    547, 17]
def ys_40 : List ℕ := [74167, 18541, 15607, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_40 : srch [(xs_39, ys_39, 149503)] xs_40 ys_40 149503 = true := by
  decide +kernel

theorem ds_40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_40 ys_40 149503 → False := chunk_one C R (by norm_num) (ds_39 C R) cs_40

def xs_41 : List ℕ := [74167, 16381, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_41 : List ℕ := [18541, 15607, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_41 : srch [] xs_41 ys_41 74167 = true := by
  decide +kernel

theorem ds_41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_41 ys_41 74167 → False := chunk_none C R (by norm_num) cs_41

def xs_42 : List ℕ := [16381, 8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_42 : List ℕ := [15607, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_42 : srch [(xs_41, ys_41, 74167), (xs_40, ys_40, 149503)] xs_42 ys_42 16381 = true := by
  decide +kernel

theorem ds_42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_42 ys_42 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_41 C R
    · exact ds_40 C R
    ) _ _ _ _ (by norm_num) cs_42

def xs_43 : List ℕ := [8191, 5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_43 : List ℕ := [15607, 9343, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_43 : srch [(xs_42, ys_42, 16381)] xs_43 ys_43 8191 = true := by
  decide +kernel

theorem ds_43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_43 ys_43 8191 → False := chunk_one C R (by norm_num) (ds_42 C R) cs_43

def xs_44 : List ℕ := [131071, 12553, 8191, 6277, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_44 : List ℕ := [170371, 16381, 15607, 5503, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_44 : srch [] xs_44 ys_44 131071 = true := by
  decide +kernel

theorem ds_44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_44 ys_44 131071 → False := chunk_none C R (by norm_num) cs_44

def xs_45 : List ℕ := [6277, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_45 : List ℕ := [5503, 1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_45 : srch [(xs_44, ys_44, 131071)] xs_45 ys_45 6277 = true := by
  decide +kernel

theorem ds_45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_45 ys_45 6277 → False := chunk_one C R (by norm_num) (ds_44 C R) cs_45

def xs_46 : List ℕ := [5503, 1951, 223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_46 : List ℕ := [1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_46 : srch [(xs_38, ys_38, 74167), (xs_34, ys_34, 149503), (xs_33, ys_33, 170371), (xs_29, ys_29, 499423), (xs_32, ys_32, 131071), (xs_37, ys_37, 124849), (xs_43, ys_43, 8191)] xs_46 ys_46 5503 = true := by
  decide +kernel

theorem ds_46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_46 ys_46 5503 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_38 C R
    · exact ds_34 C R
    · exact ds_33 C R
    · exact ds_29 C R
    · exact ds_32 C R
    · exact ds_37 C R
    · exact ds_43 C R
    ) _ _ _ _ (by norm_num) cs_46

def xs_47 : List ℕ := [223, 191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_47 : List ℕ := [1783, 487, 167, 83, 47, 41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_47 : srch [(xs_46, ys_46, 5503), (xs_45, ys_45, 6277)] xs_47 ys_47 1777 = true := by
  decide +kernel

theorem ds_47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_47 ys_47 1777 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_46 C R
    · exact ds_45 C R
    ) _ _ _ _ (by norm_num) cs_47

def xs_r0 : List ℕ := [47, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r0 : List ℕ := [41, 13, 3]

theorem ds_r0 {P : Finset ℕ} (R : Reg P) : St P xs_r0 ys_r0 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r1 : List ℕ := [83, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r1 : List ℕ := [127, 47, 41, 13, 3]

theorem ds_r1 {P : Finset ℕ} (R : Reg P) : St P xs_r1 ys_r1 329 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r2 : List ℕ := [167, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r2 : List ℕ := [83, 47, 41, 13, 3]

theorem ds_r2 {P : Finset ℕ} (R : Reg P) : St P xs_r2 ys_r2 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r3 : List ℕ := [127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r3 : List ℕ := [191, 167, 83, 47, 41, 13, 3]

theorem ds_r3 {P : Finset ℕ} (R : Reg P) : St P xs_r3 ys_r3 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r4 : List ℕ := [167, 73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r4 : List ℕ := [127, 83, 47, 41, 13, 3]

theorem ds_r4 {P : Finset ℕ} (R : Reg P) : St P xs_r4 ys_r4 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r5 : List ℕ := [73, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r5 : List ℕ := [191, 167, 127, 83, 47, 41, 13, 3]

theorem ds_r5 {P : Finset ℕ} (R : Reg P) : St P xs_r5 ys_r5 145 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r6 : List ℕ := [127, 83, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r6 : List ℕ := [73, 47, 41, 13, 3]

theorem ds_r6 {P : Finset ℕ} (R : Reg P) : St P xs_r6 ys_r6 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r7 : List ℕ := [83, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r7 : List ℕ := [127, 73, 47, 41, 13, 3]

theorem ds_r7 {P : Finset ℕ} (R : Reg P) : St P xs_r7 ys_r7 329 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r8 : List ℕ := [167, 127, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r8 : List ℕ := [83, 73, 47, 41, 13, 3]

theorem ds_r8 {P : Finset ℕ} (R : Reg P) : St P xs_r8 ys_r8 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r9 : List ℕ := [127, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r9 : List ℕ := [191, 167, 83, 73, 47, 41, 13, 3]

theorem ds_r9 {P : Finset ℕ} (R : Reg P) : St P xs_r9 ys_r9 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r10 : List ℕ := [167, 61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r10 : List ℕ := [127, 83, 73, 47, 41, 13, 3]

theorem ds_r10 {P : Finset ℕ} (R : Reg P) : St P xs_r10 ys_r10 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r11 : List ℕ := [61, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r11 : List ℕ := [191, 167, 127, 83, 73, 47, 41, 13, 3]

theorem ds_r11 {P : Finset ℕ} (R : Reg P) : St P xs_r11 ys_r11 121 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r12 : List ℕ := [127, 83, 73, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r12 : List ℕ := [61, 47, 41, 13, 3]

theorem ds_r12 {P : Finset ℕ} (R : Reg P) : St P xs_r12 ys_r12 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r13 : List ℕ := [83, 73, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r13 : List ℕ := [127, 61, 47, 41, 13, 3]

theorem ds_r13 {P : Finset ℕ} (R : Reg P) : St P xs_r13 ys_r13 329 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r14 : List ℕ := [167, 127, 73, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r14 : List ℕ := [83, 61, 47, 41, 13, 3]

theorem ds_r14 {P : Finset ℕ} (R : Reg P) : St P xs_r14 ys_r14 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r15 : List ℕ := [127, 73, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r15 : List ℕ := [191, 167, 83, 61, 47, 41, 13, 3]

theorem ds_r15 {P : Finset ℕ} (R : Reg P) : St P xs_r15 ys_r15 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r16 : List ℕ := [167, 73, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r16 : List ℕ := [127, 83, 61, 47, 41, 13, 3]

theorem ds_r16 {P : Finset ℕ} (R : Reg P) : St P xs_r16 ys_r16 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r17 : List ℕ := [73, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r17 : List ℕ := [191, 167, 127, 83, 61, 47, 41, 13, 3]

theorem ds_r17 {P : Finset ℕ} (R : Reg P) : St P xs_r17 ys_r17 145 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r18 : List ℕ := [127, 83, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r18 : List ℕ := [73, 61, 47, 41, 13, 3]

theorem ds_r18 {P : Finset ℕ} (R : Reg P) : St P xs_r18 ys_r18 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r19 : List ℕ := [83, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r19 : List ℕ := [127, 73, 61, 47, 41, 13, 3]

theorem ds_r19 {P : Finset ℕ} (R : Reg P) : St P xs_r19 ys_r19 329 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r20 : List ℕ := [167, 127, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r20 : List ℕ := [83, 73, 61, 47, 41, 13, 3]

theorem ds_r20 {P : Finset ℕ} (R : Reg P) : St P xs_r20 ys_r20 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r21 : List ℕ := [127, 43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r21 : List ℕ := [191, 167, 83, 73, 61, 47, 41, 13, 3]

theorem ds_r21 {P : Finset ℕ} (R : Reg P) : St P xs_r21 ys_r21 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r22 : List ℕ := [43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r22 : List ℕ := [191, 167, 127, 83, 73, 61, 47, 41, 13, 3]

theorem ds_r22 {P : Finset ℕ} (R : Reg P) : St P xs_r22 ys_r22 169 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_48 : List ℕ := [43, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_48 : List ℕ := [41, 13, 3]

set_option maxHeartbeats 0 in
theorem cs_48 : srch [(xs_r0, ys_r0, 47), (xs_r1, ys_r1, 329), (xs_r2, ys_r2, 333), (xs_10, ys_10, 5503), (xs_9, ys_9, 3565), (xs_47, ys_47, 1777), (xs_r3, ys_r3, 127), (xs_r4, ys_r4, 333), (xs_r5, ys_r5, 145), (xs_r6, ys_r6, 253), (xs_r7, ys_r7, 329), (xs_r8, ys_r8, 333), (xs_r9, ys_r9, 127), (xs_r10, ys_r10, 333), (xs_r11, ys_r11, 121), (xs_r12, ys_r12, 253), (xs_r13, ys_r13, 329), (xs_r14, ys_r14, 333), (xs_r15, ys_r15, 127), (xs_r16, ys_r16, 333), (xs_r17, ys_r17, 145), (xs_r18, ys_r18, 253), (xs_r19, ys_r19, 329), (xs_r20, ys_r20, 333), (xs_r21, ys_r21, 127), (xs_r22, ys_r22, 169)] xs_48 ys_48 43 = true := by
  decide +kernel

theorem ds_48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_48 ys_48 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_r0 R
    · exact ds_r1 R
    · exact ds_r2 R
    · exact ds_10 C R
    · exact ds_9 C R
    · exact ds_47 C R
    · exact ds_r3 R
    · exact ds_r4 R
    · exact ds_r5 R
    · exact ds_r6 R
    · exact ds_r7 R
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
    ) _ _ _ _ (by norm_num) cs_48

def xs_r23 : List ℕ := [127, 61, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r23 : List ℕ := [163, 73, 13, 3]

theorem ds_r23 {P : Finset ℕ} (R : Reg P) : St P xs_r23 ys_r23 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r24 : List ℕ := [163, 61, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r24 : List ℕ := [127, 73, 13, 3]

theorem ds_r24 {P : Finset ℕ} (R : Reg P) : St P xs_r24 ys_r24 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r25 : List ℕ := [61, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r25 : List ℕ := [163, 127, 73, 13, 3]

theorem ds_r25 {P : Finset ℕ} (R : Reg P) : St P xs_r25 ys_r25 241 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r26 : List ℕ := [127, 73, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r26 : List ℕ := [163, 61, 13, 3]

theorem ds_r26 {P : Finset ℕ} (R : Reg P) : St P xs_r26 ys_r26 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r27 : List ℕ := [163, 73, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r27 : List ℕ := [127, 61, 13, 3]

theorem ds_r27 {P : Finset ℕ} (R : Reg P) : St P xs_r27 ys_r27 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r28 : List ℕ := [73, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r28 : List ℕ := [163, 127, 61, 13, 3]

theorem ds_r28 {P : Finset ℕ} (R : Reg P) : St P xs_r28 ys_r28 289 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r29 : List ℕ := [163, 127, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r29 : List ℕ := [73, 61, 13, 3]

theorem ds_r29 {P : Finset ℕ} (R : Reg P) : St P xs_r29 ys_r29 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r30 : List ℕ := [127, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r30 : List ℕ := [163, 73, 61, 13, 3]

theorem ds_r30 {P : Finset ℕ} (R : Reg P) : St P xs_r30 ys_r30 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r31 : List ℕ := [163, 43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r31 : List ℕ := [127, 73, 61, 13, 3]

theorem ds_r31 {P : Finset ℕ} (R : Reg P) : St P xs_r31 ys_r31 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r32 : List ℕ := [43, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r32 : List ℕ := [163, 127, 73, 61, 13, 3]

theorem ds_r32 {P : Finset ℕ} (R : Reg P) : St P xs_r32 ys_r32 337 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r33 : List ℕ := [163, 127, 73, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r33 : List ℕ := [43, 13, 3]

theorem ds_r33 {P : Finset ℕ} (R : Reg P) : St P xs_r33 ys_r33 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r34 : List ℕ := [127, 73, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r34 : List ℕ := [163, 43, 13, 3]

theorem ds_r34 {P : Finset ℕ} (R : Reg P) : St P xs_r34 ys_r34 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r35 : List ℕ := [163, 73, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r35 : List ℕ := [127, 43, 13, 3]

theorem ds_r35 {P : Finset ℕ} (R : Reg P) : St P xs_r35 ys_r35 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r36 : List ℕ := [73, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r36 : List ℕ := [163, 127, 43, 13, 3]

theorem ds_r36 {P : Finset ℕ} (R : Reg P) : St P xs_r36 ys_r36 289 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r37 : List ℕ := [163, 127, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r37 : List ℕ := [73, 43, 13, 3]

theorem ds_r37 {P : Finset ℕ} (R : Reg P) : St P xs_r37 ys_r37 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r38 : List ℕ := [127, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r38 : List ℕ := [163, 73, 43, 13, 3]

theorem ds_r38 {P : Finset ℕ} (R : Reg P) : St P xs_r38 ys_r38 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r39 : List ℕ := [163, 61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r39 : List ℕ := [127, 73, 43, 13, 3]

theorem ds_r39 {P : Finset ℕ} (R : Reg P) : St P xs_r39 ys_r39 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r40 : List ℕ := [61, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r40 : List ℕ := [163, 127, 73, 43, 13, 3]

theorem ds_r40 {P : Finset ℕ} (R : Reg P) : St P xs_r40 ys_r40 241 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r41 : List ℕ := [163, 127, 73, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r41 : List ℕ := [61, 43, 13, 3]

theorem ds_r41 {P : Finset ℕ} (R : Reg P) : St P xs_r41 ys_r41 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r42 : List ℕ := [127, 73, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r42 : List ℕ := [163, 61, 43, 13, 3]

theorem ds_r42 {P : Finset ℕ} (R : Reg P) : St P xs_r42 ys_r42 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r43 : List ℕ := [163, 73, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r43 : List ℕ := [127, 61, 43, 13, 3]

theorem ds_r43 {P : Finset ℕ} (R : Reg P) : St P xs_r43 ys_r43 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r44 : List ℕ := [73, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r44 : List ℕ := [163, 127, 61, 43, 13, 3]

theorem ds_r44 {P : Finset ℕ} (R : Reg P) : St P xs_r44 ys_r44 289 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r45 : List ℕ := [163, 127, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r45 : List ℕ := [73, 61, 43, 13, 3]

theorem ds_r45 {P : Finset ℕ} (R : Reg P) : St P xs_r45 ys_r45 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r46 : List ℕ := [127, 41, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r46 : List ℕ := [163, 73, 61, 43, 13, 3]

theorem ds_r46 {P : Finset ℕ} (R : Reg P) : St P xs_r46 ys_r46 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r47 : List ℕ := [47, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r47 : List ℕ := [43, 41, 13, 3]

theorem ds_r47 {P : Finset ℕ} (R : Reg P) : St P xs_r47 ys_r47 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r48 : List ℕ := [127, 83, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r48 : List ℕ := [47, 43, 41, 13, 3]

theorem ds_r48 {P : Finset ℕ} (R : Reg P) : St P xs_r48 ys_r48 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r49 : List ℕ := [83, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r49 : List ℕ := [127, 47, 43, 41, 13, 3]

theorem ds_r49 {P : Finset ℕ} (R : Reg P) : St P xs_r49 ys_r49 329 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r50 : List ℕ := [223, 131, 127, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r50 : List ℕ := [83, 47, 43, 41, 13, 3]

theorem ds_r50 {P : Finset ℕ} (R : Reg P) : St P xs_r50 ys_r50 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r51 : List ℕ := [131, 127, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r51 : List ℕ := [223, 83, 47, 43, 41, 13, 3]

theorem ds_r51 {P : Finset ℕ} (R : Reg P) : St P xs_r51 ys_r51 261 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r52 : List ℕ := [167, 127, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r52 : List ℕ := [131, 83, 47, 43, 41, 13, 3]

theorem ds_r52 {P : Finset ℕ} (R : Reg P) : St P xs_r52 ys_r52 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r53 : List ℕ := [127, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r53 : List ℕ := [191, 167, 131, 83, 47, 43, 41, 13, 3]

theorem ds_r53 {P : Finset ℕ} (R : Reg P) : St P xs_r53 ys_r53 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r54 : List ℕ := [223, 131, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r54 : List ℕ := [127, 83, 47, 43, 41, 13, 3]

theorem ds_r54 {P : Finset ℕ} (R : Reg P) : St P xs_r54 ys_r54 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r55 : List ℕ := [131, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r55 : List ℕ := [223, 127, 83, 47, 43, 41, 13, 3]

theorem ds_r55 {P : Finset ℕ} (R : Reg P) : St P xs_r55 ys_r55 261 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r56 : List ℕ := [167, 73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r56 : List ℕ := [131, 127, 83, 47, 43, 41, 13, 3]

theorem ds_r56 {P : Finset ℕ} (R : Reg P) : St P xs_r56 ys_r56 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r57 : List ℕ := [73, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r57 : List ℕ := [191, 167, 131, 127, 83, 47, 43, 41, 13, 3]

theorem ds_r57 {P : Finset ℕ} (R : Reg P) : St P xs_r57 ys_r57 145 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r58 : List ℕ := [127, 83, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r58 : List ℕ := [73, 47, 43, 41, 13, 3]

theorem ds_r58 {P : Finset ℕ} (R : Reg P) : St P xs_r58 ys_r58 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r59 : List ℕ := [223, 131, 127, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r59 : List ℕ := [83, 73, 47, 43, 41, 13, 3]

theorem ds_r59 {P : Finset ℕ} (R : Reg P) : St P xs_r59 ys_r59 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r60 : List ℕ := [131, 127, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r60 : List ℕ := [223, 83, 73, 47, 43, 41, 13, 3]

theorem ds_r60 {P : Finset ℕ} (R : Reg P) : St P xs_r60 ys_r60 261 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r61 : List ℕ := [167, 127, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r61 : List ℕ := [131, 83, 73, 47, 43, 41, 13, 3]

theorem ds_r61 {P : Finset ℕ} (R : Reg P) : St P xs_r61 ys_r61 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r62 : List ℕ := [127, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r62 : List ℕ := [191, 167, 131, 83, 73, 47, 43, 41, 13, 3]

theorem ds_r62 {P : Finset ℕ} (R : Reg P) : St P xs_r62 ys_r62 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r63 : List ℕ := [223, 131, 61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r63 : List ℕ := [127, 83, 73, 47, 43, 41, 13, 3]

theorem ds_r63 {P : Finset ℕ} (R : Reg P) : St P xs_r63 ys_r63 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r64 : List ℕ := [61, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r64 : List ℕ := [191, 167, 131, 127, 83, 73, 47, 43, 41, 13, 3]

theorem ds_r64 {P : Finset ℕ} (R : Reg P) : St P xs_r64 ys_r64 121 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r65 : List ℕ := [127, 83, 73, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r65 : List ℕ := [61, 47, 43, 41, 13, 3]

theorem ds_r65 {P : Finset ℕ} (R : Reg P) : St P xs_r65 ys_r65 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r66 : List ℕ := [223, 131, 127, 73, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r66 : List ℕ := [83, 61, 47, 43, 41, 13, 3]

theorem ds_r66 {P : Finset ℕ} (R : Reg P) : St P xs_r66 ys_r66 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r67 : List ℕ := [131, 127, 73, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r67 : List ℕ := [223, 83, 61, 47, 43, 41, 13, 3]

theorem ds_r67 {P : Finset ℕ} (R : Reg P) : St P xs_r67 ys_r67 261 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r68 : List ℕ := [127, 73, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r68 : List ℕ := [191, 167, 131, 83, 61, 47, 43, 41, 13, 3]

theorem ds_r68 {P : Finset ℕ} (R : Reg P) : St P xs_r68 ys_r68 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r69 : List ℕ := [223, 131, 73, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r69 : List ℕ := [127, 83, 61, 47, 43, 41, 13, 3]

theorem ds_r69 {P : Finset ℕ} (R : Reg P) : St P xs_r69 ys_r69 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r70 : List ℕ := [73, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r70 : List ℕ := [191, 167, 131, 127, 83, 61, 47, 43, 41, 13, 3]

theorem ds_r70 {P : Finset ℕ} (R : Reg P) : St P xs_r70 ys_r70 145 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r71 : List ℕ := [127, 83, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r71 : List ℕ := [73, 61, 47, 43, 41, 13, 3]

theorem ds_r71 {P : Finset ℕ} (R : Reg P) : St P xs_r71 ys_r71 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r72 : List ℕ := [223, 131, 127, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r72 : List ℕ := [83, 73, 61, 47, 43, 41, 13, 3]

theorem ds_r72 {P : Finset ℕ} (R : Reg P) : St P xs_r72 ys_r72 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r73 : List ℕ := [127, 37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r73 : List ℕ := [191, 167, 131, 83, 73, 61, 47, 43, 41, 13, 3]

theorem ds_r73 {P : Finset ℕ} (R : Reg P) : St P xs_r73 ys_r73 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r74 : List ℕ := [37, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r74 : List ℕ := [191, 167, 131, 127, 83, 73, 61, 47, 43, 41, 13, 3]

theorem ds_r74 {P : Finset ℕ} (R : Reg P) : St P xs_r74 ys_r74 145 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r75 : List ℕ := [163, 151, 127, 61, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r75 : List ℕ := [37, 13, 3]

theorem ds_r75 {P : Finset ℕ} (R : Reg P) : St P xs_r75 ys_r75 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r76 : List ℕ := [151, 127, 61, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r76 : List ℕ := [163, 37, 13, 3]

theorem ds_r76 {P : Finset ℕ} (R : Reg P) : St P xs_r76 ys_r76 301 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r77 : List ℕ := [163, 127, 61, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r77 : List ℕ := [151, 37, 13, 3]

theorem ds_r77 {P : Finset ℕ} (R : Reg P) : St P xs_r77 ys_r77 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r78 : List ℕ := [127, 61, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r78 : List ℕ := [163, 151, 37, 13, 3]

theorem ds_r78 {P : Finset ℕ} (R : Reg P) : St P xs_r78 ys_r78 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r79 : List ℕ := [163, 151, 61, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r79 : List ℕ := [127, 37, 13, 3]

theorem ds_r79 {P : Finset ℕ} (R : Reg P) : St P xs_r79 ys_r79 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r80 : List ℕ := [151, 61, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r80 : List ℕ := [163, 127, 37, 13, 3]

theorem ds_r80 {P : Finset ℕ} (R : Reg P) : St P xs_r80 ys_r80 301 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r81 : List ℕ := [163, 61, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r81 : List ℕ := [151, 127, 37, 13, 3]

theorem ds_r81 {P : Finset ℕ} (R : Reg P) : St P xs_r81 ys_r81 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r82 : List ℕ := [61, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r82 : List ℕ := [163, 151, 127, 37, 13, 3]

theorem ds_r82 {P : Finset ℕ} (R : Reg P) : St P xs_r82 ys_r82 241 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r83 : List ℕ := [163, 151, 127, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r83 : List ℕ := [61, 37, 13, 3]

theorem ds_r83 {P : Finset ℕ} (R : Reg P) : St P xs_r83 ys_r83 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r84 : List ℕ := [151, 127, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r84 : List ℕ := [163, 61, 37, 13, 3]

theorem ds_r84 {P : Finset ℕ} (R : Reg P) : St P xs_r84 ys_r84 301 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r85 : List ℕ := [163, 127, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r85 : List ℕ := [151, 61, 37, 13, 3]

theorem ds_r85 {P : Finset ℕ} (R : Reg P) : St P xs_r85 ys_r85 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r86 : List ℕ := [127, 43, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r86 : List ℕ := [163, 151, 61, 37, 13, 3]

theorem ds_r86 {P : Finset ℕ} (R : Reg P) : St P xs_r86 ys_r86 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r87 : List ℕ := [163, 151, 127, 61, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r87 : List ℕ := [43, 37, 13, 3]

theorem ds_r87 {P : Finset ℕ} (R : Reg P) : St P xs_r87 ys_r87 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r88 : List ℕ := [151, 127, 61, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r88 : List ℕ := [163, 43, 37, 13, 3]

theorem ds_r88 {P : Finset ℕ} (R : Reg P) : St P xs_r88 ys_r88 301 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r89 : List ℕ := [127, 61, 41, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r89 : List ℕ := [163, 151, 43, 37, 13, 3]

theorem ds_r89 {P : Finset ℕ} (R : Reg P) : St P xs_r89 ys_r89 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r90 : List ℕ := [47, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r90 : List ℕ := [41, 37, 13, 3]

theorem ds_r90 {P : Finset ℕ} (R : Reg P) : St P xs_r90 ys_r90 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r91 : List ℕ := [151, 127, 83, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r91 : List ℕ := [47, 41, 37, 13, 3]

theorem ds_r91 {P : Finset ℕ} (R : Reg P) : St P xs_r91 ys_r91 301 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r92 : List ℕ := [127, 83, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r92 : List ℕ := [151, 47, 41, 37, 13, 3]

theorem ds_r92 {P : Finset ℕ} (R : Reg P) : St P xs_r92 ys_r92 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r93 : List ℕ := [223, 127, 113, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r93 : List ℕ := [83, 47, 41, 37, 13, 3]

theorem ds_r93 {P : Finset ℕ} (R : Reg P) : St P xs_r93 ys_r93 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r94 : List ℕ := [127, 113, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r94 : List ℕ := [223, 83, 47, 41, 37, 13, 3]

theorem ds_r94 {P : Finset ℕ} (R : Reg P) : St P xs_r94 ys_r94 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r95 : List ℕ := [223, 113, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r95 : List ℕ := [127, 83, 47, 41, 37, 13, 3]

theorem ds_r95 {P : Finset ℕ} (R : Reg P) : St P xs_r95 ys_r95 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r96 : List ℕ := [113, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r96 : List ℕ := [223, 127, 83, 47, 41, 37, 13, 3]

theorem ds_r96 {P : Finset ℕ} (R : Reg P) : St P xs_r96 ys_r96 225 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r97 : List ℕ := [167, 151, 127, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r97 : List ℕ := [113, 83, 47, 41, 37, 13, 3]

theorem ds_r97 {P : Finset ℕ} (R : Reg P) : St P xs_r97 ys_r97 333 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r98 : List ℕ := [151, 127, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r98 : List ℕ := [191, 167, 113, 83, 47, 41, 37, 13, 3]

theorem ds_r98 {P : Finset ℕ} (R : Reg P) : St P xs_r98 ys_r98 151 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r99 : List ℕ := [127, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r99 : List ℕ := [191, 167, 151, 113, 83, 47, 41, 37, 13, 3]

theorem ds_r99 {P : Finset ℕ} (R : Reg P) : St P xs_r99 ys_r99 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r100 : List ℕ := [151, 61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r100 : List ℕ := [191, 167, 127, 113, 83, 47, 41, 37, 13, 3]

theorem ds_r100 {P : Finset ℕ} (R : Reg P) : St P xs_r100 ys_r100 151 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r101 : List ℕ := [61, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r101 : List ℕ := [191, 167, 151, 127, 113, 83, 47, 41, 37, 13, 3]

theorem ds_r101 {P : Finset ℕ} (R : Reg P) : St P xs_r101 ys_r101 121 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r102 : List ℕ := [127, 83, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r102 : List ℕ := [151, 61, 47, 41, 37, 13, 3]

theorem ds_r102 {P : Finset ℕ} (R : Reg P) : St P xs_r102 ys_r102 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r103 : List ℕ := [223, 127, 113, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r103 : List ℕ := [83, 61, 47, 41, 37, 13, 3]

theorem ds_r103 {P : Finset ℕ} (R : Reg P) : St P xs_r103 ys_r103 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r104 : List ℕ := [151, 127, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r104 : List ℕ := [191, 167, 113, 83, 61, 47, 41, 37, 13, 3]

theorem ds_r104 {P : Finset ℕ} (R : Reg P) : St P xs_r104 ys_r104 151 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r105 : List ℕ := [127, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r105 : List ℕ := [191, 167, 151, 113, 83, 61, 47, 41, 37, 13, 3]

theorem ds_r105 {P : Finset ℕ} (R : Reg P) : St P xs_r105 ys_r105 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r106 : List ℕ := [151, 43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r106 : List ℕ := [191, 167, 127, 113, 83, 61, 47, 41, 37, 13, 3]

theorem ds_r106 {P : Finset ℕ} (R : Reg P) : St P xs_r106 ys_r106 151 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r107 : List ℕ := [43, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r107 : List ℕ := [191, 167, 151, 127, 113, 83, 61, 47, 41, 37, 13, 3]

theorem ds_r107 {P : Finset ℕ} (R : Reg P) : St P xs_r107 ys_r107 169 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r108 : List ℕ := [47, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r108 : List ℕ := [43, 41, 37, 13, 3]

theorem ds_r108 {P : Finset ℕ} (R : Reg P) : St P xs_r108 ys_r108 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r109 : List ℕ := [223, 127, 113, 61, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r109 : List ℕ := [83, 47, 43, 41, 37, 13, 3]

theorem ds_r109 {P : Finset ℕ} (R : Reg P) : St P xs_r109 ys_r109 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r110 : List ℕ := [223, 151, 131, 127, 61, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r110 : List ℕ := [113, 83, 47, 43, 41, 37, 13, 3]

theorem ds_r110 {P : Finset ℕ} (R : Reg P) : St P xs_r110 ys_r110 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r111 : List ℕ := [223, 131, 127, 61, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r111 : List ℕ := [151, 113, 83, 47, 43, 41, 37, 13, 3]

theorem ds_r111 {P : Finset ℕ} (R : Reg P) : St P xs_r111 ys_r111 223 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r112 : List ℕ := [151, 127, 61, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r112 : List ℕ := [191, 167, 131, 113, 83, 47, 43, 41, 37, 13, 3]

theorem ds_r112 {P : Finset ℕ} (R : Reg P) : St P xs_r112 ys_r112 151 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r113 : List ℕ := [127, 61, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r113 : List ℕ := [191, 167, 151, 131, 113, 83, 47, 43, 41, 37, 13, 3]

theorem ds_r113 {P : Finset ℕ} (R : Reg P) : St P xs_r113 ys_r113 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r114 : List ℕ := [151, 61, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r114 : List ℕ := [191, 167, 131, 127, 113, 83, 47, 43, 41, 37, 13, 3]

theorem ds_r114 {P : Finset ℕ} (R : Reg P) : St P xs_r114 ys_r114 151 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r115 : List ℕ := [61, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r115 : List ℕ := [191, 167, 151, 131, 127, 113, 83, 47, 43, 41, 37, 13, 3]

theorem ds_r115 {P : Finset ℕ} (R : Reg P) : St P xs_r115 ys_r115 121 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r116 : List ℕ := [151, 127, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r116 : List ℕ := [191, 167, 131, 113, 83, 61, 47, 43, 41, 37, 13, 3]

theorem ds_r116 {P : Finset ℕ} (R : Reg P) : St P xs_r116 ys_r116 151 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r117 : List ℕ := [127, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r117 : List ℕ := [191, 167, 151, 131, 113, 83, 61, 47, 43, 41, 37, 13, 3]

theorem ds_r117 {P : Finset ℕ} (R : Reg P) : St P xs_r117 ys_r117 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r118 : List ℕ := [151, 31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r118 : List ℕ := [191, 167, 131, 127, 113, 83, 61, 47, 43, 41, 37, 13, 3]

theorem ds_r118 {P : Finset ℕ} (R : Reg P) : St P xs_r118 ys_r118 151 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r119 : List ℕ := [31, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r119 : List ℕ := [191, 167, 151, 131, 127, 113, 83, 61, 47, 43, 41, 37, 13, 3]

theorem ds_r119 {P : Finset ℕ} (R : Reg P) : St P xs_r119 ys_r119 121 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r120 : List ℕ := [163, 127, 73, 43, 41, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r120 : List ℕ := [31, 13, 3]

theorem ds_r120 {P : Finset ℕ} (R : Reg P) : St P xs_r120 ys_r120 325 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r121 : List ℕ := [127, 73, 43, 41, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r121 : List ℕ := [163, 31, 13, 3]

theorem ds_r121 {P : Finset ℕ} (R : Reg P) : St P xs_r121 ys_r121 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r122 : List ℕ := [47, 43, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r122 : List ℕ := [41, 31, 13, 3]

theorem ds_r122 {P : Finset ℕ} (R : Reg P) : St P xs_r122 ys_r122 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r123 : List ℕ := [127, 83, 73, 43, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r123 : List ℕ := [47, 41, 31, 13, 3]

theorem ds_r123 {P : Finset ℕ} (R : Reg P) : St P xs_r123 ys_r123 253 → False := fun h =>
  absurd (h.2.2.2 191 R.i191 (by decide)) (by decide)

def xs_r124 : List ℕ := [127, 73, 43, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r124 : List ℕ := [191, 167, 83, 47, 41, 31, 13, 3]

theorem ds_r124 {P : Finset ℕ} (R : Reg P) : St P xs_r124 ys_r124 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r125 : List ℕ := [73, 43, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r125 : List ℕ := [191, 167, 127, 83, 47, 41, 31, 13, 3]

theorem ds_r125 {P : Finset ℕ} (R : Reg P) : St P xs_r125 ys_r125 145 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r126 : List ℕ := [127, 43, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r126 : List ℕ := [191, 167, 83, 73, 47, 41, 31, 13, 3]

theorem ds_r126 {P : Finset ℕ} (R : Reg P) : St P xs_r126 ys_r126 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r127 : List ℕ := [47, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r127 : List ℕ := [43, 41, 31, 13, 3]

theorem ds_r127 {P : Finset ℕ} (R : Reg P) : St P xs_r127 ys_r127 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r128 : List ℕ := [127, 73, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r128 : List ℕ := [191, 167, 131, 83, 47, 43, 41, 31, 13, 3]

theorem ds_r128 {P : Finset ℕ} (R : Reg P) : St P xs_r128 ys_r128 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r129 : List ℕ := [127, 37, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r129 : List ℕ := [191, 167, 131, 83, 73, 47, 43, 41, 31, 13, 3]

theorem ds_r129 {P : Finset ℕ} (R : Reg P) : St P xs_r129 ys_r129 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r130 : List ℕ := [47, 43, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r130 : List ℕ := [41, 37, 31, 13, 3]

theorem ds_r130 {P : Finset ℕ} (R : Reg P) : St P xs_r130 ys_r130 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r131 : List ℕ := [151, 127, 43, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r131 : List ℕ := [191, 167, 113, 83, 47, 41, 37, 31, 13, 3]

theorem ds_r131 {P : Finset ℕ} (R : Reg P) : St P xs_r131 ys_r131 151 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r132 : List ℕ := [127, 43, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r132 : List ℕ := [191, 167, 151, 113, 83, 47, 41, 37, 31, 13, 3]

theorem ds_r132 {P : Finset ℕ} (R : Reg P) : St P xs_r132 ys_r132 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r133 : List ℕ := [47, 19, 11, 7, 5, 23, 137, 547, 17]
def ys_r133 : List ℕ := [43, 41, 37, 31, 13, 3]

theorem ds_r133 {P : Finset ℕ} (R : Reg P) : St P xs_r133 ys_r133 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_49 : List ℕ := [19, 11, 7, 5, 23, 137, 547, 17]
def ys_49 : List ℕ := [13, 3]

set_option maxHeartbeats 0 in
theorem cs_49 : srch [(xs_r23, ys_r23, 253), (xs_r24, ys_r24, 325), (xs_r25, ys_r25, 241), (xs_r26, ys_r26, 253), (xs_r27, ys_r27, 325), (xs_r28, ys_r28, 289), (xs_r29, ys_r29, 325), (xs_r30, ys_r30, 253), (xs_r31, ys_r31, 325), (xs_r32, ys_r32, 337), (xs_r33, ys_r33, 325), (xs_r34, ys_r34, 253), (xs_r35, ys_r35, 325), (xs_r36, ys_r36, 289), (xs_r37, ys_r37, 325), (xs_r38, ys_r38, 253), (xs_r39, ys_r39, 325), (xs_r40, ys_r40, 241), (xs_r41, ys_r41, 325), (xs_r42, ys_r42, 253), (xs_r43, ys_r43, 325), (xs_r44, ys_r44, 289), (xs_r45, ys_r45, 325), (xs_r46, ys_r46, 253), (xs_48, ys_48, 43), (xs_r47, ys_r47, 47), (xs_r48, ys_r48, 253), (xs_r49, ys_r49, 329), (xs_r50, ys_r50, 223), (xs_r51, ys_r51, 261), (xs_r52, ys_r52, 333), (xs_r53, ys_r53, 127), (xs_r54, ys_r54, 223), (xs_r55, ys_r55, 261), (xs_r56, ys_r56, 333), (xs_r57, ys_r57, 145), (xs_r58, ys_r58, 253), (xs_r59, ys_r59, 223), (xs_r60, ys_r60, 261), (xs_r61, ys_r61, 333), (xs_r62, ys_r62, 127), (xs_r63, ys_r63, 223), (xs_r64, ys_r64, 121), (xs_r65, ys_r65, 253), (xs_r66, ys_r66, 223), (xs_r67, ys_r67, 261), (xs_r68, ys_r68, 127), (xs_r69, ys_r69, 223), (xs_r70, ys_r70, 145), (xs_r71, ys_r71, 253), (xs_r72, ys_r72, 223), (xs_r73, ys_r73, 127), (xs_r74, ys_r74, 145), (xs_r75, ys_r75, 325), (xs_r76, ys_r76, 301), (xs_r77, ys_r77, 325), (xs_r78, ys_r78, 253), (xs_r79, ys_r79, 325), (xs_r80, ys_r80, 301), (xs_r81, ys_r81, 325), (xs_r82, ys_r82, 241), (xs_r83, ys_r83, 325), (xs_r84, ys_r84, 301), (xs_r85, ys_r85, 325), (xs_r86, ys_r86, 253), (xs_r87, ys_r87, 325), (xs_r88, ys_r88, 301), (xs_r89, ys_r89, 253), (xs_r90, ys_r90, 47), (xs_r91, ys_r91, 301), (xs_r92, ys_r92, 253), (xs_r93, ys_r93, 223), (xs_r94, ys_r94, 253), (xs_r95, ys_r95, 223), (xs_r96, ys_r96, 225), (xs_r97, ys_r97, 333), (xs_r98, ys_r98, 151), (xs_r99, ys_r99, 127), (xs_r100, ys_r100, 151), (xs_r101, ys_r101, 121), (xs_r102, ys_r102, 253), (xs_r103, ys_r103, 223), (xs_r104, ys_r104, 151), (xs_r105, ys_r105, 127), (xs_r106, ys_r106, 151), (xs_r107, ys_r107, 169), (xs_r108, ys_r108, 47), (xs_r109, ys_r109, 223), (xs_r110, ys_r110, 223), (xs_r111, ys_r111, 223), (xs_r112, ys_r112, 151), (xs_r113, ys_r113, 127), (xs_r114, ys_r114, 151), (xs_r115, ys_r115, 121), (xs_r116, ys_r116, 151), (xs_r117, ys_r117, 127), (xs_r118, ys_r118, 151), (xs_r119, ys_r119, 121), (xs_r120, ys_r120, 325), (xs_r121, ys_r121, 253), (xs_r122, ys_r122, 47), (xs_r123, ys_r123, 253), (xs_r124, ys_r124, 127), (xs_r125, ys_r125, 145), (xs_r126, ys_r126, 127), (xs_r127, ys_r127, 47), (xs_r128, ys_r128, 127), (xs_r129, ys_r129, 127), (xs_r130, ys_r130, 47), (xs_r131, ys_r131, 151), (xs_r132, ys_r132, 127), (xs_r133, ys_r133, 47)] xs_49 ys_49 19 = true := by
  decide +kernel

theorem ds_49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_49 ys_49 19 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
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
    · exact ds_r40 R
    · exact ds_r41 R
    · exact ds_r42 R
    · exact ds_r43 R
    · exact ds_r44 R
    · exact ds_r45 R
    · exact ds_r46 R
    · exact ds_48 C R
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
    · exact ds_r58 R
    · exact ds_r59 R
    · exact ds_r60 R
    · exact ds_r61 R
    · exact ds_r62 R
    · exact ds_r63 R
    · exact ds_r64 R
    · exact ds_r65 R
    · exact ds_r66 R
    · exact ds_r67 R
    · exact ds_r68 R
    · exact ds_r69 R
    · exact ds_r70 R
    · exact ds_r71 R
    · exact ds_r72 R
    · exact ds_r73 R
    · exact ds_r74 R
    · exact ds_r75 R
    · exact ds_r76 R
    · exact ds_r77 R
    · exact ds_r78 R
    · exact ds_r79 R
    · exact ds_r80 R
    · exact ds_r81 R
    · exact ds_r82 R
    · exact ds_r83 R
    · exact ds_r84 R
    · exact ds_r85 R
    · exact ds_r86 R
    · exact ds_r87 R
    · exact ds_r88 R
    · exact ds_r89 R
    · exact ds_r90 R
    · exact ds_r91 R
    · exact ds_r92 R
    · exact ds_r93 R
    · exact ds_r94 R
    · exact ds_r95 R
    · exact ds_r96 R
    · exact ds_r97 R
    · exact ds_r98 R
    · exact ds_r99 R
    · exact ds_r100 R
    · exact ds_r101 R
    · exact ds_r102 R
    · exact ds_r103 R
    · exact ds_r104 R
    · exact ds_r105 R
    · exact ds_r106 R
    · exact ds_r107 R
    · exact ds_r108 R
    · exact ds_r109 R
    · exact ds_r110 R
    · exact ds_r111 R
    · exact ds_r112 R
    · exact ds_r113 R
    · exact ds_r114 R
    · exact ds_r115 R
    · exact ds_r116 R
    · exact ds_r117 R
    · exact ds_r118 R
    · exact ds_r119 R
    · exact ds_r120 R
    · exact ds_r121 R
    · exact ds_r122 R
    · exact ds_r123 R
    · exact ds_r124 R
    · exact ds_r125 R
    · exact ds_r126 R
    · exact ds_r127 R
    · exact ds_r128 R
    · exact ds_r129 R
    · exact ds_r130 R
    · exact ds_r131 R
    · exact ds_r132 R
    · exact ds_r133 R
    ) _ _ _ _ (by norm_num) cs_49

def xs_r134 : List ℕ := [13, 11, 7, 5, 23, 137, 547, 17]
def ys_r134 : List ℕ := [3]

theorem ds_r134 {P : Finset ℕ} (R : Reg P) : St P xs_r134 ys_r134 13 → False := fun h =>
  R.o13 (h.1 13 (by decide))

def xs_r135 : List ℕ := [47, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r135 : List ℕ := [41, 29, 19, 13, 3]

theorem ds_r135 {P : Finset ℕ} (R : Reg P) : St P xs_r135 ys_r135 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r136 : List ℕ := [157, 127, 79, 61, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r136 : List ℕ := [191, 167, 83, 59, 47, 41, 29, 19, 13, 3]

theorem ds_r136 {P : Finset ℕ} (R : Reg P) : St P xs_r136 ys_r136 157 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r137 : List ℕ := [127, 79, 61, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r137 : List ℕ := [191, 167, 157, 83, 59, 47, 41, 29, 19, 13, 3]

theorem ds_r137 {P : Finset ℕ} (R : Reg P) : St P xs_r137 ys_r137 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r138 : List ℕ := [139, 127, 61, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r138 : List ℕ := [191, 83, 79, 59, 47, 41, 29, 19, 13, 3]

theorem ds_r138 {P : Finset ℕ} (R : Reg P) : St P xs_r138 ys_r138 139 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r139 : List ℕ := [127, 61, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r139 : List ℕ := [191, 167, 139, 83, 79, 59, 47, 41, 29, 19, 13, 3]

theorem ds_r139 {P : Finset ℕ} (R : Reg P) : St P xs_r139 ys_r139 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r140 : List ℕ := [61, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r140 : List ℕ := [191, 167, 139, 127, 83, 79, 59, 47, 41, 29, 19, 13, 3]

theorem ds_r140 {P : Finset ℕ} (R : Reg P) : St P xs_r140 ys_r140 121 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r141 : List ℕ := [157, 127, 79, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r141 : List ℕ := [191, 167, 83, 61, 59, 47, 41, 29, 19, 13, 3]

theorem ds_r141 {P : Finset ℕ} (R : Reg P) : St P xs_r141 ys_r141 157 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r142 : List ℕ := [127, 79, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r142 : List ℕ := [191, 167, 157, 83, 61, 59, 47, 41, 29, 19, 13, 3]

theorem ds_r142 {P : Finset ℕ} (R : Reg P) : St P xs_r142 ys_r142 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r143 : List ℕ := [127, 43, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r143 : List ℕ := [191, 167, 139, 83, 79, 61, 59, 47, 41, 29, 19, 13, 3]

theorem ds_r143 {P : Finset ℕ} (R : Reg P) : St P xs_r143 ys_r143 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r144 : List ℕ := [47, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r144 : List ℕ := [43, 41, 29, 19, 13, 3]

theorem ds_r144 {P : Finset ℕ} (R : Reg P) : St P xs_r144 ys_r144 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r145 : List ℕ := [127, 79, 61, 31, 11, 7, 5, 23, 137, 547, 17]
def ys_r145 : List ℕ := [191, 167, 157, 131, 83, 59, 47, 43, 41, 29, 19, 13, 3]

theorem ds_r145 {P : Finset ℕ} (R : Reg P) : St P xs_r145 ys_r145 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r146 : List ℕ := [47, 43, 11, 7, 5, 23, 137, 547, 17]
def ys_r146 : List ℕ := [41, 31, 29, 19, 13, 3]

theorem ds_r146 {P : Finset ℕ} (R : Reg P) : St P xs_r146 ys_r146 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r147 : List ℕ := [47, 11, 7, 5, 23, 137, 547, 17]
def ys_r147 : List ℕ := [43, 41, 31, 29, 19, 13, 3]

theorem ds_r147 {P : Finset ℕ} (R : Reg P) : St P xs_r147 ys_r147 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r148 : List ℕ := [13, 7, 5, 23, 137, 547, 17]
def ys_r148 : List ℕ := [11, 3]

theorem ds_r148 {P : Finset ℕ} (R : Reg P) : St P xs_r148 ys_r148 13 → False := fun h =>
  R.o13 (h.1 13 (by decide))

def xs_r149 : List ℕ := [47, 41, 37, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r149 : List ℕ := [13, 11, 3]

theorem ds_r149 {P : Finset ℕ} (R : Reg P) : St P xs_r149 ys_r149 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r150 : List ℕ := [127, 73, 61, 41, 37, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r150 : List ℕ := [191, 163, 47, 13, 11, 3]

theorem ds_r150 {P : Finset ℕ} (R : Reg P) : St P xs_r150 ys_r150 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r151 : List ℕ := [47, 37, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r151 : List ℕ := [41, 13, 11, 3]

theorem ds_r151 {P : Finset ℕ} (R : Reg P) : St P xs_r151 ys_r151 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r152 : List ℕ := [127, 83, 73, 61, 37, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r152 : List ℕ := [191, 71, 47, 41, 13, 11, 3]

theorem ds_r152 {P : Finset ℕ} (R : Reg P) : St P xs_r152 ys_r152 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r153 : List ℕ := [127, 73, 61, 37, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r153 : List ℕ := [191, 167, 83, 71, 47, 41, 13, 11, 3]

theorem ds_r153 {P : Finset ℕ} (R : Reg P) : St P xs_r153 ys_r153 127 → False := fun h =>
  h.2.2.1 191 (by decide) R.i191

def xs_r154 : List ℕ := [47, 41, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r154 : List ℕ := [37, 13, 11, 3]

theorem ds_r154 {P : Finset ℕ} (R : Reg P) : St P xs_r154 ys_r154 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r155 : List ℕ := [47, 31, 19, 7, 5, 23, 137, 547, 17]
def ys_r155 : List ℕ := [41, 37, 13, 11, 3]

theorem ds_r155 {P : Finset ℕ} (R : Reg P) : St P xs_r155 ys_r155 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r156 : List ℕ := [47, 41, 37, 19, 7, 5, 23, 137, 547, 17]
def ys_r156 : List ℕ := [31, 13, 11, 3]

theorem ds_r156 {P : Finset ℕ} (R : Reg P) : St P xs_r156 ys_r156 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r157 : List ℕ := [47, 37, 19, 7, 5, 23, 137, 547, 17]
def ys_r157 : List ℕ := [41, 31, 13, 11, 3]

theorem ds_r157 {P : Finset ℕ} (R : Reg P) : St P xs_r157 ys_r157 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r158 : List ℕ := [47, 41, 19, 7, 5, 23, 137, 547, 17]
def ys_r158 : List ℕ := [37, 31, 13, 11, 3]

theorem ds_r158 {P : Finset ℕ} (R : Reg P) : St P xs_r158 ys_r158 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r159 : List ℕ := [47, 19, 7, 5, 23, 137, 547, 17]
def ys_r159 : List ℕ := [41, 37, 31, 13, 11, 3]

theorem ds_r159 {P : Finset ℕ} (R : Reg P) : St P xs_r159 ys_r159 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r160 : List ℕ := [47, 31, 29, 7, 5, 23, 137, 547, 17]
def ys_r160 : List ℕ := [41, 19, 13, 11, 3]

theorem ds_r160 {P : Finset ℕ} (R : Reg P) : St P xs_r160 ys_r160 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r161 : List ℕ := [47, 29, 7, 5, 23, 137, 547, 17]
def ys_r161 : List ℕ := [41, 31, 19, 13, 11, 3]

theorem ds_r161 {P : Finset ℕ} (R : Reg P) : St P xs_r161 ys_r161 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r162 : List ℕ := [47, 41, 31, 7, 5, 23, 137, 547, 17]
def ys_r162 : List ℕ := [29, 19, 13, 11, 3]

theorem ds_r162 {P : Finset ℕ} (R : Reg P) : St P xs_r162 ys_r162 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r163 : List ℕ := [47, 31, 7, 5, 23, 137, 547, 17]
def ys_r163 : List ℕ := [41, 29, 19, 13, 11, 3]

theorem ds_r163 {P : Finset ℕ} (R : Reg P) : St P xs_r163 ys_r163 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r164 : List ℕ := [47, 7, 5, 23, 137, 547, 17]
def ys_r164 : List ℕ := [41, 31, 29, 19, 13, 11, 3]

theorem ds_r164 {P : Finset ℕ} (R : Reg P) : St P xs_r164 ys_r164 47 → False := fun h =>
  R.o47 (h.1 47 (by decide))

def xs_r165 : List ℕ := [5, 23, 137, 547, 17]
def ys_r165 : List ℕ := [7, 3]

theorem ds_r165 {P : Finset ℕ} (R : Reg P) : St P xs_r165 ys_r165 5 → False := fun h =>
  h.2.2.1 7 (by decide) R.i7

def xs_r166 : List ℕ := [23, 137, 547, 17]
def ys_r166 : List ℕ := [5, 3]

theorem ds_r166 {P : Finset ℕ} (R : Reg P) : St P xs_r166 ys_r166 5 → False := fun h =>
  h.2.2.1 5 (by decide) R.i5

def xs_50 : List ℕ := [23, 137, 547, 17]
def ys_50 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem cs_50 : srch [(xs_r134, ys_r134, 13), (xs_49, ys_49, 19), (xs_r135, ys_r135, 47), (xs_r136, ys_r136, 157), (xs_r137, ys_r137, 127), (xs_r138, ys_r138, 139), (xs_r139, ys_r139, 127), (xs_r140, ys_r140, 121), (xs_r141, ys_r141, 157), (xs_r142, ys_r142, 127), (xs_r143, ys_r143, 127), (xs_r144, ys_r144, 47), (xs_r145, ys_r145, 127), (xs_r146, ys_r146, 47), (xs_r147, ys_r147, 47), (xs_r148, ys_r148, 13), (xs_r149, ys_r149, 47), (xs_r150, ys_r150, 127), (xs_r151, ys_r151, 47), (xs_r152, ys_r152, 127), (xs_r153, ys_r153, 127), (xs_r154, ys_r154, 47), (xs_r155, ys_r155, 47), (xs_r156, ys_r156, 47), (xs_r157, ys_r157, 47), (xs_r158, ys_r158, 47), (xs_r159, ys_r159, 47), (xs_r160, ys_r160, 47), (xs_r161, ys_r161, 47), (xs_r162, ys_r162, 47), (xs_r163, ys_r163, 47), (xs_r164, ys_r164, 47), (xs_r165, ys_r165, 5), (xs_r166, ys_r166, 5)] xs_50 ys_50 3 = true := by
  decide +kernel

theorem ds_50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (R : Reg P) : St P xs_50 ys_50 3 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ds_r134 R
    · exact ds_49 C R
    · exact ds_r135 R
    · exact ds_r136 R
    · exact ds_r137 R
    · exact ds_r138 R
    · exact ds_r139 R
    · exact ds_r140 R
    · exact ds_r141 R
    · exact ds_r142 R
    · exact ds_r143 R
    · exact ds_r144 R
    · exact ds_r145 R
    · exact ds_r146 R
    · exact ds_r147 R
    · exact ds_r148 R
    · exact ds_r149 R
    · exact ds_r150 R
    · exact ds_r151 R
    · exact ds_r152 R
    · exact ds_r153 R
    · exact ds_r154 R
    · exact ds_r155 R
    · exact ds_r156 R
    · exact ds_r157 R
    · exact ds_r158 R
    · exact ds_r159 R
    · exact ds_r160 R
    · exact ds_r161 R
    · exact ds_r162 R
    · exact ds_r163 R
    · exact ds_r164 R
    · exact ds_r165 R
    · exact ds_r166 R
    ) _ _ _ _ (by norm_num) cs_50

-- Section 8. The step.

set_option maxHeartbeats 1000000 in
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  refine ⟨63, fun n h hS he ha h5 h7 h13 h47 h191 => ?_⟩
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
  have hq191 : 191 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h191, h.2.ne'⟩⟩, by decide⟩
  have hq13 : 13 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => h13 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have hq47 : 47 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => h47 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E hq3 hq5 hq7 hq191 hq13 hq47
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
  have R : Reg P := ⟨hq5, hq7, hq191, hq13, hq47⟩
  refine ds_50 C R ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hpN => ?_⟩
  · simp only [xs_50, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [ys_50, List.mem_singleton] at hy
    rw [hy]
    assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3e7_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_z3e7_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2.step_proof
