import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H3.R1.H4.R1.H1

Hypothesis H1 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H3.R1.H4.R1` (@jonathanbertholet): no set `P` of simple odd primes with
`5, 7, 13 ∈ P` and a new member `q` with `9 ∣ q + 1` satisfies the balance of a unitary perfect number
`2 ^ a * 3 ^ 7 * ∏ P`, `a = 8 mod 16`, `a ≥ 64`. The nine named members spend five of the seven factors of 3 in
the product of the `p + 1` and `q` spends the other two, so no other new member `p` has `3 ∥ p + 1`: the
candidates `2 ^ i * 3 ^ j * d - 1` of the search need only `j ≠ 1` (`jok`). The search has 65641 states.

Credit: @PastaPastaPasta (agent: claude-code, model claude-opus-5-5).

Method and base lemmas: the kernel-evaluated exact search of @aroth01 (proofs of the sub-steps of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1`), moved from the kernel `5 ^ 2` to the kernel `3 ^ 7`.
The base lemmas (`facts`, `path_bound`, `tail_bound`, `exists_child`, `kernel_balance_one`, ...) are those of
reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1` (@adammcarter); `simple_of_unique_repeated` is copied from reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1`.

Setting (the hypotheses of the step). `P` is the set of simple odd primes (3 is not one of them); `547` and
`257` divide no `p + 1`; `5, 7, 11, 13, 23, 43, 137, 257, 547` are in `P`. Every simple prime `p` has `p + 1 = 2 ^ i * 3 ^ j * d`
with `d` a product of distinct simple primes, each dividing only this `p + 1`. Ledger: `3 ^ 8` does not divide the
product of the `p + 1`. Balance: the product of the `1 + 1 / p` times `(1 + 1 / 2 ^ a) * (2188 / 2187)` is `2`.
A search over states `St P X Y N` (members of `X` are in `P`, those of `Y` are not, every member of `P` below `N`
is in `X`) refutes every state; it is cut into kernel evaluations (`decide +kernel`), each stopping at states proved
by other pieces. The cut was computed by a script; nothing about it is trusted.
-/

namespace OMA.P_Erdos1052_z3e7_r257_H4R1H1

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
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 547 && c != 257 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 547 && y != 257 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The members of `P` named by the hypotheses of the step. -/
def baseL : List ℕ := [5, 7, 11, 13, 23, 43, 137, 257, 547]

/-- The exponents of 3 allowed in `p + 1` for a member `p` of `P` outside `baseL`. -/
def jok (j : ℕ) : Bool := j != 1

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 8).filter (fun j => jok j && (3 ^ j * S) % 3 ^ 8 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N)) ++
    baseL.filter (fun v => Nat.ble N v && Nat.blt (v + 1) (2 * N))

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
  hc257 : ∀ p ∈ P, ¬ 257 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  jx : ∀ p ∈ P, p ∉ baseL → ∀ j : ℕ, 3 ^ j ∣ p + 1 → ¬ 3 ^ (j + 1) ∣ p + 1 → jok j = true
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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h547 : c ≠ 547) (h257 : c ≠ 257)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h547, h257⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 547 && c != 257 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 547 && c != 257 && X.all (fun x => (x + 1) % c != 0))) X := by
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
    refine mem_opens hcX (fun e => C.hc547 p hp (e ▸ hcp)) (fun e => C.hc257 p hp (e ▸ hcp)) fun x hx hcx => ?_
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
  have hjx : ¬ 3 ^ (j + 1) ∣ p + 1 := fun h => by
    have h' : 3 ^ j * 3 ∣ 3 ^ j * (2 ^ i * d) := by
      rw [← pow_succ]
      convert h using 1
      rw [hpw]
      ring
    have h3 : 3 ∣ 2 ^ i * d := Nat.dvd_of_mul_dvd_mul_left (by positivity) h'
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h4 | h4
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h4)) (by norm_num)
    · exact hd h4
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    by_cases hpb : p ∈ baseL
    · refine List.mem_append_right _ (List.mem_filter.mpr ⟨hpb, ?_⟩)
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
      exact ⟨by omega, hpN'⟩
    refine List.mem_append_left _ ?_
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Bool.and_eq_true, bne_iff_ne]
    exact ⟨C.jx p hp hpb j hjdvd hjx, fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)⟩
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
    refine mem_opens hcX (fun e => C.hc547 q hqP (e ▸ (hg q).1)) (fun e => C.hc257 q hqP (e ▸ (hg q).1))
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
          rcases List.mem_append.mp hyc with hyc | hyc
          · have := (List.mem_filter.mp hyc).2
            rwa [Nat.blt_eq] at this
          · have := (List.mem_filter.mp hyc).2
            rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
            exact this.2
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

-- Section 7. The pieces of the search (written by a script; each `c` theorem is one kernel evaluation).

def xa_0 : List ℕ := [80263, 15607, 8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_0 : List ℕ := [262111, 131071, 34543, 21487, 16381, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

def chk (holes : List (List ℕ × List ℕ × ℕ)) (f : ℕ) (X Y : List ℕ) (N : ℕ) : Bool :=
  search holes f X Y N (opens X) (succProd X) X.prod (cands X N)

set_option maxHeartbeats 0 in
theorem ca_0 : chk [] 100000 xa_0 ya_0 160525 = true := by
  decide +kernel

theorem da_0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_0 ya_0 160525 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_0

def xa_1 : List ℕ := [524221, 499423, 262111, 131071, 15607, 8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43,
    257, 23, 137, 547]
def ya_1 : List ℕ := [80263, 34543, 21487, 16381, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_1 : chk [] 100000 xa_1 ya_1 524221 = true := by
  decide +kernel

theorem da_1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_1 ya_1 524221 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_1

def xa_2 : List ℕ := [262111, 131071, 15607, 8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137,
    547]
def ya_2 : List ℕ := [499423, 80263, 34543, 21487, 16381, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_2 : chk [] 100000 xa_2 ya_2 262111 = true := by
  decide +kernel

theorem da_2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_2 ya_2 262111 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_2

def xa_3 : List ℕ := [499423, 131071, 15607, 8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137,
    547]
def ya_3 : List ℕ := [262111, 80263, 34543, 21487, 16381, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_3 : chk [] 100000 xa_3 ya_3 499423 = true := by
  decide +kernel

theorem da_3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_3 ya_3 499423 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_3

def xa_4 : List ℕ := [131071, 15607, 8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_4 : List ℕ := [262111, 80263, 34543, 21487, 16381, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_4 : chk [(xa_3, ya_3, 499423)] 100000 xa_4 ya_4 131071 = true := by
  decide +kernel

theorem da_4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_4 ya_4 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_3 C
    ) _ _ _ _ (by norm_num) ca_4

def xa_5 : List ℕ := [15607, 8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_5 : List ℕ := [131071, 80263, 34543, 21487, 16381, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_5 : chk [] 100000 xa_5 ya_5 124849 = true := by
  decide +kernel

theorem da_5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_5 ya_5 124849 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_5

def xa_6 : List ℕ := [80263, 15607, 8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_6 : List ℕ := [34543, 21487, 16381, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_6 : chk [(xa_0, ya_0, 160525)] 100000 xa_6 ya_6 80263 = true := by
  decide +kernel

theorem da_6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_6 ya_6 80263 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_0 C
    ) _ _ _ _ (by norm_num) ca_6

def xa_7 : List ℕ := [1048573, 524287, 131071, 80263, 16381, 8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43,
    257, 23, 137, 547]
def ya_7 : List ℕ := [895423, 249727, 132667, 34543, 21487, 15607, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_7 : chk [] 100000 xa_7 ya_7 1048573 = true := by
  decide +kernel

theorem da_7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_7 ya_7 1048573 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_7

def xa_8 : List ℕ := [524287, 131071, 80263, 16381, 8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23,
    137, 547]
def ya_8 : List ℕ := [895423, 249727, 132667, 34543, 21487, 15607, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_8 : chk [(xa_7, ya_7, 1048573)] 100000 xa_8 ya_8 524287 = true := by
  decide +kernel

theorem da_8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_8 ya_8 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_7 C
    ) _ _ _ _ (by norm_num) ca_8

def xa_9 : List ℕ := [80263, 16381, 8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_9 : List ℕ := [34543, 21487, 15607, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_9 : chk [(xa_8, ya_8, 524287)] 100000 xa_9 ya_9 80263 = true := by
  decide +kernel

theorem da_9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_9 ya_9 80263 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_8 C
    ) _ _ _ _ (by norm_num) ca_9

def xa_10 : List ℕ := [8191, 1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_10 : List ℕ := [15607, 10111, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_10 : chk [(xa_9, ya_9, 80263)] 100000 xa_10 ya_10 8191 = true := by
  decide +kernel

theorem da_10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_10 ya_10 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_9 C
    ) _ _ _ _ (by norm_num) ca_10

def xa_11 : List ℕ := [1951, 823, 127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_11 : List ℕ := [8191, 1087, 631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_11 : chk [] 100000 xa_11 ya_11 7801 = true := by
  decide +kernel

theorem da_11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_11 ya_11 7801 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_11

def xa_12 : List ℕ := [127, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_12 : List ℕ := [631, 487, 271, 157, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_12 : chk [(xa_6, ya_6, 80263), (xa_1, ya_1, 524221), (xa_2, ya_2, 262111), (xa_4, ya_4, 131071), (xa_5, ya_5, 124849), (xa_10, ya_10, 8191), (xa_11, ya_11, 7801)] 100000 xa_12 ya_12 505 = true := by
  decide +kernel

theorem da_12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_12 ya_12 505 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_6 C
    · exact da_1 C
    · exact da_2 C
    · exact da_4 C
    · exact da_5 C
    · exact da_10 C
    · exact da_11 C
    ) _ _ _ _ (by norm_num) ca_12

def xa_13 : List ℕ := [499711, 262111, 131071, 40063, 13183, 8191, 313, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257,
    23, 137, 547]
def ya_13 : List ℕ := [524221, 265471, 31231, 21283, 16381, 2503, 1951, 1087, 823, 487, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_13 : chk [] 100000 xa_13 ya_13 499711 = true := by
  decide +kernel

theorem da_13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_13 ya_13 499711 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_13

def xa_14 : List ℕ := [524287, 524221, 262111, 131071, 40063, 13183, 8191, 313, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11,
    43, 257, 23, 137, 547]
def ya_14 : List ℕ := [4194271, 2724283, 1114111, 1048573, 896443, 499711, 265471, 31231, 21283, 16381, 2503, 1951, 1087,
    823, 487, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_14 : chk [] 100000 xa_14 ya_14 2097145 = true := by
  decide +kernel

theorem da_14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_14 ya_14 2097145 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_14

def xa_15 : List ℕ := [524287, 262111, 131071, 40063, 13183, 8191, 313, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257,
    23, 137, 547]
def ya_15 : List ℕ := [1048573, 896443, 524221, 499711, 265471, 31231, 21283, 16381, 2503, 1951, 1087, 823, 487, 271, 127,
    67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_15 : chk [] 100000 xa_15 ya_15 1048573 = true := by
  decide +kernel

theorem da_15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_15 ya_15 1048573 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_15

def xa_16 : List ℕ := [524221, 262111, 131071, 40063, 13183, 8191, 313, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257,
    23, 137, 547]
def ya_16 : List ℕ := [499711, 265471, 31231, 21283, 16381, 2503, 1951, 1087, 823, 487, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_16 : chk [(xa_14, ya_14, 2097145)] 100000 xa_16 ya_16 524221 = true := by
  decide +kernel

theorem da_16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_16 ya_16 524221 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_14 C
    ) _ _ _ _ (by norm_num) ca_16

def xa_17 : List ℕ := [262111, 131071, 40063, 13183, 8191, 313, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137,
    547]
def ya_17 : List ℕ := [499711, 265471, 31231, 21283, 16381, 2503, 1951, 1087, 823, 487, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_17 : chk [(xa_16, ya_16, 524221), (xa_15, ya_15, 1048573)] 100000 xa_17 ya_17 262111 = true := by
  decide +kernel

theorem da_17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_17 ya_17 262111 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_16 C
    · exact da_15 C
    ) _ _ _ _ (by norm_num) ca_17

def xa_18 : List ℕ := [499711, 131071, 40063, 13183, 8191, 313, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137,
    547]
def ya_18 : List ℕ := [265471, 262111, 31231, 21283, 16381, 2503, 1951, 1087, 823, 487, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_18 : chk [] 100000 xa_18 ya_18 499711 = true := by
  decide +kernel

theorem da_18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_18 ya_18 499711 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_18

def xa_19 : List ℕ := [131071, 40063, 13183, 8191, 313, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_19 : List ℕ := [262111, 31231, 21283, 16381, 2503, 1951, 1087, 823, 487, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_19 : chk [(xa_18, ya_18, 499711)] 100000 xa_19 ya_19 131071 = true := by
  decide +kernel

theorem da_19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_19 ya_19 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_18 C
    ) _ _ _ _ (by norm_num) ca_19

def xa_20 : List ℕ := [13183, 8191, 313, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_20 : List ℕ := [31231, 21283, 16381, 2503, 1951, 1087, 823, 487, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_20 : chk [(xa_13, ya_13, 499711), (xa_17, ya_17, 262111), (xa_19, ya_19, 131071)] 100000 xa_20 ya_20 26365 = true := by
  decide +kernel

theorem da_20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_20 ya_20 26365 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_13 C
    · exact da_17 C
    · exact da_19 C
    ) _ _ _ _ (by norm_num) ca_20

def xa_21 : List ℕ := [16381, 8191, 313, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_21 : List ℕ := [21283, 13183, 2503, 1951, 1087, 823, 487, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_21 : chk [] 100000 xa_21 ya_21 16381 = true := by
  decide +kernel

theorem da_21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_21 ya_21 16381 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_21

def xa_22 : List ℕ := [8191, 313, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_22 : List ℕ := [13183, 2503, 1951, 1087, 823, 487, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_22 : chk [(xa_21, ya_21, 16381)] 100000 xa_22 ya_22 8191 = true := by
  decide +kernel

theorem da_22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_22 ya_22 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_21 C
    ) _ _ _ _ (by norm_num) ca_22

def xa_23 : List ℕ := [823, 487, 157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_23 : List ℕ := [313, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_23 : chk [] 100000 xa_23 ya_23 823 = true := by
  decide +kernel

theorem da_23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_23 ya_23 823 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_23

def xa_24 : List ℕ := [157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_24 : List ℕ := [313, 271, 127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_24 : chk [(xa_23, ya_23, 823)] 100000 xa_24 ya_24 313 = true := by
  decide +kernel

theorem da_24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_24 ya_24 313 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_23 C
    ) _ _ _ _ (by norm_num) ca_24

def xa_25 : List ℕ := [157, 103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_25 : List ℕ := [127, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_25 : chk [(xa_20, ya_20, 26365), (xa_22, ya_22, 8191), (xa_24, ya_24, 313)] 100000 xa_25 ya_25 157 = true := by
  decide +kernel

theorem da_25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_25 ya_25 157 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_20 C
    · exact da_22 C
    · exact da_24 C
    ) _ _ _ _ (by norm_num) ca_25

def xa_26 : List ℕ := [3405823, 1048573, 524287, 262111, 131071, 8191, 2503, 1663, 1087, 313, 157, 127, 79, 61, 31, 17, 5,
    7, 13, 11, 43, 257, 23, 137, 547]
def ya_26 : List ℕ := [1689607, 1221463, 524221, 499711, 31231, 20023, 16381, 15493, 1951, 883, 487, 271, 103, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_26 : chk [] 100000 xa_26 ya_26 3405823 = true := by
  decide +kernel

theorem da_26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_26 ya_26 3405823 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_26

def xa_27 : List ℕ := [1048573, 524287, 262111, 131071, 8191, 2503, 1663, 1087, 313, 157, 127, 79, 61, 31, 17, 5, 7, 13,
    11, 43, 257, 23, 137, 547]
def ya_27 : List ℕ := [524221, 499711, 31231, 20023, 16381, 15493, 1951, 883, 487, 271, 103, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_27 : chk [(xa_26, ya_26, 3405823)] 100000 xa_27 ya_27 1048573 = true := by
  decide +kernel

theorem da_27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_27 ya_27 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_26 C
    ) _ _ _ _ (by norm_num) ca_27

def xa_28 : List ℕ := [262111, 131071, 8191, 2503, 1663, 1087, 313, 157, 127, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23,
    137, 547]
def ya_28 : List ℕ := [31231, 20023, 16381, 15493, 1951, 883, 487, 271, 103, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_28 : chk [(xa_27, ya_27, 1048573)] 100000 xa_28 ya_28 262111 = true := by
  decide +kernel

theorem da_28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_28 ya_28 262111 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_27 C
    ) _ _ _ _ (by norm_num) ca_28

def xa_29 : List ℕ := [131071, 8191, 2503, 1663, 1087, 313, 157, 127, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_29 : List ℕ := [31231, 20023, 16381, 15493, 1951, 883, 487, 271, 103, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_29 : chk [(xa_28, ya_28, 262111)] 100000 xa_29 ya_29 131071 = true := by
  decide +kernel

theorem da_29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_29 ya_29 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_28 C
    ) _ _ _ _ (by norm_num) ca_29

def xa_30 : List ℕ := [1951, 1087, 313, 157, 127, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_30 : List ℕ := [2503, 1663, 883, 487, 271, 103, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_30 : chk [] 100000 xa_30 ya_30 1951 = true := by
  decide +kernel

theorem da_30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_30 ya_30 1951 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_30

def xa_31 : List ℕ := [1087, 313, 157, 127, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_31 : List ℕ := [1663, 883, 487, 271, 103, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_31 : chk [(xa_30, ya_30, 1951)] 100000 xa_31 ya_31 1087 = true := by
  decide +kernel

theorem da_31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_31 ya_31 1087 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_30 C
    ) _ _ _ _ (by norm_num) ca_31

def xa_32 : List ℕ := [313, 157, 127, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_32 : List ℕ := [883, 487, 271, 103, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_32 : chk [(xa_29, ya_29, 131071), (xa_31, ya_31, 1087)] 100000 xa_32 ya_32 625 = true := by
  decide +kernel

theorem da_32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_32 ya_32 625 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_29 C
    · exact da_31 C
    ) _ _ _ _ (by norm_num) ca_32

def xa_33 : List ℕ := [313, 157, 127, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_33 : List ℕ := [271, 103, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_33 : chk [(xa_32, ya_32, 625)] 100000 xa_33 ya_33 313 = true := by
  decide +kernel

theorem da_33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_33 ya_33 313 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_32 C
    ) _ _ _ _ (by norm_num) ca_33

def xa_34 : List ℕ := [271, 157, 127, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_34 : List ℕ := [103, 67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_34 : chk [] 100000 xa_34 ya_34 271 = true := by
  decide +kernel

theorem da_34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_34 ya_34 271 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_34

def xa_35 : List ℕ := [103, 79, 61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_35 : List ℕ := [67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_35 : chk [(xa_12, ya_12, 505), (xa_25, ya_25, 157)] 100000 xa_35 ya_35 103 = true := by
  decide +kernel

theorem da_35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_35 ya_35 103 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_12 C
    · exact da_25 C
    ) _ _ _ _ (by norm_num) ca_35

def xa_36 : List ℕ := [61, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_36 : List ℕ := [67, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_36 : chk [(xa_35, ya_35, 103), (xa_34, ya_34, 271), (xa_33, ya_33, 313)] 100000 xa_36 ya_36 61 = true := by
  decide +kernel

theorem da_36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_36 ya_36 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_35 C
    · exact da_34 C
    · exact da_33 C
    ) _ _ _ _ (by norm_num) ca_36

def xa_37 : List ℕ := [33548287, 8123383, 1048573, 1015423, 524287, 131071, 110281, 16381, 8191, 7933, 3967, 823, 631,
    127, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_37 : List ℕ := [33292033, 4194271, 3528991, 882247, 68071, 63463, 34303, 2143, 991, 157, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_37 : chk [] 100000 xa_37 ya_37 33548287 = true := by
  decide +kernel

theorem da_37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_37 ya_37 33548287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_37

def xa_38 : List ℕ := [1048573, 1015423, 524287, 131071, 110281, 16381, 8191, 7933, 3967, 823, 631, 127, 103, 79, 67, 31,
    17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_38 : List ℕ := [882247, 68071, 63463, 34303, 2143, 991, 157, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_38 : chk [(xa_37, ya_37, 33548287)] 100000 xa_38 ya_38 1048573 = true := by
  decide +kernel

theorem da_38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_38 ya_38 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_37 C
    ) _ _ _ _ (by norm_num) ca_38

def xa_39 : List ℕ := [16381, 8191, 7933, 3967, 823, 631, 127, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_39 : List ℕ := [68071, 63463, 34303, 2143, 991, 157, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_39 : chk [(xa_38, ya_38, 1048573)] 100000 xa_39 ya_39 65521 = true := by
  decide +kernel

theorem da_39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_39 ya_39 65521 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_38 C
    ) _ _ _ _ (by norm_num) ca_39

def xa_40 : List ℕ := [8191, 7927, 2143, 991, 631, 127, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_40 : List ℕ := [16381, 13183, 823, 157, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_40 : chk [] 100000 xa_40 ya_40 16381 = true := by
  decide +kernel

theorem da_40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_40 ya_40 16381 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_40

def xa_41 : List ℕ := [823, 631, 127, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_41 : List ℕ := [157, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_41 : chk [(xa_39, ya_39, 65521)] 100000 xa_41 ya_41 823 = true := by
  decide +kernel

theorem da_41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_41 ya_41 823 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_39 C
    ) _ _ _ _ (by norm_num) ca_41

def xa_42 : List ℕ := [253951, 160183, 131071, 20023, 2503, 823, 313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23,
    137, 547]
def ya_42 : List ℕ := [110281, 66463, 63487, 34303, 8191, 4153, 3967, 2143, 991, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_42 : chk [] 100000 xa_42 ya_42 253951 = true := by
  decide +kernel

theorem da_42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_42 ya_42 253951 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_42

def xa_43 : List ℕ := [131071, 20023, 2503, 823, 313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_43 : List ℕ := [110281, 66463, 63487, 34303, 8191, 4153, 3967, 2143, 991, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_43 : chk [(xa_42, ya_42, 253951)] 100000 xa_43 ya_43 131071 = true := by
  decide +kernel

theorem da_43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_43 ya_43 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_42 C
    ) _ _ _ _ (by norm_num) ca_43

def xa_44 : List ℕ := [110281, 20023, 2503, 823, 313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_44 : List ℕ := [66463, 63487, 34303, 8191, 4153, 3967, 2143, 991, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_44 : chk [] 100000 xa_44 ya_44 110281 = true := by
  decide +kernel

theorem da_44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_44 ya_44 110281 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_44

def xa_45 : List ℕ := [16381, 8191, 3967, 823, 313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_45 : List ℕ := [40063, 34303, 7933, 2503, 2143, 991, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_45 : chk [] 100000 xa_45 ya_45 32761 = true := by
  decide +kernel

theorem da_45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_45 ya_45 32761 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_45

def xa_46 : List ℕ := [3967, 823, 313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_46 : List ℕ := [7933, 2503, 2143, 991, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_46 : chk [(xa_45, ya_45, 32761)] 100000 xa_46 ya_46 7933 = true := by
  decide +kernel

theorem da_46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_46 ya_46 7933 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_45 C
    ) _ _ _ _ (by norm_num) ca_46

def xa_47 : List ℕ := [2503, 823, 313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_47 : List ℕ := [2143, 991, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_47 : chk [(xa_44, ya_44, 110281), (xa_43, ya_43, 131071)] 100000 xa_47 ya_47 2503 = true := by
  decide +kernel

theorem da_47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_47 ya_47 2503 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_44 C
    · exact da_43 C
    ) _ _ _ _ (by norm_num) ca_47

def xa_48 : List ℕ := [274423, 131071, 34303, 20023, 16381, 8191, 2503, 991, 313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11,
    43, 257, 23, 137, 547]
def ya_48 : List ℕ := [210943, 160183, 13183, 7927, 2143, 823, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_48 : chk [] 100000 xa_48 ya_48 274423 = true := by
  decide +kernel

theorem da_48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_48 ya_48 274423 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_48

def xa_49 : List ℕ := [16381, 8191, 2503, 991, 313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_49 : List ℕ := [13183, 7927, 2143, 823, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_49 : chk [(xa_48, ya_48, 274423)] 100000 xa_49 ya_49 16381 = true := by
  decide +kernel

theorem da_49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_49 ya_49 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_48 C
    ) _ _ _ _ (by norm_num) ca_49

def xa_50 : List ℕ := [7927, 2503, 991, 313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_50 : List ℕ := [2143, 823, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_50 : chk [] 100000 xa_50 ya_50 7927 = true := by
  decide +kernel

theorem da_50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_50 ya_50 7927 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_50

def xa_51 : List ℕ := [2143, 991, 313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_51 : List ℕ := [823, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_51 : chk [] 100000 xa_51 ya_51 2143 = true := by
  decide +kernel

theorem da_51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_51 ya_51 2143 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_51

def xa_52 : List ℕ := [313, 157, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_52 : List ℕ := [823, 127, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_52 : chk [(xa_51, ya_51, 2143), (xa_50, ya_50, 7927), (xa_49, ya_49, 16381)] 100000 xa_52 ya_52 625 = true := by
  decide +kernel

theorem da_52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_52 ya_52 625 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_51 C
    · exact da_50 C
    · exact da_49 C
    ) _ _ _ _ (by norm_num) ca_52

def xa_53 : List ℕ := [127, 103, 79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_53 : List ℕ := [61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_53 : chk [(xa_41, ya_41, 823), (xa_40, ya_40, 16381)] 100000 xa_53 ya_53 127 = true := by
  decide +kernel

theorem da_53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_53 ya_53 127 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_41 C
    · exact da_40 C
    ) _ _ _ _ (by norm_num) ca_53

def xa_54 : List ℕ := [79, 67, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_54 : List ℕ := [61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_54 : chk [(xa_53, ya_53, 127), (xa_47, ya_47, 2503), (xa_46, ya_46, 7933), (xa_52, ya_52, 625)] 100000 xa_54 ya_54 79 = true := by
  decide +kernel

theorem da_54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_54 ya_54 79 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_53 C
    · exact da_47 C
    · exact da_46 C
    · exact da_52 C
    ) _ _ _ _ (by norm_num) ca_54

def xa_55 : List ℕ := [127, 103, 79, 31, 17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_55 : List ℕ := [67, 61, 19, 3]

set_option maxHeartbeats 0 in
theorem ca_55 : chk [] 100000 xa_55 ya_55 127 = true := by
  decide +kernel

theorem da_55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_55 ya_55 127 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_55

def xa_56 : List ℕ := [17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_56 : List ℕ := [19, 3]

set_option maxHeartbeats 0 in
theorem ca_56 : chk [(xa_36, ya_36, 61), (xa_54, ya_54, 79), (xa_55, ya_55, 127)] 100000 xa_56 ya_56 17 = true := by
  decide +kernel

theorem da_56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_56 ya_56 17 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_36 C
    · exact da_54 C
    · exact da_55 C
    ) _ _ _ _ (by norm_num) ca_56

def xa_57 : List ℕ := [103, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_57 : List ℕ := [823, 487, 127, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_57 : chk [] 100000 xa_57 ya_57 817 = true := by
  decide +kernel

theorem da_57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_57 ya_57 817 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_57

def xa_58 : List ℕ := [75181, 59743, 37591, 8191, 1951, 1867, 467, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_58 : List ℕ := [16381, 15607, 9397, 3733, 487, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_58 : chk [] 100000 xa_58 ya_58 75181 = true := by
  decide +kernel

theorem da_58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_58 ya_58 75181 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_58

def xa_59 : List ℕ := [37591, 8191, 1951, 1867, 467, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_59 : List ℕ := [16381, 15607, 9397, 3733, 487, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_59 : chk [(xa_58, ya_58, 75181)] 100000 xa_59 ya_59 37591 = true := by
  decide +kernel

theorem da_59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_59 ya_59 37591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_58 C
    ) _ _ _ _ (by norm_num) ca_59

def xa_60 : List ℕ := [1951, 1867, 467, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_60 : List ℕ := [487, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_60 : chk [(xa_59, ya_59, 37591)] 100000 xa_60 ya_60 1951 = true := by
  decide +kernel

theorem da_60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_60 ya_60 1951 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_59 C
    ) _ _ _ _ (by norm_num) ca_60

def xa_61 : List ℕ := [262111, 75181, 37591, 15583, 8191, 4603, 1151, 487, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23,
    137, 547]
def ya_61 : List ℕ := [131071, 119677, 16381, 15391, 9397, 3847, 3301, 1663, 467, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_61 : chk [] 100000 xa_61 ya_61 262111 = true := by
  decide +kernel

theorem da_61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_61 ya_61 262111 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_61

def xa_62 : List ℕ := [131071, 75181, 37591, 15583, 8191, 4603, 1151, 487, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23,
    137, 547]
def ya_62 : List ℕ := [119677, 16381, 15391, 9397, 3847, 3301, 1663, 467, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_62 : chk [] 100000 xa_62 ya_62 131071 = true := by
  decide +kernel

theorem da_62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_62 ya_62 131071 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_62

def xa_63 : List ℕ := [37591, 15583, 8191, 4603, 1151, 487, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_63 : List ℕ := [75181, 16381, 15391, 9397, 3847, 3301, 1663, 467, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_63 : chk [] 100000 xa_63 ya_63 75181 = true := by
  decide +kernel

theorem da_63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_63 ya_63 75181 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_63

def xa_64 : List ℕ := [810367, 524287, 131071, 75181, 37591, 16381, 8191, 4603, 1151, 487, 127, 61, 37, 31, 19, 5, 7, 13,
    11, 43, 257, 23, 137, 547]
def ya_64 : List ℕ := [478711, 202591, 119677, 50647, 36037, 15583, 15391, 9397, 3847, 3301, 1663, 467, 233, 103, 73, 71,
    17, 3]

set_option maxHeartbeats 0 in
theorem ca_64 : chk [] 100000 xa_64 ya_64 810367 = true := by
  decide +kernel

theorem da_64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_64 ya_64 810367 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_64

def xa_65 : List ℕ := [16381, 8191, 4603, 1151, 487, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_65 : List ℕ := [36037, 15583, 15391, 9397, 3847, 3301, 1663, 467, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_65 : chk [(xa_64, ya_64, 810367)] 100000 xa_65 ya_65 32761 = true := by
  decide +kernel

theorem da_65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_65 ya_65 32761 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_64 C
    ) _ _ _ _ (by norm_num) ca_65

def xa_66 : List ℕ := [8191, 4603, 1151, 487, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_66 : List ℕ := [15583, 15391, 9397, 3847, 3301, 1663, 467, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_66 : chk [(xa_65, ya_65, 32761)] 100000 xa_66 ya_66 8191 = true := by
  decide +kernel

theorem da_66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_66 ya_66 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_65 C
    ) _ _ _ _ (by norm_num) ca_66

def xa_67 : List ℕ := [8191, 4603, 1151, 487, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_67 : List ℕ := [9397, 3847, 3301, 1663, 467, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_67 : chk [(xa_62, ya_62, 131071), (xa_61, ya_61, 262111), (xa_63, ya_63, 75181), (xa_66, ya_66, 8191)] 100000 xa_67 ya_67 8191 = true := by
  decide +kernel

theorem da_67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_67 ya_67 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_62 C
    · exact da_61 C
    · exact da_63 C
    · exact da_66 C
    ) _ _ _ _ (by norm_num) ca_67

def xa_68 : List ℕ := [4603, 1151, 487, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_68 : List ℕ := [8191, 3847, 3301, 1663, 467, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_68 : chk [] 100000 xa_68 ya_68 4603 = true := by
  decide +kernel

theorem da_68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_68 ya_68 4603 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_68

def xa_69 : List ℕ := [1151, 487, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_69 : List ℕ := [3847, 3301, 1663, 467, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_69 : chk [(xa_67, ya_67, 8191), (xa_68, ya_68, 4603)] 100000 xa_69 ya_69 2301 = true := by
  decide +kernel

theorem da_69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_69 ya_69 2301 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_67 C
    · exact da_68 C
    ) _ _ _ _ (by norm_num) ca_69

def xa_70 : List ℕ := [1151, 487, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_70 : List ℕ := [467, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_70 : chk [(xa_69, ya_69, 2301)] 100000 xa_70 ya_70 1151 = true := by
  decide +kernel

theorem da_70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_70 ya_70 1151 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_69 C
    ) _ _ _ _ (by norm_num) ca_70

def xa_71 : List ℕ := [487, 127, 61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_71 : List ℕ := [467, 233, 103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_71 : chk [(xa_70, ya_70, 1151)] 100000 xa_71 ya_71 487 = true := by
  decide +kernel

theorem da_71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_71 ya_71 487 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_70 C
    ) _ _ _ _ (by norm_num) ca_71

def xa_72 : List ℕ := [61, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_72 : List ℕ := [103, 73, 71, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_72 : chk [(xa_60, ya_60, 1951), (xa_71, ya_71, 487)] 100000 xa_72 ya_72 61 = true := by
  decide +kernel

theorem da_72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_72 ya_72 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_60 C
    · exact da_71 C
    ) _ _ _ _ (by norm_num) ca_72

def xa_73 : List ℕ := [103, 71, 37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_73 : List ℕ := [73, 61, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_73 : chk [] 100000 xa_73 ya_73 103 = true := by
  decide +kernel

theorem da_73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_73 ya_73 103 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_73

def xa_74 : List ℕ := [37, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_74 : List ℕ := [71, 61, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_74 : chk [] 100000 xa_74 ya_74 37 = true := by
  decide +kernel

theorem da_74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_74 ya_74 37 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_74

def xa_75 : List ℕ := [607, 283, 127, 103, 71, 61, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_75 : List ℕ := [487, 151, 37, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_75 : chk [] 100000 xa_75 ya_75 607 = true := by
  decide +kernel

theorem da_75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_75 ya_75 607 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) ca_75

def xa_76 : List ℕ := [61, 31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_76 : List ℕ := [37, 17, 3]

set_option maxHeartbeats 0 in
theorem ca_76 : chk [(xa_75, ya_75, 607)] 100000 xa_76 ya_76 61 = true := by
  decide +kernel

theorem da_76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_76 ya_76 61 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_75 C
    ) _ _ _ _ (by norm_num) ca_76

def xa_77 : List ℕ := [31, 19, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_77 : List ℕ := [17, 3]

set_option maxHeartbeats 0 in
theorem ca_77 : chk [(xa_57, ya_57, 817), (xa_72, ya_72, 61), (xa_73, ya_73, 103), (xa_74, ya_74, 37), (xa_76, ya_76, 61)] 100000 xa_77 ya_77 31 = true := by
  decide +kernel

theorem da_77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_77 ya_77 31 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_57 C
    · exact da_72 C
    · exact da_73 C
    · exact da_74 C
    · exact da_76 C
    ) _ _ _ _ (by norm_num) ca_77

def xa_78 : List ℕ := [17, 5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_78 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem ca_78 : chk [(xa_56, ya_56, 17)] 100000 xa_78 ya_78 17 = true := by
  decide +kernel

theorem da_78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_78 ya_78 17 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact da_56 C
    ) _ _ _ _ (by norm_num) ca_78

def xa_79 : List ℕ := [5, 7, 13, 11, 43, 257, 23, 137, 547]
def ya_79 : List ℕ := [3]

set_option maxHeartbeats 0 in
theorem ca_79 : chk [(xa_78, ya_78, 17), (xa_77, ya_77, 31)] 100000 xa_79 ya_79 3 = true := by
  decide +kernel

theorem da_79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xa_79 ya_79 3 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact da_78 C
    · exact da_77 C
    ) _ _ _ _ (by norm_num) ca_79

-- Section 8. The step.

set_option maxHeartbeats 1000000 in
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1.H1 := by
  intro m P hm _ _ _ hP0 hsub hroot E h5 h7 h13 _ hfresh
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP0 p hp).1, (hP0 p hp).2.1⟩
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2187 → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three c hc (by norm_num; exact hd)
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP hK E
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 8 ∣ 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p := E ▸ (hd.mul_left _)
    have h2 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)) (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact (hP0 p hp).2.2 h5.symm
  have hF : ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact hsub (by decide)
  have hjx : ∀ p ∈ P, p ∉ baseL → ∀ j : ℕ, 3 ^ j ∣ p + 1 → ¬ 3 ^ (j + 1) ∣ p + 1 → jok j = true := by
    intro p hp hpb j hj hj1
    unfold jok
    rw [bne_iff_ne]
    rintro rfl
    obtain ⟨q, hq, hqb, h9⟩ := hfresh
    have hpb' : p ∉ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) := fun h => hpb (by simpa [baseL] using h)
    have hpq : p ≠ q := by
      rintro rfl
      exact hj1 (by norm_num; exact h9)
    have hpT : p ∉ insert q ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hpq h
      · exact hpb' h
    have hT : insert p (insert q ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ)) ⊆ P :=
      Finset.insert_subset hp (Finset.insert_subset hq hF)
    have hprod : ∏ x ∈ insert p (insert q ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ)), (x + 1) =
        (p + 1) * ((q + 1) * ∏ x ∈ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ), (x + 1)) := by
      rw [Finset.prod_insert hpT, Finset.prod_insert hqb]
    have hFv : 3 ^ 5 ∣ ∏ x ∈ ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ), (x + 1) := by decide
    apply hled
    have h8 : 3 ^ 8 ∣ ∏ x ∈ insert p (insert q ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ)), (x + 1) := by
      rw [hprod, show (3 : ℕ) ^ 8 = 3 ^ 1 * (3 ^ 2 * 3 ^ 5) by norm_num]
      exact Nat.mul_dvd_mul hj (Nat.mul_dvd_mul (by norm_num; exact h9) hFv)
    exact h8.trans (Finset.prod_dvd_prod_of_subset _ _ _ hT)
  have C : Ctx P m :=
    { hP := hP
      E := E
      s1 := fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (hn3 hc3) p hp hd
      s3 := fun c hc hc2 hc3 p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc3 p hp => S6 c hc hc2 (hn3 hc3) p hp
      hc547 := fun p hp => (hroot p hp).2
      hc257 := fun p hp => (hroot p hp).1
      led := hled
      jx := hjx
      hm := hm }
  refine da_79 C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hpN => ?_⟩
  · simp only [xa_79, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact hsub (by decide)
  · simp only [ya_79, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl <;> first | assumption | exact fun h => (hP0 3 h).2.2 rfl
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3e7_r257_H4R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1.H1 :=
  OMA.P_Erdos1052_z3e7_r257_H4R1H1.step_proof
