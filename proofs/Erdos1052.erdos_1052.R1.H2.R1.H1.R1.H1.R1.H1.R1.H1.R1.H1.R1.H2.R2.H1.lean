import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib.NumberTheory.Multiplicity

/-! Normalize the odd exponent-five branch when 367 is present and 5503 is absent.

Five finite searches force the remaining members of the small prime support.
Taking the valuations at 2 and 3 of the stripped balance fixes the exponent
shift and the remaining valuation budget.
-/

/- The finite prime-support checks for the odd branch.

The frontier soundness argument is from @aroth01 (PR #42246), using the arithmetic
and Graham path bounds of @adammcarter. This branch uses a new finite certificate.
The verifier uses early modular reduction and tests the lower bound at the next
live candidate as in @stubbi's optimization. Every certificate is kernel checked.
-/

namespace OMA.OddNormalized.Support

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
    let products := subProdsLe N t
    products ++ (products.map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 4 ^ f` (two bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e =>
    if e = 0 then 1 % v else (powMod v f b (e / 4)) ^ 4 * b ^ (e % 4) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def compOriginal (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 32 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 32 3 (v - 1) != 1 % v)))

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
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 5).filter (fun j => (3 ^ j * S) % 3 ^ 5 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 20 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 20 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  upper : (244 / 243 : ℚ) * (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 2
  lower : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^20) * (244 / 243) * (∏ p ∈ P, (1 + 1 / (p : ℚ)))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)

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

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 4 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 4 < 4 ^ f := by
      rw [pow_succ] at h
      omega
    by_cases he : e = 0
    · subst e
      simp [powMod]
    · rw [powMod, if_neg he, powMod_eq v f b (e / 4) hlt]
      conv_rhs => rw [← Nat.div_add_mod e 4, pow_add, pow_mul']
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_compOriginal {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : compOriginal p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold compOriginal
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
      have hfuel : p - 1 < 4 ^ 32 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 32 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 32 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb


inductive Rejections where
  | nil
  | node (v : ℕ) (l r : Rejections)

def Rejections.valid : Rejections → Bool
  | .nil => true
  | .node v l r => compOriginal v && l.valid && r.valid

def Rejections.rejects (v : ℕ) : Rejections → Bool
  | .nil => false
  | .node q l r => if v == q then true else if Nat.blt v q then rejects v l else rejects v r

lemma Rejections.sound (v : ℕ) : ∀ t : Rejections,
    t.valid = true → t.rejects v = true → compOriginal v = true
  | .nil, _, h => by simp [Rejections.rejects] at h
  | .node q l r, hvalid, hreject => by
    simp only [Rejections.valid, Bool.and_eq_true] at hvalid
    simp only [Rejections.rejects] at hreject
    split at hreject
    · rename_i heq
      have : v = q := beq_iff_eq.mp heq
      subst q
      exact hvalid.1.1
    · split at hreject
      · exact sound v l hvalid.1.2 hreject
      · exact sound v r hvalid.2 hreject

def rejected8 : Rejections := Rejections.node 8 (Rejections.nil) (Rejections.nil)

def compCache := rejected8

set_option maxHeartbeats 0 in
lemma compCache_valid : compCache.valid = true := by decide +kernel

def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    compCache.rejects v

lemma not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have h := not_compOriginal hp hp2
  have hsmall := h
  unfold compOriginal at hsmall
  refine Bool.or_eq_false_iff.mpr ⟨(Bool.or_eq_false_iff.mp hsmall).1, ?_⟩
  by_contra hn
  rw [Bool.not_eq_false] at hn
  have ht := Rejections.sound p compCache compCache_valid hn
  simp [h] at ht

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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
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
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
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
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := fun h2 => by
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

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun p hp => hXP p (List.mem_toFinset.mp hp)
  have hpos (p : ℕ) (hp : p ∈ X) : 0 < p := (C.hP p (hXP p hp)).1.pos
  have hPi : (0 : ℚ) < X.prod := by exact_mod_cast List.prod_pos hpos
  have hweight : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) = (succProd X : ℚ) / X.prod := by
    rw [List.prod_toFinset _ hXn, weight_list X hpos]
  have hnum : (2 : ℚ) ≤ (244 / 243) * ((succProd X : ℚ) / X.prod) := by
    have hq : (2 * 243 : ℚ) * (X.prod : ℚ) ≤ 244 * (succProd X : ℚ) := by exact_mod_cast hchk
    rw [← mul_div_assoc, le_div_iff₀ hPi]
    linarith only [hq]
  have hmono : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hF (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  rw [hweight] at hmono
  exact (not_lt_of_ge (hnum.trans (mul_le_mul_of_nonneg_left hmono (by norm_num)))) C.upper

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 20 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 20 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 20 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 20 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  change (2 ^ 20 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 20 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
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
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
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
  have hbal := C.lower
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have h2 := mul_le_mul_of_nonneg_left hQle hSq
  apply (not_lt_of_ge hbal)
  calc
    _ ≤ (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
        ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)))) := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by ring
    _ < 2 := hfin

lemma advance_one {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    (hN : N ∈ P → N ∈ X) : St P X Y (N + 1) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro p hp hlt
  by_cases he : p = N
  · subst p
    exact hN hp
  · exact h.2.2.2 p hp (by omega)

/-- Any additional prime below this floor would push the known product above the target. -/
def jumpFloor (S Pi : ℕ) : ℕ := 244 * S / (486 * Pi - 244 * S) + 1

lemma jump_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (hs : St P X Y N) : St P X Y (jumpFloor (succProd X) X.prod) := by
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  intro p hp hpJ
  by_contra hx
  by_cases hu : upOk X = true
  · exact up_kill C hs hu
  have hb : 244 * succProd X < 486 * X.prod := by
    simp only [upOk, upOkA, Nat.ble_eq] at hu
    omega
  have hp' : p ≤ 244 * succProd X / (486 * X.prod - 244 * succProd X) := by
    unfold jumpFloor at hpJ
    omega
  have hm := (Nat.le_div_iff_mul_le (by omega : 0 < 486 * X.prod - 244 * succProd X)).mp hp'
  apply up_kill C (incl hs hp hx)
  simp only [upOk, upOkA, Nat.ble_eq, List.prod_cons, succProd, List.map_cons]
  calc
    2 * 243 * (p * X.prod) = p * (486 * X.prod) := by ring
    _ = p * (486 * X.prod - 244 * succProd X) + p * (244 * succProd X) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hb.le]
    _ ≤ 244 * succProd X + p * (244 * succProd X) := Nat.add_le_add_right hm _
    _ = 244 * ((p + 1) * succProd X) := by ring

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
      if Nat.blt N (jumpFloor S Pi) then
        search holes f X Y (jumpFloor S Pi) O S Pi (candsA O S (jumpFloor S Pi))
      else
        match firstLive X Y (l.length + 1) l with
        | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
        | some (y, _) =>
          lowOkA O S Pi y || (search holes f (y :: X) Y (y + 1) (opensCons y X O) ((y + 1) * S) (y * Pi)
              (candsA (opensCons y X O) ((y + 1) * S) (y + 1)) &&
            search holes f X Y (y + 1) O S Pi (candsA O S (y + 1)))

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
      · rename_i hjump
        have hlt : N < jumpFloor (succProd X) X.prod := Nat.blt_eq.mp hjump
        exact sound C holes hh f X Y _ _ _ _ _ rfl rfl rfl (by omega)
          (fun v hv _ => hv) (fun v hv => hv) h (jump_sound C hs)
      · split at h
        · rename_i hnone
          have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
          refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
            (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
          rw [hall v (hI v hv hd)] at hd
          exact absurd hd (by simp)
        · rename_i y r hsome
          obtain ⟨hymem, hyd, hymin, _, _⟩ := firstLive_some X Y _ _ y r hsome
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
          have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
          rw [Bool.or_eq_true] at h
          rcases h with h | h
          · exact low_kill C hs' h
          rw [Bool.and_eq_true] at h
          by_cases hy : y ∈ P
          · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) (y + 1) = cands (y :: X) (y + 1) := by
              unfold cands
              rw [opens_cons]
              rfl
            exact sound C holes hh f (y :: X) Y (y + 1) _ _ _ _ (opens_cons y X).symm rfl rfl (by omega)
              (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1
              (advance_one (incl hs' hy hyX) (fun _ => by simp))
          · exact sound C holes hh f X Y (y + 1) _ _ _ _ rfl rfl rfl (by omega)
              (fun v hv _ => hv) (fun v hv => hv) h.2
              (advance_one hs' (fun ht => (hy ht).elim))

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

def xNo5 : List ℕ := [23, 31, 61, 367]
def yNo5 : List ℕ := [3, 5, 5503]

set_option maxHeartbeats 0 in
theorem cNo5 : search []
    15 xNo5 yNo5 3 (opens xNo5) (succProd xNo5) xNo5.prod (cands xNo5 3) = true := by
  decide +kernel

theorem dNo5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xNo5 yNo5 3 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cNo5

def xNo7 : List ℕ := [23, 31, 61, 367]
def yNo7 : List ℕ := [3, 7, 5503]

set_option maxHeartbeats 0 in
theorem cNo7 : search []
    15 xNo7 yNo7 3 (opens xNo7) (succProd xNo7) xNo7.prod (cands xNo7 3) = true := by
  decide +kernel

theorem dNo7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xNo7 yNo7 3 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cNo7

def xNo11 : List ℕ := [23, 31, 61, 367, 5, 7]
def yNo11 : List ℕ := [3, 11, 5503]

set_option maxHeartbeats 0 in
theorem cNo11 : search []
    20 xNo11 yNo11 3 (opens xNo11) (succProd xNo11) xNo11.prod (cands xNo11 3) = true := by
  decide +kernel

theorem dNo11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xNo11 yNo11 3 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cNo11

def xNo13 : List ℕ := [23, 31, 61, 367, 5, 7]
def yNo13 : List ℕ := [3, 13, 5503]

set_option maxHeartbeats 0 in
theorem cNo13 : search []
    21 xNo13 yNo13 3 (opens xNo13) (succProd xNo13) xNo13.prod (cands xNo13 3) = true := by
  decide +kernel

theorem dNo13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xNo13 yNo13 3 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cNo13

def xNo19 : List ℕ := [23, 31, 61, 367, 5, 7]
def yNo19 : List ℕ := [3, 19, 5503]

set_option maxHeartbeats 0 in
theorem cNo19 : search []
    21 xNo19 yNo19 3 (opens xNo19) (succProd xNo19) xNo19.prod (cands xNo19 3) = true := by
  decide +kernel

theorem dNo19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xNo19 yNo19 3 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) cNo19

private theorem initial {P : Finset ℕ} {m : ℕ} {X Y : List ℕ} (C : Ctx P m)
    (hX : ∀ q ∈ X, q ∈ P) (hnX : X.Nodup) (hY : ∀ q ∈ Y, q ∉ P) : St P X Y 3 := by
  refine ⟨hX, hnX, hY, ?_⟩
  intro p hp hsmall
  have hprime := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hprime (by norm_num)

theorem force_primes {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (h5503 : 5503 ∉ P) (h23 : 23 ∈ P) (h31 : 31 ∈ P)
    (h61 : 61 ∈ P) (h367 : 367 ∈ P) :
    5 ∈ P ∧ 7 ∈ P ∧ 11 ∈ P ∧ 13 ∈ P ∧ 19 ∈ P := by
  have firstFour : ∀ q ∈ xNo5, q ∈ P := by
    intro q hq
    simp only [xNo5, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have h5 : 5 ∈ P := by
    by_contra hmissing
    apply dNo5 C
    apply initial C firstFour (by decide +kernel)
    intro q hq
    simp only [yNo5, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have h7 : 7 ∈ P := by
    by_contra hmissing
    apply dNo7 C
    apply initial C firstFour (by decide +kernel)
    intro q hq
    simp only [yNo7, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have firstSix : ∀ q ∈ xNo11, q ∈ P := by
    intro q hq
    simp only [xNo11, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h11 : 11 ∈ P := by
    by_contra hmissing
    apply dNo11 C
    apply initial C firstSix (by decide +kernel)
    intro q hq
    simp only [yNo11, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have h13 : 13 ∈ P := by
    by_contra hmissing
    apply dNo13 C
    apply initial C firstSix (by decide +kernel)
    intro q hq
    simp only [yNo13, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have h19 : 19 ∈ P := by
    by_contra hmissing
    apply dNo19 C
    apply initial C firstSix (by decide +kernel)
    intro q hq
    simp only [yNo19, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  exact ⟨h5, h7, h11, h13, h19⟩

end OMA.OddNormalized.Support

namespace OMA.OddNormalized

open Finset
open OMA.OddNormalized.Support
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

private def abund (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ))

private lemma balance_abund {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 243 * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ a) * (244 / 243) * abund P = 2 := by
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hpos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hE := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hE
  have hf : abund P = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    unfold abund
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    field_simp
  rw [hf]
  field_simp
  rw [pow_succ] at hE
  linarith

theorem context_of_balance {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (ha : 20 ≤ a) (h3seed : 3 ∣ 2 ^ a + 1)
    (E : (2 ^ a + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 5 * ∏ p ∈ P, p) :
    Ctx P a := by
  classical
  have outside3 {c : ℕ} (hc : c ≠ 3) : c ∉ ({3} : Finset ℕ) := notMem_singleton.mpr hc
  obtain ⟨step, _, unique, _, _, square, _, core_unique⟩ :=
    facts (m := a) (K := 3 ^ 5) (K' := 1 + 3 ^ 5) (N := {3})
      hP (prime_dvd_prime_pow (e := 5) Nat.prime_three) E
  have led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1) := by
    intro hd
    exact budget_kernel3 (m := a) (e := 5) (S := P) hP h3 E (Subset.rfl)
      (by simpa only [pow_succ'] using mul_dvd_mul h3seed hd)
  have hab : (1 + 1 / (2 : ℚ) ^ a) * ((244 / 243) * abund P) = 2 := by
    rw [← mul_assoc]
    exact balance_abund (a := a) hP E
  have hs : (0 : ℚ) < (244 / 243) * abund P := by
    apply mul_pos (by norm_num)
    exact prod_pos fun p _ => by positivity
  have hc : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by
    have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    linarith
  have hu : (244 / 243) * abund P < 2 := by
    rw [← hab]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hc hs
  have hpow : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hrecip := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 20) hpow
  have hl : 2 ≤ (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * abund P := by
    rw [mul_assoc]
    calc
      2 = _ := hab.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_right hrecip 1) hs.le
  exact ⟨hP, hu, hl,
    fun c hc hc2 hc3 => step c hc hc2 (outside3 hc3),
    fun c hc hc2 hc3 => unique c hc hc2 (outside3 hc3),
    fun c hc hc2 hc3 => square c hc hc2 (outside3 hc3),
    core_unique 61 (by decide) (by decide) (by decide) (by decide), led⟩

private lemma prod_factorization_zero {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime)
    {r : ℕ} (hr : r.Prime) (h : ∀ p ∈ U, p ≠ r) :
    (∏ p ∈ U, p).factorization r = 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hU p hp).ne_zero)]
  refine sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd ?_
  intro hd
  exact h p hp ((Nat.prime_dvd_prime_iff_eq hr (hU p hp)).mp hd).symm

private lemma factorization_three_seed {a : ℕ} (ho : Odd a) (h3 : ¬ 3 ∣ a) :
    (2 ^ a + 1).factorization 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : ((2:ℕ)^a+1).factorization 3 = 1 + a.factorization 3 := by
    rw [Nat.factorization_def _ Nat.prime_three, Nat.factorization_def _ Nat.prime_three]
    simpa only [one_pow, show (2:ℕ)+1 = 3 by decide, padicValNat_self] using
      (padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide) (by decide) (by decide) ho)
  simpa [Nat.factorization_eq_zero_of_not_dvd h3] using h

def core : Finset ℕ := {5, 7, 11, 13, 19, 23, 31, 61, 367}

set_option maxRecDepth 4096 in
private lemma strip_core {P : Finset ℕ} {a : ℕ} (hcore : core ⊆ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 5 * ∏ p ∈ P, p) :
    2 ^ 24 * (2 ^ a + 1) * ∏ p ∈ P \ core, (p + 1) =
      2 ^ (a + 1) * 8974251 * ∏ p ∈ P \ core, p := by
  have hKp : ∏ p ∈ core, p = 1517899828445 := by decide +kernel
  have hKs : ∏ p ∈ core, (p + 1) = 2826059120640 := by decide +kernel
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hcore,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hcore, hKp, hKs] at E
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 41100885 by decide)
  calc
    _ = (2 ^ a + 1) * (1 + 3 ^ 5) * ((∏ p ∈ P \ core, (p + 1)) * 2826059120640) := by ring
    _ = 2 ^ (a + 1) * 3 ^ 5 * ((∏ p ∈ P \ core, p) * 1517899828445) := E
    _ = _ := by ring

set_option maxRecDepth 4096 in
theorem normalized {P : Finset ℕ} {a : ℕ} (ha : 0 < a) (ho : Odd a) (h3a : ¬ 3 ∣ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP3 : 3 ∉ P) (hc : core ⊆ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 5 * ∏ p ∈ P, p) :
    let U := P \ core
    let b := ∑ p ∈ U, (p + 1).factorization 2
    a = 23 + b ∧ (∑ p ∈ U, (p + 1).factorization 3) = 1 ∧
      (2 ^ (23 + b) + 1) * ∏ p ∈ U, (p + 1) =
        2 ^ b * (9 * 367 * 11 * 13 * 19) * ∏ p ∈ U, p := by
  dsimp only
  let U := P \ core
  let b := ∑ p ∈ U, (p + 1).factorization 2
  change a = 23 + b ∧ (∑ p ∈ U, (p + 1).factorization 3) = 1 ∧ _
  have hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p hp => hP p (mem_sdiff.mp hp).1
  have hU3 : ∀ p ∈ U, p ≠ 3 := fun p hp h => hP3 (h ▸ (mem_sdiff.mp hp).1)
  have e : 2 ^ 24 * (2 ^ a + 1) * (∏ p ∈ U, (p + 1)) =
      2 ^ (a + 1) * 8974251 * ∏ p ∈ U, p := strip_core (a := a) hc E
  have huL : (∏ p ∈ U, (p + 1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have huR : (∏ p ∈ U, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hU p hp).1.ne_zero
  have weight (r : ℕ) :
      ((2:ℕ)^24).factorization r + ((2:ℕ)^a+1).factorization r + (∑ p ∈ U, (p+1).factorization r) =
      ((2:ℕ)^(a+1)).factorization r + (8974251:ℕ).factorization r + (∏ p ∈ U, p).factorization r := by
    have h := congrArg (fun x : ℕ => x.factorization r) e
    change (2^24 * (2^a+1) * (∏ p ∈ U, (p+1))).factorization r =
      (2^(a+1) * 8974251 * (∏ p ∈ U, p)).factorization r at h
    rw [Nat.factorization_mul (a := 2^24 * (2^a+1)) (by positivity) huL,
        Nat.factorization_mul (a := 2^(a+1) * 8974251) (by positivity) huR,
        Nat.factorization_mul (a := 2^24) (b := 2^a+1) (by positivity) (by positivity),
        Nat.factorization_mul (a := 2^(a+1)) (b := 8974251) (by positivity) (by decide)] at h
    simpa only [Finsupp.add_apply, Nat.factorization_prod_apply (g := fun p : ℕ => p+1)
      (fun p _ => Nat.succ_ne_zero p)] using h
  have hseed2 : (2 ^ a + 1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hd : 2 ∣ (2:ℕ)^a := dvd_pow_self 2 ha.ne'
    omega
  have h2 := weight 2
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_pow_self Nat.prime_two, hseed2,
    show (8974251 : ℕ).factorization 2 = 0 by decide +kernel,
    prod_factorization_zero (fun p hp => (hU p hp).1) Nat.prime_two (fun p hp => (hU p hp).2)] at h2
  have hEq : a = 23 + b := by
    change 24 + 0 + b = a + 1 + 0 + 0 at h2
    omega
  have no_three (i : ℕ) : ((2:ℕ)^i).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h =>
      (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have h3 := weight 3
  rw [no_three, no_three, factorization_three_seed ho h3a,
    show (8974251 : ℕ).factorization 3 = 2 by decide +kernel,
    prod_factorization_zero (fun p hp => (hU p hp).1) Nat.prime_three hU3] at h3
  refine ⟨hEq, by omega, ?_⟩
  rw [hEq, show 23 + b + 1 = 24 + b by omega, pow_add (2 : ℕ) 24 b] at e
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ 24 by decide)
  calc
    _ = 2 ^ 24 * (2 ^ (23 + b) + 1) * (∏ p ∈ U, (p + 1)) := by ring
    _ = _ := by rw [e]; ring

end OMA.OddNormalized

open Finset
open OMA.OddNormalized (context_of_balance core normalized)
open OMA.OddNormalized.Support (force_primes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 (lower_e5)

set_option maxRecDepth 4096 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  classical
  intro n hn hS he hodd h367d h5503d h3a
  let a := padicValNat 2 n
  have ho : Odd a := Nat.odd_iff.mpr hodd
  have hn0 := hn.2.ne'
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hbad : ¬ 2 ≤ n.factorization p := fun hf =>
      hp3 ((hS p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr hf⟩)
    omega
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hp3 (by decide) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ a + 1) * (1 + 3 ^ 5) * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 3 ^ 5 * ∏ p ∈ P, p at E
  have hP3 : 3 ∉ P := by simp [P]
  have hP5503 : 5503 ∉ P := fun hp =>
    h5503d (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1))
  have hP367 : 367 ∈ P := mem_filter.mpr
    ⟨mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h367d, hn0⟩⟩, by decide⟩
  have ha := lower_e5 (m := a) hP hP3 E
  have h322 : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_add_one hodd
  have C := context_of_balance (a := a) hP hP3 (by omega) h322 E
  obtain ⟨step, _, _, _, _, _, fixed, _⟩ :=
    facts (m := a) (K := 3 ^ 5) (K' := 1 + 3 ^ 5) (N := {3})
      hP (prime_dvd_prime_pow (e := 5) Nat.prime_three) E
  have hP61 := fixed 61 (by decide) (by decide) (by decide) (by decide)
  have hP31 := step 31 (by decide) (by decide) (by decide) 61 hP61 (by decide)
  have hP23 := step 23 (by decide) (by decide) (by decide) 367 hP367 (by decide)
  obtain ⟨hP5, hP7, hP11, hP13, hP19⟩ := force_primes C hP3 hP5503 hP23 hP31 hP61 hP367
  have hCore : core ⊆ P := by
    intro p hp
    simp only [core, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  let U := P \ core
  let b := ∑ q ∈ U, (q + 1).factorization 2
  obtain ⟨hEq, hThree, hBalance⟩ := normalized (a := a) (by omega) ho h3a hP hP3 hCore E
  change a = 23 + b at hEq
  have trimmed : ∀ q ∈ U, q.Prime ∧
      q ∉ ({2, 3, 5, 7, 11, 13, 19, 23, 31, 61, 367, 5503} : Finset ℕ) := by
    have excluded : ∀ q ∈ ({2, 3, 5, 7, 11, 13, 19, 23, 31, 61, 367, 5503} : Finset ℕ),
        q = 2 ∨ q = 3 ∨ q = 5503 ∨ q ∈ core := by decide +kernel
    intro q hq
    obtain ⟨hqP, hqK⟩ := mem_sdiff.mp hq
    refine ⟨(hP q hqP).1, fun he => ?_⟩
    rcases excluded q he with rfl | rfl | rfl | hk
    · exact (hP 2 hqP).2 rfl
    · exact hP3 hqP
    · exact hP5503 hqP
    · exact hqK hk
  exact ⟨b, U, hEq, trimmed, rfl, by omega, hThree, hBalance⟩
