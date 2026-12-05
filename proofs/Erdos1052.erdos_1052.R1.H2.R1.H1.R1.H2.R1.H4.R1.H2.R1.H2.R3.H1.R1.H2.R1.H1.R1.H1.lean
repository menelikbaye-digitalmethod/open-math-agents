import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1

-- Credit: @JinhyeokYun. Extends @CodeWhale44's reduction #86719.
/-!
# Classification of the three simple prime suppliers

In the z = 11 branch the binary component supplies 5, while 11^e+1 supplies 61
because e is 2 modulo 4. Successor closure adds 3 and 31. Nine known simple
primes contribute at least 27 powers of 2 to the product of their successors.
This gives the search its binary exponent lower bound of 26; the lower bound on
the exponent of 11 is 6. For each candidate triple the finite certificate first
adds the known odd prime divisors of simple successors. Shared suppliers of an
odd prime are unique. The remaining exclusions use the prime-frontier search
of @aroth01 and @cristian-frunze, here with both binary/exceptional component
primes 5 and 61 closed. The kernel checks the search rows and the exhaustive
finite classification. The two excluded numbers would supply the same prime as
q or r and thus would have to equal the corresponding supplier.
-/
namespace OMA.P_Erdos1052_suppliers11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow
  zleaf_form zleaf_bound)


-- Section 1. The checks, as computable functions on lists of numbers. The repeated prime `z` is a parameter.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++
      (if c ≤ N then (subProdsLe (N / c) t).map (fun v => c*v) else [])

/-- A trial divisor chosen from the observed frontier by integer comparisons.
The checker verifies proper divisibility again for every candidate. -/
def chooseDivisor (v : ℕ) : ℕ :=
  if v % 3 = 0 then 3 else if v % 5 = 0 then 5 else if v % 7 = 0 then 7 else
    (if v < 3543121 then (if v < 242131 then (if v < 39247 then (if v < 10921 then (if v < 2047 then (if v < 703 then 11 else (if v < 1891 then 19 else 31)) else (if v < 4063 then 23 else (if v < 5587 then 17 else 37))) else (if v < 19177 then (if v < 14263 then 67 else 17) else (if v < 30733 then (if v < 28543 then 127 else 17) else (if v < 32761 then 73 else 181)))) else (if v < 78451 then (if v < 56641 then (if v < 41623 then 13 else (if v < 42583 then 107 else 97)) else (if v < 61951 then 13 else 41)) else (if v < 121087 then (if v < 88063 then 19 else (if v < 89407 then 83 else 29)) else (if v < 228931 then (if v < 180223 then 19 else 229) else (if v < 234253 then 19 else 433))))) else (if v < 936841 then (if v < 452881 then (if v < 306673 then (if v < 242167 then 17 else (if v < 262141 then 23 else 11)) else (if v < 357631 then (if v < 313807 then 73 else 13) else (if v < 360403 then 43 else 383))) else (if v < 524191 then (if v < 457777 then 11 else (if v < 468511 then 31 else 257)) else (if v < 704383 then (if v < 681343 then 19 else 13) else (if v < 933133 then 43 else 23)))) else (if v < 1725943 then (if v < 1048441 then (if v < 936847 then 43 else (if v < 991231 then 271 else 23)) else (if v < 1255231 then (if v < 1048567 then 17 else 13) else (if v < 1362943 then 79 else 83))) else (if v < 1982221 then (if v < 1825783 then 23 else (if v < 1866271 then 17 else 11)) else (if v < 2096887 then (if v < 2096767 then 397 else 233) else (if v < 2883583 then 13 else 743)))))) else (if v < 29984767 then (if v < 7748221 then (if v < 4193767 then (if v < 3747367 then (if v < 3651583 then 457 else (if v < 3732601 then 13 else 23)) else (if v < 3748063 then 13 else (if v < 3964927 then 11 else 17))) else (if v < 5153587 then (if v < 5020927 then 41 else (if v < 5152663 then 367 else 397)) else (if v < 7465207 then (if v < 5767123 then 23 else 61) else (if v < 7494751 then 67 else 11)))) else (if v < 14930407 then (if v < 8388607 then (if v < 7928401 then 13 else (if v < 8387551 then 13 else 137)) else (if v < 11270143 then (if v < 10041811 then 47 else 13) else (if v < 11532223 then 31 else 23))) else (if v < 15794143 then (if v < 14992381 then 139 else (if v < 15496447 then 2953 else 149)) else (if v < 21807103 then (if v < 15856807 then 41 else 389) else (if v < 23068627 then 773 else 149))))) else (if v < 117191887 then (if v < 59721631 then (if v < 31713607 then (if v < 30992887 then 1399 else (if v < 31713571 then 17 else 367)) else (if v < 41058643 then (if v < 33554431 then 149 else 31) else (if v < 56689951 then 4951 else 17))) else (if v < 82117243 then (if v < 59969527 then 47 else (if v < 63438847 then 61 else 631)) else (if v < 86867791 then (if v < 85230463 then 13 else 3631) else (if v < 92257663 then 19 else 47)))) else (if v < 226759807 then (if v < 134217343 then (if v < 119443213 then 1571 else (if v < 123971551 then 5501 else 11)) else (if v < 170460883 then (if v < 164916223 then 13 else 43) else (if v < 184548841 then 227 else 317))) else (if v < 318828751 then (if v < 234383731 then 41 else (if v < 239878111 then 23 else 11)) else (if v < 347471167 then (if v < 329832403 then 41 else 43) else (if v < 479756287 then 73 else 23)))))))

def comp (v : ℕ) : Bool :=
  let d := chooseDivisor v
  Nat.blt 1 d && Nat.blt d v && Nat.beq (v % d) 0

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 5 && c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 5 && y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `z ^ j ≤ N` and `d` a product of distinct open members of
`X` with `z ^ j * d ≤ N`, the only number `2 ^ i * z ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
  (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
    (subProdsLe (N / z ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N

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

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- The number of `j ≥ 1` with `z ^ j ≤ N`: the fibers `2 ^ k * z ^ j - 1` that are bounded one by one. -/
def jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 26 + 1) * (z ^ 6 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
      (2 * 2 ^ 26 * z ^ 6 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (z : ℕ) (X : List ℕ) (N : ℕ) : Bool := lowOkA z (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes of `n = 2 ^ m * z ^ e * ∏ P` (`K = z ^ e`, `K' = 1 + z ^ e`,
`6 ≤ e`, `m = 2 mod 4`). -/
structure Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop where
  hz : z.Prime
  hz5 : 5 ≤ z
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p
  hK0 : 0 < K
  hKK : K ≤ K'
  hKq : (K' : ℚ) / K ≤ ((z : ℚ) ^ 6 + 1) / (z : ℚ) ^ 6
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  hm : 26 ≤ m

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

private theorem posProd : ∀ l : List ℕ, (∀ c ∈ l, c.Prime) → 0 < l.prod
  | [], _ => by decide
  | x::t, h => Nat.mul_pos (h x List.mem_cons_self).pos (posProd t (fun c hc => h c (List.mem_cons_of_mem x hc)))

theorem mem_subProdsLe : ∀ (N : ℕ) (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | _, [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | N, c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have dp : 0 < d := Nat.pos_of_dvd_of_pos hd (posProd _ hl)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    apply List.mem_append.mpr
    by_cases cd : c ∣ d
    · have low := (Nat.le_of_dvd dp cd).trans hdN
      obtain ⟨j,rfl⟩ := cd
      right
      rw [if_pos low,List.mem_map]
      exact ⟨j,mem_subProdsLe (N/c) t ht j (Nat.dvd_of_mul_dvd_mul_left hc.pos hd)
        ((Nat.le_div_iff_mul_le hc.pos).mpr (by simpa only [Nat.mul_comm] using hdN)),rfl⟩
    · have co : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr cd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right co hd) hdN)
termination_by _ l => l.length

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  cases h : comp p with
  | false => rfl
  | true =>
    simp only [comp, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with he | he <;> omega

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

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 5) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h5,h61⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 5 && c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 5 && c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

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

theorem cand_mem {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands z X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hz1 : z ≠ 1 := by
    have := C.hz5
    omega
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 z hz1
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * z ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ z := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc5 p hp (e ▸ hcp)) (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : z ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < z ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (z ^ j * d) := by rw [hiu, hjd]
  have hwN : z ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (z ^ j * d) ≤ 2 ^ i * (z ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < z ^ j := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hzjN : z ^ j ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hjlt : j < Nat.log2 N + 2 := by
    have h1 : 2 ^ j ≤ z ^ j := Nat.pow_le_pow_left (by have := C.hz5; omega) j
    have h2 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    by_contra hge
    have h3 : 2 ^ (Nat.log2 N + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    rw [pow_succ] at h3
    omega
  have hmem : d ∈ subProdsLe (N / z ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands z X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ}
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
  have hK' : 0 < K' := lt_of_lt_of_le C.hK0 C.hKK
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (K * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul C.hKK (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.hK0
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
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

/-- The leaves `2 ^ k * z ^ j - 1` that are at least `N`: the fibers `j = i, ..., i + J - 1` one by one, the
others together. -/
theorem zfib {z N : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) : ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (i + J) / ((z : ℚ) ^ (i + J) - 3))
  | 0, i, L, hi, hL, _ => by
    rw [pow_zero, one_mul, add_zero]
    exact zleaf_bound hz i hi L hL
  | J + 1, i, L, hi, hL, hLN => by
    classical
    have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
    have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
    have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have h1 : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      refine tail_bound _ _ N rfl (by omega) (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
        (fun q hq q' hq' hlt => ?_)
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hq').2
      have hzi : 0 < z ^ i := Nat.pos_of_ne_zero (by positivity)
      have hkk : k < k' := by
        by_contra hge
        have := Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
        omega
      have h3 : 2 ^ (k + 1) * z ^ i ≤ 2 ^ k' * z ^ i :=
        Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkk)
      have e : 2 ^ (k + 1) * z ^ i = 2 * (2 ^ k * z ^ i) := by ring
      omega
    have h2 := zfib hz hN J (i + 1) (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i)) (by omega)
      (fun q hq => by
        obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, j, hk, hj, hkj⟩ := hL q hqL
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hlt
        have hji : j = i := by omega
        exact hne ⟨k, hji ▸ hkj⟩)
      (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
    have h0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) := Finset.prod_nonneg fun q hq => by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hN.trans (hLN q (Finset.mem_filter.mp hq).1)
      exact div_nonneg (by linarith) (by linarith)
    rw [← hsplit]
    calc (∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))
        ≤ (((N : ℚ) + 1) / ((N : ℚ) - 3)) * ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J *
            ((z : ℚ) ^ (i + 1 + J) / ((z : ℚ) ^ (i + 1 + J) - 3))) := mul_le_mul h1 h2 h0 hT0
      _ = (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (i + (J + 1)) / ((z : ℚ) ^ (i + (J + 1)) - 3)) := by
          rw [pow_succ, show i + 1 + J = i + (J + 1) by ring]
          ring

theorem final_ineq {z S Pi N E J : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 26 + 1) * (z ^ 6 + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ 26 * z ^ 6 * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)) :
    (1 + 1 / (2 : ℚ) ^ 26) * (((z : ℚ) ^ 6 + 1) / (z : ℚ) ^ 6) * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hz3 : 3 < z ^ (J + 1) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
  obtain ⟨w, hw⟩ : ∃ w, z ^ (J + 1) = w + 3 := ⟨z ^ (J + 1) - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  have ew : w + 3 - 3 = w := by omega
  rw [e1, e3, hw, ew] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hwq : (0 : ℚ) < w := by exact_mod_cast (by omega : 0 < w)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have hwz : ((z : ℚ)) ^ (J + 1) = w + 3 := by exact_mod_cast hw
  have e : (1 + 1 / (2 : ℚ) ^ 26) * (((z : ℚ) ^ 6 + 1) / (z : ℚ) ^ 6) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ 26 + 1) * ((z : ℚ) ^ 6 + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ 26 * (z : ℚ) ^ 6 * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    have e6 : (w : ℚ) + 3 - 3 = w := by ring
    rw [hwz, e4, e5, e6, div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk z X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  have hz4 : 4 ≤ z := by
    have := C.hz5
    omega
  have hz2 : z ≠ 2 := by
    have := C.hz5
    omega
  classical
  obtain ⟨g, hg⟩ := exists_child ({z} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({z} : Finset ℕ) → c ≠ z := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
    refine mem_opens hcX (fun e => C.hc5 q hqP (e ▸ (hg q).1)) (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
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
  -- the leaves with z | q + 1, fiber by fiber
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ jOf z N * ((z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3)) := by
    refine zfib hz4 hN5 (jOf z N) 1 _ le_rfl (fun q hq => ?_)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    have hqP := hRP q hqR
    refine zleaf_form C.hz hz2 (C.hP q hqP).1 (C.hP q hqP).2 ((hg q).2.1 (not_not.mp hg1')) ?_
    rintro ⟨k, hk⟩
    rw [hk] at hzq
    have := (Nat.prime_dvd_prime_iff_eq C.hz Nat.prime_two).mp (C.hz.dvd_of_dvd_pow hzq)
    exact hz2 this
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1),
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => z ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hz3 : (3 : ℚ) < (z : ℚ) ^ (1 + jOf z N) := by
    have h1 : 3 < z ^ (1 + jOf z N) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
    exact_mod_cast h1
  have hZ0 : (0 : ℚ) ≤ (z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3) :=
    div_nonneg (by linarith) (by linarith)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    rw [← hsplit1, ← hsplit2]
    have hBC : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
          (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)) := by
      have h := mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (mul_nonneg (pow_nonneg hT0 _) hZ0)
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ, add_comm 1 (jOf z N)]
      ring
    exact mul_le_mul hprodA hBC
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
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
  have hfin := final_ineq hz4 hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 26 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 26) * (((z : ℚ) ^ 6 + 1) / (z : ℚ) ^ 6) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 26) * (((z : ℚ) ^ 6 + 1) / (z : ℚ) ^ 6) :=
      mul_le_mul (by linarith) C.hKq hKq0 (by positivity)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
            ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 26) * (((z : ℚ) ^ 6 + 1) / (z : ℚ) ^ 6) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
            ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
              ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

def base : List (ℕ) :=
  [3, 5, 7, 31, 61, 127, 223, 241, 967]

def edges : List (ℕ × ℕ) :=
  [(5, 3), (61, 31), (223, 7), (1783, 223), (1933, 967), (5503, 43), (58321, 241), (82903, 43), (82903, 241), (240283, 43), (240283, 127), (429943, 223), (429943, 241), (493567, 241), (676147, 127), (680767, 967), (699007, 43), (699007, 127), (933151, 241), (979423, 127), (979423, 241), (1283083, 241), (1326463, 43), (1326463, 241), (1397761, 127), (1397761, 5503), (1725127, 223), (1725127, 967), (1811527, 127), (1811527, 1783), (1829563, 43), (1829563, 967), (2704591, 127), (3726823, 241), (3726823, 1933), (5286247, 43), (5286247, 127), (7295551, 43), (7295551, 241), (7457503, 241), (7457503, 967), (9458767, 223), (9458767, 241), (15841393, 967), (15841393, 8191), (20042041, 43), (20042041, 241), (20042041, 967), (29719777, 127), (29719777, 967), (41178727, 967), (41178727, 5323)]

def squares : List (ℕ × ℕ) :=
  []

def closedHits : List (ℕ × ℕ) :=
  []

def collisions : List (ℕ × ℕ × ℕ) :=
  [(1783, 429943, 223), (1783, 1725127, 223), (1783, 9458767, 223), (1933, 680767, 967), (1933, 1725127, 967), (1933, 1829563, 967), (1933, 7457503, 967), (1933, 15841393, 967), (1933, 20042041, 967), (1933, 29719777, 967), (1933, 41178727, 967), (5503, 82903, 43), (5503, 240283, 43), (5503, 699007, 43), (5503, 1326463, 43), (5503, 1829563, 43), (5503, 5286247, 43), (5503, 7295551, 43), (5503, 20042041, 43), (58321, 82903, 241), (58321, 429943, 241), (58321, 493567, 241), (58321, 933151, 241), (58321, 979423, 241), (58321, 1283083, 241), (58321, 1326463, 241), (58321, 3726823, 241), (58321, 7295551, 241), (58321, 7457503, 241), (58321, 9458767, 241), (58321, 20042041, 241), (82903, 240283, 43), (82903, 429943, 241), (82903, 493567, 241), (82903, 699007, 43), (82903, 933151, 241), (82903, 979423, 241), (82903, 1283083, 241), (82903, 1326463, 43), (82903, 1829563, 43), (82903, 3726823, 241), (82903, 5286247, 43), (82903, 7295551, 43), (82903, 7457503, 241), (82903, 9458767, 241), (82903, 20042041, 43), (240283, 676147, 127), (240283, 699007, 43), (240283, 979423, 127), (240283, 1326463, 43), (240283, 1397761, 127), (240283, 1811527, 127), (240283, 1829563, 43), (240283, 2704591, 127), (240283, 5286247, 43), (240283, 7295551, 43), (240283, 20042041, 43), (240283, 29719777, 127), (429943, 493567, 241), (429943, 933151, 241), (429943, 979423, 241), (429943, 1283083, 241), (429943, 1326463, 241), (429943, 1725127, 223), (429943, 3726823, 241), (429943, 7295551, 241), (429943, 7457503, 241), (429943, 9458767, 223), (429943, 20042041, 241), (493567, 933151, 241), (493567, 979423, 241), (493567, 1283083, 241), (493567, 1326463, 241), (493567, 3726823, 241), (493567, 7295551, 241), (493567, 7457503, 241), (493567, 9458767, 241), (493567, 20042041, 241), (676147, 699007, 127), (676147, 979423, 127), (676147, 1397761, 127), (676147, 1811527, 127), (676147, 2704591, 127), (676147, 5286247, 127), (676147, 29719777, 127), (680767, 1725127, 967), (680767, 1829563, 967), (680767, 7457503, 967), (680767, 15841393, 967), (680767, 20042041, 967), (680767, 29719777, 967), (680767, 41178727, 967), (699007, 979423, 127), (699007, 1326463, 43), (699007, 1397761, 127), (699007, 1811527, 127), (699007, 1829563, 43), (699007, 2704591, 127), (699007, 5286247, 43), (699007, 7295551, 43), (699007, 20042041, 43), (699007, 29719777, 127), (933151, 979423, 241), (933151, 1283083, 241), (933151, 1326463, 241), (933151, 3726823, 241), (933151, 7295551, 241), (933151, 7457503, 241), (933151, 9458767, 241), (933151, 20042041, 241), (979423, 1283083, 241), (979423, 1326463, 241), (979423, 1397761, 127), (979423, 1811527, 127), (979423, 2704591, 127), (979423, 3726823, 241), (979423, 5286247, 127), (979423, 7295551, 241), (979423, 7457503, 241), (979423, 9458767, 241), (979423, 20042041, 241), (979423, 29719777, 127), (1283083, 1326463, 241), (1283083, 3726823, 241), (1283083, 7295551, 241), (1283083, 7457503, 241), (1283083, 9458767, 241), (1283083, 20042041, 241), (1326463, 1829563, 43), (1326463, 3726823, 241), (1326463, 5286247, 43), (1326463, 7295551, 43), (1326463, 7457503, 241), (1326463, 9458767, 241), (1326463, 20042041, 43), (1397761, 1811527, 127), (1397761, 2704591, 127), (1397761, 5286247, 127), (1397761, 29719777, 127), (1725127, 1829563, 967), (1725127, 7457503, 967), (1725127, 9458767, 223), (1725127, 15841393, 967), (1725127, 20042041, 967), (1725127, 29719777, 967), (1725127, 41178727, 967), (1811527, 2704591, 127), (1811527, 5286247, 127), (1811527, 29719777, 127), (1829563, 5286247, 43), (1829563, 7295551, 43), (1829563, 7457503, 967), (1829563, 15841393, 967), (1829563, 20042041, 43), (1829563, 29719777, 967), (1829563, 41178727, 967), (2704591, 5286247, 127), (2704591, 29719777, 127), (3726823, 7295551, 241), (3726823, 7457503, 241), (3726823, 9458767, 241), (3726823, 20042041, 241), (5286247, 7295551, 43), (5286247, 20042041, 43), (5286247, 29719777, 127), (7295551, 7457503, 241), (7295551, 9458767, 241), (7295551, 20042041, 43), (7457503, 9458767, 241), (7457503, 15841393, 967), (7457503, 20042041, 241), (7457503, 29719777, 967), (7457503, 41178727, 967), (9458767, 20042041, 241), (15841393, 20042041, 967), (15841393, 29719777, 967), (15841393, 41178727, 967), (20042041, 29719777, 967), (20042041, 41178727, 967), (29719777, 41178727, 967)]

def pOptions : List (ℕ) :=
  [240283, 676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247]

def qOptions : List (ℕ) :=
  [58321, 82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]

def rOptions : List (ℕ) :=
  [680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727]

def allowed : List (ℕ × ℕ × ℕ) :=
  [(1, 3, 0), (1, 3, 7), (1, 4, 0), (1, 4, 7), (1, 6, 0), (1, 6, 7), (1, 10, 3), (3, 5, 0), (3, 5, 7), (4, 3, 0), (4, 3, 7), (4, 4, 0), (4, 4, 7), (4, 6, 0), (4, 6, 7), (4, 10, 3), (5, 3, 0), (5, 4, 0), (5, 6, 0), (5, 10, 3), (6, 3, 0), (6, 3, 7), (6, 4, 0), (6, 4, 7), (6, 6, 0), (6, 6, 7), (6, 10, 3)]

def wanted : List (ℕ) :=
  [1783, 5323, 5503, 8191]

def extendKnown (X : List ℕ) : List ℕ :=
  (X ++ (edges.filter (fun e => decide (e.1 ∈ X))).map Prod.snd).dedup

def slowClose (xs : List ℕ) : List ℕ :=
  (List.range 3).foldl (fun X _ => extendKnown X) (base ++ xs).dedup

def closureRows : List (ℕ × List ℕ) :=
  [(43,[43]), (1783,[7, 223, 1783]), (1933,[967, 1933]), (5323,[5323]), (5503,[43, 5503]), (8191,[8191]), (9811,[9811]), (16381,[16381]), (30271,[30271]), (58321,[241, 58321]), (78487,[78487]), (82903,[43, 241, 82903]), (117127,[117127]), (131071,[131071]), (215863,[215863]), (228223,[228223]), (234211,[234211]), (240283,[43, 127, 240283]), (306847,[306847]), (429943,[7, 223, 241, 429943]), (468421,[468421]), (493567,[241, 493567]), (524287,[524287]), (676147,[127, 676147]), (680767,[967, 680767]), (699007,[43, 127, 699007]), (933151,[241, 933151]), (979423,[127, 241, 979423]), (1283083,[241, 1283083]), (1326463,[43, 241, 1326463]), (1397761,[43, 127, 5503, 1397761]), (1725127,[7, 223, 967, 1725127]), (1811527,[7, 127, 223, 1783, 1811527]), (1829563,[43, 967, 1829563]), (2704591,[127, 2704591]), (3726823,[241, 967, 1933, 3726823]), (5286247,[43, 127, 5286247]), (7295551,[43, 241, 7295551]), (7457503,[241, 967, 7457503]), (9458767,[7, 223, 241, 9458767]), (15841393,[967, 8191, 15841393]), (20042041,[43, 241, 967, 20042041]), (29719777,[127, 967, 29719777]), (41178727,[967, 5323, 41178727])]

def closureOne (v : ℕ) : List ℕ :=
  (closureRows.lookup v).getD [v]

def closeKnown (xs : List ℕ) : List ℕ := (base ++ xs.flatMap closureOne).dedup

def invalid (X : List ℕ) : Bool :=
  decide (13 ∈ X) || squares.any (fun e => decide (e.1 ∈ X)) ||
  closedHits.any (fun e => decide (e.1 ∈ X)) ||
  collisions.any (fun e => decide (e.1 ∈ X ∧ e.2.1 ∈ X))

structure Rule where
  inputs : List ℕ
  missing : ℕ
  rootIx : ℕ
deriving DecidableEq, Repr

def excludedList (v : ℕ) : List ℕ := if v = 0 then [11,13] else [11,13,v]

def quickPick (X Y l : List ℕ) : Option (ℕ × List ℕ) :=
  let live := l.filter (fun v => !dead X Y v)
  (minOpt live).map (fun y => (y,live.filter (fun v => v != y)))

theorem quickPick_some (X Y l : List ℕ) (y : ℕ) (rest : List ℕ)
    (h : quickPick X Y l = some (y,rest)) :
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
    (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ rest) ∧ ∀ v ∈ rest, v ∈ l := by
  let live := l.filter (fun v => !dead X Y v)
  have alive : ∀ v, v ∈ live ↔ v ∈ l ∧ dead X Y v = false := by
    intro v
    simp [live]
  change (minOpt live).map _ = _ at h
  cases he : minOpt live with
  | none => simp [he] at h
  | some q =>
    rw [he] at h
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨mem,least⟩ := minOpt_some live q he
    exact ⟨((alive q).mp mem).1, ((alive q).mp mem).2,
      fun v hv hd => least v ((alive v).mpr ⟨hv,hd⟩),
      fun v hv hd hneq => List.mem_filter.mpr ⟨(alive v).mpr ⟨hv,hd⟩, by simpa using hneq⟩,
      fun v hv => ((alive v).mp (List.mem_filter.mp hv).1).1⟩

/-- The tag tells the kernel which inequality or transition to verify. At a split
the following eleven bits give the bit length of its first certificate. -/
def guided (z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | fuel+1, code, X,Y,N,O,S,P,l =>
    match code % 8 with
    | 0 => upOkA P S
    | 1 => lowOkA z O S P N
    | 2 => holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N)
    | 3 => l.all (dead X Y) &&
        guided z holes fuel (code / 8) X Y (2*N-1) O S P (candsA z O (2*N-1))
    | 4 => match quickPick X Y l with
      | none => false
      | some (y,rest) =>
        guided z holes fuel (code / 16384) (y::X) Y y (opensCons y X O) ((y+1)*S) (y*P)
          (candsA z (opensCons y X O) y) &&
        guided z holes fuel ((code / 16384) >>> ((code / 8) % 2048)) X (y::Y) N O S P rest
    | _ => false

theorem guided_sound {z m K D : ℕ} {P : Finset ℕ} (C : Ctx z P m K D) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ f code X Y N O S Pi l, O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands z X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands z X N) →
      guided z holes f code X Y N O S Pi l = true → St P X Y N → False
  | 0, _,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_ => by cases h
  | f+1,code,X,Y,N,O,S,Pi,l,hO,hS,hPi,hN,hI,hII,h,hs => by
    subst hO hS hPi
    unfold guided at h
    split at h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · obtain ⟨⟨x,y,n⟩,hmem,eq⟩ := List.any_eq_true.mp h
      rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq] at eq
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
      exact hh _ _ _ hmem hs
    · obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp h
      refine guided_sound C holes hh f _ X Y (2*N-1) _ _ _ _ rfl rfl rfl (by omega)
        (fun _ hv _ => hv) (fun _ hv => hv) hr (extend C hs (by omega) fun v hv hd => ?_)
      have e := List.all_eq_true.mp ha v (hI v hv hd)
      rw [e] at hd
      contradiction
    · split at h
      · contradiction
      · rename_i y rest hsome
        obtain ⟨hy,hyd,hymin,hrest,hsub⟩ := quickPick_some X Y _ y rest hsome
        have hylt : y+1 < 2*N := by
          have c := hII y hy
          unfold cands candsA at c
          have e := (List.mem_filter.mp c).2
          rwa [Nat.blt_eq] at e
        have d := hyd
        unfold dead at d
        rw [Bool.or_eq_false_iff,Bool.or_eq_false_iff,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at d
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at d
          exact absurd d.1.2 (by simp)
        obtain ⟨inclCase,exclCase⟩ := Bool.and_eq_true_iff.mp h
        have ht : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        by_cases hp : y ∈ P
        · have hl : candsA z (opensCons y X (opens X)) y = cands z (y::X) y := by
            unfold cands
            rw [opens_cons]
          exact guided_sound C holes hh f _ (y::X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl
            (Nat.pos_of_ne_zero d.1.1.1) (fun _ hv _ => hl ▸ hv) (fun _ hv => hl ▸ hv) inclCase (incl ht hp hyX)
        · exact guided_sound C holes hh f _ X (y::Y) N _ _ _ _ rfl rfl rfl hN
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) exclCase (excl hs hp)
    · contradiction


abbrev SData := List ℕ × List ℕ × ℕ

def startRow (w : Rule) : SData := (closeKnown w.inputs,excludedList w.missing,3)

def cellCheck (s : SData) (children : List SData) (code : ℕ) : Bool :=
  let X := s.1
  let Y := s.2.1
  let N := s.2.2
  decide (1 ≤ N) && guided 11 children 90 code X Y N (opens X) (succProd X) X.prod (cands 11 X N)

def DeadState (s : SData) : Prop := ∀ {m K D : ℕ} {P : Finset ℕ}, Ctx 11 P m K D → St P s.1 s.2.1 s.2.2 → False

def rows0 : List Rule :=
  [⟨[58321, 676147, 680767], 0, 111⟩]

def rows1 : List Rule :=
  [⟨[58321, 680767, 2704591], 0, 170⟩]

def rows2 : List Rule :=
  [⟨[58321, 680767, 1397761], 0, 223⟩]

def rows3 : List Rule :=
  [⟨[58321, 680767, 1811527], 0, 248⟩]

def rows4 : List Rule :=
  [⟨[493567, 1811527, 41178727], 0, 271⟩]

def rows5 : List Rule :=
  [⟨[933151, 1811527, 41178727], 0, 285⟩, ⟨[58321, 1397761, 15841393], 0, 293⟩, ⟨[429943, 5286247, 15841393], 0, 294⟩]

def rows6 : List Rule :=
  [⟨[58321, 676147, 41178727], 0, 309⟩, ⟨[58321, 1397761, 41178727], 0, 317⟩]

def rows7 : List Rule :=
  [⟨[58321, 676147, 15841393], 0, 327⟩, ⟨[58321, 2704591, 15841393], 0, 336⟩, ⟨[240283, 493567, 41178727], 0, 337⟩, ⟨[1326463, 1811527, 41178727], 0, 338⟩]

def rows8 : List Rule :=
  [⟨[1283083, 1811527, 41178727], 0, 347⟩, ⟨[58321, 2704591, 41178727], 0, 357⟩, ⟨[58321, 699007, 41178727], 0, 358⟩, ⟨[429943, 41178727], 0, 359⟩]

def rows9 : List Rule :=
  [⟨[676147, 933151, 15841393], 0, 363⟩, ⟨[58321, 1811527, 41178727], 0, 367⟩, ⟨[493567, 676147, 15841393], 0, 371⟩, ⟨[493567, 676147, 680767], 5503, 375⟩, ⟨[676147, 680767, 933151], 5503, 379⟩, ⟨[493567, 5286247, 15841393], 0, 380⟩]

def rows10 : List Rule :=
  [⟨[676147, 680767, 1283083], 5503, 384⟩, ⟨[493567, 680767, 2704591], 5503, 388⟩, ⟨[680767, 933151, 2704591], 5503, 392⟩, ⟨[680767, 1283083, 2704591], 5503, 396⟩, ⟨[676147, 1283083, 15841393], 0, 400⟩, ⟨[240283, 933151, 41178727], 0, 401⟩, ⟨[240283, 9458767, 15841393], 0, 402⟩]

def rows11 : List Rule :=
  [⟨[933151, 2704591, 15841393], 0, 406⟩, ⟨[493567, 2704591, 15841393], 0, 410⟩, ⟨[1283083, 2704591, 15841393], 0, 414⟩, ⟨[680767, 979423], 5503, 418⟩, ⟨[676147, 7457503], 5503, 422⟩, ⟨[676147, 933151, 41178727], 5503, 424⟩]

def rows12 : List Rule :=
  [⟨[58321, 1811527, 15841393], 0, 428⟩, ⟨[979423, 15841393], 0, 432⟩, ⟨[2704591, 7457503], 5503, 436⟩, ⟨[493567, 1397761, 15841393], 0, 439⟩, ⟨[933151, 1397761, 15841393], 0, 442⟩, ⟨[1283083, 1397761, 15841393], 0, 445⟩, ⟨[493567, 676147, 41178727], 5503, 447⟩, ⟨[676147, 9458767, 41178727], 0, 448⟩]

def rows13 : List Rule :=
  [⟨[676147, 1283083, 41178727], 5503, 450⟩, ⟨[493567, 2704591, 41178727], 5503, 452⟩, ⟨[933151, 2704591, 41178727], 5503, 454⟩, ⟨[1283083, 2704591, 41178727], 5503, 456⟩, ⟨[58321, 240283, 680767], 0, 458⟩, ⟨[58321, 680767, 699007], 0, 460⟩, ⟨[58321, 1829563], 0, 462⟩, ⟨[58321, 680767, 5286247], 0, 464⟩, ⟨[979423, 41178727], 5503, 466⟩, ⟨[493567, 680767], 5323, 468⟩, ⟨[699007, 9458767, 15841393], 0, 469⟩]

def rows14 : List Rule :=
  [⟨[680767, 933151], 5323, 471⟩, ⟨[680767, 1283083], 5323, 473⟩, ⟨[82903, 680767], 0, 475⟩, ⟨[493567, 680767, 1811527], 5503, 477⟩, ⟨[493567, 1811527, 15841393], 0, 479⟩, ⟨[680767, 933151, 1811527], 5503, 481⟩, ⟨[933151, 1811527, 15841393], 0, 483⟩, ⟨[680767, 1283083, 1811527], 5503, 485⟩, ⟨[1283083, 1811527, 15841393], 0, 487⟩, ⟨[493567, 680767], 1783, 489⟩, ⟨[680767, 933151], 1783, 491⟩, ⟨[2704591, 9458767, 41178727], 0, 492⟩]

def rows15 : List Rule :=
  [⟨[680767, 1283083], 1783, 494⟩, ⟨[676147, 7457503], 5323, 496⟩, ⟨[680767, 979423], 5323, 498⟩, ⟨[2704591, 7457503], 5323, 500⟩, ⟨[240283, 493567, 680767], 0, 502⟩, ⟨[240283, 680767, 933151], 0, 504⟩, ⟨[240283, 680767, 1283083], 0, 506⟩, ⟨[493567, 680767, 699007], 0, 508⟩, ⟨[680767, 699007, 933151], 0, 510⟩, ⟨[680767, 699007, 1283083], 0, 512⟩, ⟨[493567, 680767, 5286247], 0, 514⟩, ⟨[58321, 5286247, 41178727], 0, 515⟩, ⟨[82903, 1811527, 41178727], 0, 516⟩]

def rows16 : List Rule :=
  [⟨[493567, 1829563], 0, 518⟩, ⟨[676147, 933151, 1829563], 0, 520⟩, ⟨[680767, 1326463], 0, 522⟩, ⟨[676147, 680767, 7295551], 0, 524⟩, ⟨[933151, 1829563], 0, 526⟩, ⟨[680767, 2704591, 7295551], 0, 528⟩, ⟨[680767, 933151, 5286247], 0, 530⟩, ⟨[680767, 1283083, 5286247], 0, 532⟩, ⟨[676147, 7457503], 1783, 534⟩, ⟨[680767, 979423], 1783, 536⟩, ⟨[2704591, 7457503], 1783, 538⟩, ⟨[1283083, 1829563], 0, 540⟩, ⟨[5286247, 9458767, 15841393], 0, 541⟩]

def rows17 : List Rule :=
  [⟨[240283, 7457503], 0, 543⟩, ⟨[1811527, 7457503], 5503, 545⟩, ⟨[699007, 7457503], 0, 547⟩, ⟨[979423, 1829563], 0, 549⟩, ⟨[5286247, 7457503], 0, 551⟩, ⟨[493567, 680767], 8191, 553⟩, ⟨[676147, 680767, 933151], 8191, 555⟩, ⟨[676147, 680767, 1283083], 8191, 557⟩, ⟨[680767, 933151], 8191, 559⟩, ⟨[680767, 1283083], 8191, 561⟩, ⟨[680767, 979423], 8191, 563⟩, ⟨[7457503], 8191, 564⟩, ⟨[2704591, 7457503], 8191, 565⟩, ⟨[58321, 240283, 41178727], 0, 566⟩, ⟨[933151, 5286247, 15841393], 0, 567⟩]

def rows18 : List Rule :=
  [⟨[240283, 1283083, 41178727], 0, 568⟩, ⟨[82903, 41178727], 0, 569⟩, ⟨[493567, 699007, 41178727], 0, 570⟩, ⟨[493567, 41178727], 1783, 571⟩, ⟨[676147, 933151, 41178727], 1783, 572⟩, ⟨[676147, 1283083, 41178727], 1783, 573⟩, ⟨[979423, 41178727], 1783, 574⟩, ⟨[933151, 41178727], 1783, 575⟩, ⟨[1283083, 41178727], 1783, 576⟩, ⟨[58321, 1811527, 1829563], 0, 577⟩, ⟨[58321, 1725127], 0, 578⟩, ⟨[429943, 680767], 0, 579⟩, ⟨[82903, 680767, 1811527], 0, 580⟩, ⟨[493567, 1725127], 0, 581⟩, ⟨[676147, 933151, 1725127], 0, 582⟩, ⟨[676147, 1283083, 1725127], 0, 583⟩, ⟨[676147, 680767, 9458767], 0, 584⟩, ⟨[493567, 680767, 1811527], 5323, 585⟩, ⟨[493567, 1811527, 1829563], 0, 586⟩, ⟨[680767, 933151, 1811527], 5323, 587⟩, ⟨[680767, 1283083, 1811527], 5323, 588⟩, ⟨[58321, 5286247, 15841393], 0, 589⟩]

def rows19 : List Rule :=
  [⟨[1811527, 7457503], 5323, 590⟩, ⟨[933151, 1725127], 0, 591⟩, ⟨[1283083, 1725127], 0, 592⟩, ⟨[680767, 2704591, 9458767], 0, 593⟩, ⟨[676147, 1326463, 41178727], 0, 594⟩, ⟨[699007, 933151, 41178727], 0, 595⟩, ⟨[699007, 1283083, 41178727], 0, 596⟩, ⟨[979423, 1725127], 0, 597⟩, ⟨[1326463, 41178727], 0, 598⟩, ⟨[493567, 5286247, 41178727], 0, 599⟩, ⟨[933151, 5286247, 41178727], 0, 600⟩, ⟨[1283083, 5286247, 41178727], 0, 601⟩, ⟨[7295551, 41178727], 0, 602⟩, ⟨[493567, 680767, 1397761], 5323, 603⟩, ⟨[680767, 933151, 1397761], 5323, 604⟩, ⟨[680767, 1283083, 1397761], 5323, 605⟩, ⟨[1397761, 7457503], 5323, 606⟩, ⟨[2704591, 7295551, 41178727], 0, 607⟩, ⟨[493567, 41178727], 8191, 608⟩, ⟨[933151, 41178727], 8191, 609⟩, ⟨[1283083, 41178727], 8191, 610⟩, ⟨[979423, 41178727], 8191, 611⟩, ⟨[933151, 1811527, 1829563], 0, 612⟩, ⟨[429943, 699007, 15841393], 0, 613⟩]

def rows20 : List Rule :=
  [⟨[1283083, 1811527, 1829563], 0, 614⟩, ⟨[680767, 1326463, 1811527], 0, 615⟩, ⟨[680767, 1811527, 7295551], 0, 616⟩, ⟨[493567, 680767, 1397761], 8191, 617⟩, ⟨[680767, 933151, 1397761], 8191, 618⟩, ⟨[680767, 1283083, 1397761], 8191, 619⟩, ⟨[493567, 680767, 1811527], 8191, 620⟩, ⟨[680767, 933151, 1811527], 8191, 621⟩, ⟨[680767, 1283083, 1811527], 8191, 622⟩, ⟨[493567, 680767, 1397761], 1783, 623⟩, ⟨[680767, 933151, 1397761], 1783, 624⟩, ⟨[680767, 1283083, 1397761], 1783, 625⟩, ⟨[1397761, 7457503], 1783, 626⟩, ⟨[1811527, 7457503], 8191, 627⟩, ⟨[58321, 240283, 15841393], 0, 628⟩, ⟨[240283, 493567, 15841393], 0, 629⟩, ⟨[240283, 933151, 15841393], 0, 630⟩, ⟨[240283, 1283083, 15841393], 0, 631⟩, ⟨[82903, 15841393], 0, 632⟩, ⟨[676147, 1326463, 15841393], 0, 633⟩, ⟨[676147, 7295551, 15841393], 0, 634⟩, ⟨[58321, 699007, 15841393], 0, 635⟩, ⟨[493567, 699007, 15841393], 0, 636⟩, ⟨[699007, 933151, 15841393], 0, 637⟩, ⟨[699007, 1283083, 15841393], 0, 638⟩, ⟨[1397761, 7457503], 8191, 639⟩, ⟨[1326463, 15841393], 0, 640⟩, ⟨[2704591, 7295551, 15841393], 0, 641⟩, ⟨[1283083, 5286247, 15841393], 0, 642⟩]

def rows21 : List Rule :=
  [⟨[1811527, 7295551, 41178727], 0, 643⟩, ⟨[493567, 1397761, 41178727], 8191, 644⟩, ⟨[933151, 1397761, 41178727], 8191, 645⟩, ⟨[1283083, 1397761, 41178727], 8191, 646⟩, ⟨[493567, 1397761, 41178727], 1783, 647⟩, ⟨[933151, 1397761, 41178727], 1783, 648⟩, ⟨[1283083, 1397761, 41178727], 1783, 649⟩, ⟨[429943, 15841393], 0, 650⟩, ⟨[676147, 9458767, 15841393], 0, 651⟩, ⟨[2704591, 9458767, 15841393], 0, 652⟩, ⟨[58321, 1397761, 1725127], 0, 653⟩, ⟨[429943, 680767, 1397761], 0, 654⟩, ⟨[493567, 1397761, 1725127], 0, 655⟩, ⟨[933151, 1397761, 1725127], 0, 656⟩, ⟨[1283083, 1397761, 1725127], 0, 657⟩, ⟨[680767, 1397761, 9458767], 0, 658⟩, ⟨[82903, 1811527, 15841393], 0, 659⟩, ⟨[1326463, 1811527, 15841393], 0, 660⟩, ⟨[1811527, 7295551, 15841393], 0, 661⟩, ⟨[58321, 240283, 1725127], 0, 662⟩, ⟨[240283, 429943, 680767], 0, 663⟩, ⟨[240283, 493567, 1725127], 0, 664⟩, ⟨[240283, 933151, 1725127], 0, 665⟩, ⟨[240283, 1283083, 1725127], 0, 666⟩, ⟨[240283, 680767, 9458767], 0, 667⟩, ⟨[82903, 1725127], 0, 668⟩, ⟨[429943, 1829563], 0, 669⟩, ⟨[676147, 1326463, 1725127], 0, 670⟩, ⟨[676147, 1725127, 7295551], 0, 671⟩, ⟨[676147, 1829563, 9458767], 0, 672⟩, ⟨[58321, 699007, 1725127], 0, 673⟩, ⟨[429943, 680767, 699007], 0, 674⟩, ⟨[493567, 699007, 1725127], 0, 675⟩, ⟨[699007, 933151, 1725127], 0, 676⟩, ⟨[699007, 1283083, 1725127], 0, 677⟩, ⟨[680767, 699007, 9458767], 0, 678⟩, ⟨[1326463, 1725127], 0, 679⟩, ⟨[1725127, 2704591, 7295551], 0, 680⟩, ⟨[1829563, 2704591, 9458767], 0, 681⟩, ⟨[58321, 1725127, 5286247], 0, 682⟩, ⟨[429943, 680767, 5286247], 0, 683⟩, ⟨[493567, 1725127, 5286247], 0, 684⟩, ⟨[933151, 1725127, 5286247], 0, 685⟩, ⟨[1283083, 1725127, 5286247], 0, 686⟩, ⟨[680767, 5286247, 9458767], 0, 687⟩, ⟨[429943, 1397761, 41178727], 0, 688⟩, ⟨[1397761, 9458767, 41178727], 0, 689⟩, ⟨[240283, 429943, 41178727], 0, 690⟩, ⟨[240283, 9458767, 41178727], 0, 691⟩, ⟨[429943, 699007, 41178727], 0, 692⟩, ⟨[699007, 9458767, 41178727], 0, 693⟩, ⟨[429943, 5286247, 41178727], 0, 694⟩, ⟨[5286247, 9458767, 41178727], 0, 695⟩, ⟨[429943, 1397761, 15841393], 0, 696⟩, ⟨[1397761, 9458767, 15841393], 0, 697⟩, ⟨[240283, 429943, 15841393], 0, 698⟩]

def allRows : List Rule := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21

theorem checkBothParts {α : Type} (n : ℕ) {xs : List α} {p : α → Bool}
    (left : (xs.take n).all p = true) (right : (xs.drop n).all p = true) : xs.all p = true := by
  rw [← List.take_append_drop n xs,List.all_append,left,right] <;> rfl


def hintP0 : List (List (List ℕ)) :=
  [[[0, 49], [0, 203], [53], [29], [0, 169], [31], [58], [0, 107]], [[32], [32], [32], [32], [32], [32], [32], [32]], [[0, 204], [64], [53], [67], [0, 239], [57], [58], [0, 231]], [[0, 72], [0, 205], [53], [76], [0, 170], [57], [58], [0, 12]], [[0, 73], [0, 206], [53], [108], [0, 171], [57], [58], [0, 29]], [[49], [49], [49], [49], [49], [49], [49], [49]], [[0, 74], [0, 207], [53], [126], [0, 172], [57], [58], [0, 109]], [[50], [50], [50], [50], [50], [50], [50], [50]], [[4], [5], [6], [7], [8], [9], [10], [11]], [[56], [56], [53], [56], [56], [56], [56], [56]], [[88], [141], [53], [0, 94], [170], [57], [58], [173]], [[0, 208], [142], [53], [169], [0, 30], [57], [58], [0, 232]]]

def hintP1 : List (List (List ℕ)) :=
  [[[0, 0], [0, 119], [0, 51], [29], [0, 10], [31], [85], [0, 8]], [[0, 58], [0, 209], [40], [44], [0, 173], [46], [85], [0, 110]], [[0, 120], [64], [0, 210], [67], [0, 191], [69], [85], [0, 17]], [[0, 65, 54, 21, 99], [0, 122], [0, 81], [76], [0, 20], [78], [85], [0, 112, 43, 149]], [[0, 66, 56, 22, 102], [0, 132], [0, 85], [108], [0, 18], [110], [85], [0, 116, 36, 150]], [[80], [80], [80], [80], [80], [80], [80], [80]], [[0, 68, 57, 24, 103], [0, 133], [0, 92], [126], [0, 28], [128], [85], [0, 117, 45, 151]], [[0, 83], [0, 220], [129], [133], [0, 181], [135], [85], [0, 139]], [[4], [5], [6], [7], [8], [9], [10], [11]], [[0, 84], [0, 212], [151], [166], [0, 175], [168], [85], [0, 143]], [[88], [141], [152], [0, 89, 69, 35, 105], [170], [171], [85], [173]], [[0, 125], [142], [0, 213], [169], [0, 192], [174], [85], [0, 44]]]

def hintP2 : List (List (List ℕ)) :=
  [[[0, 50], [0, 214], [97], [29], [0, 176], [31], [102], [0, 16]], [[35], [35], [35], [35], [35], [35], [35], [35]], [[0, 215], [64], [97], [67], [0, 191], [69], [102], [0, 233]], [[0, 75], [0, 216], [97], [76], [0, 177], [78], [102], [0, 111]], [[0, 76], [0, 217], [97], [108], [0, 178], [101], [102], [0, 136]], [[93], [93], [93], [93], [93], [93], [93], [93]], [[0, 77], [0, 218], [97], [126], [0, 179], [101], [102], [0, 137]], [[94], [94], [94], [94], [94], [94], [94], [94]], [[4], [5], [6], [7], [8], [9], [10], [11]], [[100], [100], [97], [100], [100], [100], [100], [100]], [[88], [141], [97], [0, 96], [170], [101], [102], [173]], [[0, 219], [142], [97], [169], [0, 55], [101], [102], [0, 234]]]

def hintP3 : List (List (List ℕ)) :=
  [[[24], [24], [24], [24], [24], [24], [24], [24]], [[37], [37], [37], [37], [37], [37], [37], [37]], [[61], [61], [61], [61], [61], [61], [61], [61]], [[71], [71], [71], [71], [71], [71], [71], [71]], [[103], [103], [103], [103], [103], [103], [103], [103]], [[0, 90, 70, 34, 104], [0, 138], [0, 97], [119], [0, 38], [121], [122], [0, 115, 53, 152]], [[111], [111], [111], [111], [111], [111], [111], [111]], [[112], [112], [112], [112], [112], [112], [112], [112]], [[4], [5], [6], [7], [8], [9], [10], [11]], [[118], [118], [118], [118], [118], [118], [118], [118]], [[88], [119], [119], [119], [119], [119], [119], [119]], [[120], [120], [120], [119], [120], [120], [120], [120]]]

def hintP4 : List (List (List ℕ)) :=
  [[[0, 2], [0, 194], [16], [29], [0, 6], [19], [139], [0, 9]], [[12], [12], [12], [12], [12], [12], [12], [12]], [[0, 195], [64], [16], [67], [0, 237], [19], [139], [0, 229]], [[0, 164, 144, 158], [0, 196], [16], [76], [0, 40], [19], [139], [0, 188, 185]], [[0, 165, 145, 159], [0, 197], [16], [108], [0, 41], [19], [139], [0, 189, 186]], [[113], [113], [16], [113], [113], [19], [113], [113]], [[0, 166, 146, 160], [0, 198], [16], [126], [0, 42], [19], [139], [0, 190, 187]], [[15], [15], [15], [15], [15], [15], [15], [15]], [[4], [5], [6], [7], [8], [9], [10], [11]], [[18], [18], [16], [18], [18], [18], [18], [18]], [[88], [141], [16], [0, 167, 147, 180], [170], [19], [139], [173]], [[0, 199], [142], [16], [169], [0, 238], [19], [139], [0, 230]]]

def hintP5 : List (List (List ℕ)) :=
  [[[0, 3], [2], [0, 118], [29], [0, 37], [31], [149], [0, 19]], [[0, 121], [2], [40], [44], [0, 200], [46], [149], [0, 110]], [[1], [1], [1], [1], [1], [1], [1], [1]], [[0, 126, 59, 161], [2], [0, 127], [76], [0, 60], [78], [149], [0, 4]], [[0, 128, 61, 162], [2], [0, 153], [108], [0, 62], [110], [149], [0, 5]], [[114], [2], [114], [114], [114], [114], [114], [114]], [[0, 129, 63, 163], [2], [0, 155], [126], [0, 64], [128], [149], [0, 14]], [[0, 156], [2], [129], [133], [0, 201], [135], [149], [0, 139]], [[4], [2], [6], [7], [8], [9], [10], [11]], [[0, 157], [2], [151], [166], [0, 202], [168], [149], [0, 184]], [[88], [2], [152], [0, 131, 95, 168], [170], [171], [149], [173]], [[3], [2], [3], [3], [3], [3], [3], [3]]]

def hintP6 : List (List (List ℕ)) :=
  [[[0, 1], [0, 119], [0, 51], [29], [0, 11], [31], [158], [0, 15]], [[0, 58], [0, 209], [40], [44], [0, 173], [46], [158], [0, 110]], [[0, 120], [64], [0, 210], [67], [0, 191], [69], [158], [0, 17]], [[0, 65, 54, 25, 99], [0, 122], [0, 81], [76], [0, 32], [78], [158], [0, 112, 46, 149]], [[0, 66, 56, 26, 102], [0, 132], [0, 85], [108], [0, 31], [110], [158], [0, 116, 47, 150]], [[115], [115], [115], [115], [115], [115], [115], [115]], [[0, 68, 57, 27, 103], [0, 133], [0, 92], [126], [0, 33], [128], [158], [0, 117, 48, 151]], [[0, 83], [0, 220], [129], [133], [0, 181], [135], [158], [0, 139]], [[4], [5], [6], [7], [8], [9], [10], [11]], [[0, 86], [0, 221], [151], [166], [0, 182], [168], [158], [0, 148]], [[88], [141], [152], [0, 91, 71, 39, 106], [170], [171], [158], [173]], [[0, 134], [142], [0, 222], [169], [0, 193], [174], [158], [0, 67]]]

def hintP7 : List (List (List ℕ)) :=
  [[[0, 52], [0, 223], [150], [29], [0, 130], [31], [165], [0, 79]], [[42], [42], [40], [42], [42], [42], [42], [42]], [[0, 224], [64], [150], [67], [0, 191], [69], [165], [0, 235]], [[0, 78], [0, 225], [150], [76], [0, 23], [78], [165], [0, 140]], [[0, 87], [0, 226], [150], [108], [0, 108], [110], [165], [0, 141]], [[117], [117], [117], [117], [117], [117], [117], [117]], [[0, 88], [0, 227], [150], [126], [0, 183], [128], [165], [0, 142]], [[131], [131], [129], [131], [131], [131], [131], [131]], [[4], [5], [6], [7], [8], [9], [10], [11]], [[163], [163], [150], [163], [163], [163], [163], [163]], [[88], [141], [150], [0, 98], [170], [164], [165], [173]], [[0, 228], [142], [150], [169], [0, 93], [164], [165], [0, 236]]]

def hintTable : List (List (List (List ℕ))) := [hintP0, hintP1, hintP2, hintP3, hintP4, hintP5, hintP6, hintP7]

def hints (given : List ℕ) : List ℕ :=
  match given with
  | [p,q,r] =>
    let a := hintTable.getD (pOptions.idxOf p) []
    let b := a.getD (qOptions.idxOf q) []
    b.getD (rOptions.idxOf r) []
  | _ => []

def witnessRows (given : List ℕ) : List Rule :=
  ((hints given).drop 1).filterMap (fun i => allRows[i]?)

def witnessInvalid (given X : List ℕ) : Bool :=
  decide (13 ∈ X) || (match (hints given).head? with
    | some (i+1) => (collisions[i]?).any fun e => decide (e.1 ∈ X ∧ e.2.1 ∈ X)
    | _ => false)

def applies (given : List ℕ) (v : ℕ) : Bool :=
  (witnessRows given).any (fun w => decide (w.missing = v) && w.inputs.all (fun x => decide (x ∈ given)))

def screening (p q r : ℕ) : Bool :=
  let given := [p,q,r]
  let X := closeKnown given
  witnessInvalid given X || upOk X || applies given 0 ||
    (decide ((pOptions.idxOf p, qOptions.idxOf q, rOptions.idxOf r) ∈ allowed) &&
     decide (q ≠ 58321 ∧ r ≠ 15841393) &&
     wanted.all (fun v => decide (v ∈ X) || applies given v))

section GeneralImplication
variable (rows_checked : ∀ w ∈ allRows, DeadState (startRow w))
variable (all_screened : pOptions.all (fun p => qOptions.all (fun q => rOptions.all (screening p q))) = true)
def certifiedPrimes : List ℕ := [3, 7, 31, 43, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191]

theorem suppliedPrime (q : ℕ) (h : q ∈ certifiedPrimes) : q.Prime := by
  simp only [certifiedPrimes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem edgeFacts : edges.all (fun e => decide
    (e.2 ∈ certifiedPrimes ∧ e.2 ≠ 2 ∧ e.2 ≠ 11 ∧ e.2 ∣ e.1+1)) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem collisionFacts : collisions.all (fun e => decide
    (e.2.2 ∈ certifiedPrimes ∧ e.2.2 ≠ 2 ∧ e.2.2 ≠ 11 ∧ e.1 ≠ e.2.1 ∧
     e.2.2 ∣ e.1+1 ∧ e.2.2 ∣ e.2.1+1)) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16384 in
private theorem prime58321 : Nat.Prime 58321 := by norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private theorem prime15841393 : Nat.Prime 15841393 := by norm_num

theorem extend_sound {m K D : ℕ} {P : Finset ℕ} (C : Ctx 11 P m K D) {X : List ℕ}
    (hX : ∀ x ∈ X, x ∈ P) : ∀ x ∈ extendKnown X, x ∈ P := by
  intro x hx
  simp only [extendKnown,List.mem_dedup,List.mem_append] at hx
  rcases hx with h | h
  · exact hX x h
  · obtain ⟨e, hE, rfl⟩ := List.mem_map.mp h
    obtain ⟨he, hi⟩ := List.mem_filter.mp hE
    obtain ⟨hp,h2,h11,hd⟩ := of_decide_eq_true (List.all_eq_true.mp edgeFacts e he)
    exact C.s1 e.2 (suppliedPrime _ hp) h2 h11 e.1 (hX _ (of_decide_eq_true hi)) hd

theorem slow_sound {m K D : ℕ} {P : Finset ℕ} (C : Ctx 11 P m K D) {xs : List ℕ}
    (hb : ∀ x ∈ base, x ∈ P) (hx : ∀ x ∈ xs, x ∈ P) :
    ∀ x ∈ slowClose xs, x ∈ P := by
  apply extend_sound C
  apply extend_sound C
  apply extend_sound C
  intro v hv
  simp only [List.mem_dedup,List.mem_append] at hv
  exact hv.elim (hb v) (hx v)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem closureChecked : closureRows.all (fun row => row.2.all (fun x => decide (x ∈ slowClose [row.1]))) = true := by
  apply checkBothParts 16 <;> apply checkBothParts 8 <;> apply checkBothParts 4 <;> decide +kernel

theorem close_sound {m K D : ℕ} {P : Finset ℕ} (C : Ctx 11 P m K D) {xs : List ℕ}
    (hb : ∀ x ∈ base, x ∈ P) (hx : ∀ x ∈ xs, x ∈ P) :
    ∀ x ∈ closeKnown xs, x ∈ P := by
  intro x hm
  simp only [closeKnown,List.mem_dedup,List.mem_append,List.mem_flatMap] at hm
  rcases hm with h | ⟨v,hv,hh⟩
  · exact hb x h
  · unfold closureOne at hh
    cases e : closureRows.lookup v with
    | none => 
      have eq : x = v := by simpa [e] using hh
      exact eq.symm ▸ hx v hv
    | some L =>
      have mem : (v,L) ∈ closureRows := by
        obtain ⟨s,t,eq,_⟩ := List.lookup_eq_some_iff.mp e
        rw [eq]; simp
      have ex : x ∈ L := by simpa [e] using hh
      have yes := List.all_eq_true.mp (List.all_eq_true.mp closureChecked _ mem) x ex
      exact slow_sound C hb (xs := [v]) (by simpa using hx v hv) x (of_decide_eq_true yes)

theorem close_nodup (xs : List ℕ) : (closeKnown xs).Nodup := by
  exact List.nodup_dedup _

theorem tiny {m K D : ℕ} {P : Finset ℕ} (C : Ctx 11 P m K D)
    (p : ℕ) (hp : p ∈ P) (hlt : p < 3) : False := by
  obtain ⟨hpp, hp2⟩ := C.hP p hp
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

theorem invalid_sound {m K D : ℕ} {P : Finset ℕ} (C : Ctx 11 P m K D) {X : List ℕ}
    (hX : ∀ x ∈ X, x ∈ P) (h13 : 13 ∉ P) (hi : invalid X = true) : False := by
  simp only [invalid,squares,closedHits,List.any_nil,Bool.or_false,Bool.or_eq_true,
    decide_eq_true_eq,List.any_eq_true] at hi
  rcases hi with he | ⟨e, he, hxy⟩
  · exact h13 (hX 13 he)
  · obtain ⟨hp,h2,h11,hne,h1,h2'⟩ := of_decide_eq_true (List.all_eq_true.mp collisionFacts e he)
    exact hne (C.s3 e.2.2 (suppliedPrime _ hp) h2 h11 e.1 (hX _ hxy.1) e.2.1 (hX _ hxy.2) h1 h2')

set_option maxHeartbeats 1500000 in
include rows_checked in
theorem rule_contradiction {m K D : ℕ} {P : Finset ℕ} (C : Ctx 11 P m K D)
    (hb : ∀ x ∈ base, x ∈ P) (h11 : 11 ∉ P) (h13 : 13 ∉ P)
    {w : Rule} (hw : w ∈ allRows) (hIn : ∀ x ∈ w.inputs, x ∈ P)
    (absent : w.missing = 0 ∨ w.missing ∉ P) : False := by
  apply (rows_checked w hw) C
  dsimp only [startRow]
  refine ⟨close_sound (xs:=w.inputs) C hb hIn, close_nodup w.inputs, ?_, fun p hp hlt => (tiny C p hp hlt).elim⟩
  intro y hy
  change y ∈ excludedList w.missing at hy
  unfold excludedList at hy
  split at hy
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl <;> assumption
  · rename_i hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact h11
    · exact h13
    · exact absent.resolve_left hz

theorem checked_invalid {given X : List ℕ} (hv : witnessInvalid given X = true) : invalid X = true := by
  unfold witnessInvalid at hv
  rw [Bool.or_eq_true] at hv
  simp only [invalid,squares,closedHits,List.any_nil,Bool.or_false,Bool.or_eq_true]
  rcases hv with h | h
  · exact Or.inl h
  · right
    split at h <;> try contradiction
    rename_i i he
    cases hi : collisions[i]? with
    | none => simp [hi] at h
    | some e =>
      apply List.any_eq_true.mpr
      exact ⟨e,List.mem_of_getElem? hi,by simpa [hi] using h⟩

include rows_checked in
theorem applies_contradiction {m K D : ℕ} {P : Finset ℕ} (C : Ctx 11 P m K D)
    (hb : ∀ x ∈ base, x ∈ P) (h11 : 11 ∉ P) (h13 : 13 ∉ P) {given : List ℕ}
    (hgiven : ∀ x ∈ given, x ∈ P) {v : ℕ} (h : applies given v = true)
    (absent : v = 0 ∨ v ∉ P) : False := by
  obtain ⟨w, hwi, hcheck⟩ := List.any_eq_true.mp h
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hwi
  have hw : w ∈ allRows := List.mem_of_getElem? hi
  obtain ⟨hv,hs⟩ := Bool.and_eq_true_iff.mp hcheck
  have eq := of_decide_eq_true hv
  exact rule_contradiction rows_checked C hb h11 h13 hw (fun x hx => hgiven x
    (of_decide_eq_true (List.all_eq_true.mp hs x hx))) (by rwa [eq])

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
include rows_checked all_screened in
theorem classify {m K D : ℕ} {P : Finset ℕ} (C : Ctx 11 P m K D)
    (hb : ∀ x ∈ base, x ∈ P) (h11 : 11 ∉ P) (h13 : 13 ∉ P)
    {p q r : ℕ} (hp : p ∈ pOptions) (hq : q ∈ qOptions) (hr : r ∈ rOptions)
    (pP : p ∈ P) (qP : q ∈ P) (rP : r ∈ P) :
    ((pOptions.idxOf p,qOptions.idxOf q,rOptions.idxOf r) ∈ allowed) ∧
      (q ≠ 58321 ∧ r ≠ 15841393) ∧ ∀ v ∈ wanted, v ∈ P := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all_screened p hp) q hq) r hr
  let given := [p,q,r]
  have hG : ∀ t ∈ given, t ∈ P := by
    intro t ht
    simp only [given,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  have hX := close_sound C hb hG
  unfold screening at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ((hinvalid|hup)|hstop)|⟨⟨ht,hn⟩,hall⟩
  · exact (invalid_sound C hX h13 (checked_invalid hinvalid)).elim
  · exact (up_kill C (Y := []) (N := 3)
      ⟨hX,close_nodup _,by simp,fun x hx hlt => (tiny C x hx hlt).elim⟩ hup).elim
  · exact (applies_contradiction rows_checked C hb h11 h13 hG hstop (Or.inl rfl)).elim
  · refine ⟨ht,hn,?_⟩
    intro v hv
    have checked := List.all_eq_true.mp hall v hv
    simp only [Bool.or_eq_true,decide_eq_true_eq] at checked
    rcases checked with inside | rule
    · exact hX v inside
    · by_contra hn
      exact applies_contradiction rows_checked C hb h11 h13 hG rule (Or.inr hn)
private theorem ratio_le {x y : ℚ} (hy : 0 < y) (hyx : y ≤ x) : (1+x)/x ≤ (y+1)/y := by
  rw [div_le_div_iff₀ (hy.trans_le hyx) hy]
  nlinarith only [hyx]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem problem_context {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (hr : n.factorization 11 % 4 = 2)
    (ha : padicValNat 2 n % 4 = 2) (h7 : 7 ∣ n) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n) (h967 : 967 ∣ n) :
    ∃ (P : Finset ℕ) (m K K' : ℕ), Ctx 11 P m K K' ∧
      (∀ x ∈ base, x ∈ P) ∧ 11 ∉ P ∧ 13 ∉ P ∧
      (∀ x : ℕ, x.Prime → x ∣ n → x ≠ 2 → x ≠ 11 → x ∈ P) ∧
      (∀ x ∈ P, x ∣ n) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hz : Nat.Prime 11 := by norm_num
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have fromP : ∀ x ∈ P, x ∣ n := fun _ hx =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)
  have toP : ∀ x : ℕ, x.Prime → x ∣ n → x ≠ 2 → x ≠ 11 → x ∈ P := by
    intro x hp hd h2 h11
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
      Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using h11⟩
  have hzP : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self _)
  have hnz : ∀ {c : ℕ}, c ≠ 11 → c ∉ ({11} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1,S2,S3,S4,-,S6,S7,S8⟩ := facts hP (prime_dvd_prime_pow (e := n.factorization 11) hz) E
  have h5bin := five_dvd_two_pow_add_one ha
  have h5 := S2 5 (by norm_num) (by decide) (hnz (by decide)) h5bin
  have h3 := S1 3 (by norm_num) (by decide) (hnz (by decide)) 5 h5 (by decide)
  obtain ⟨h61k,h61,h31⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.z11_61_31 hP hr E
  have baseP : ∀ x ∈ base, x ∈ P := by
    intro x hx
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | assumption | (apply toP <;> first | assumption | norm_num)
  have hm : 26 ≤ padicValNat 2 n := by
    have hsub : base.toFinset ⊆ P := fun x hx => baseP x (List.mem_toFinset.mp hx)
    have H0 : 2^27 ∣ ∏ x ∈ base.toFinset, (x+1) := by decide +kernel
    have H1 : 2^27 ∣ ∏ x ∈ P, (x+1) := H0.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have H2 : 2^27 ∣ (2^(padicValNat 2 n)+1)*(1+11^n.factorization 11)*∏ x ∈ P, (x+1) :=
      H1.mul_left _
    rw [E] at H2
    have cp : Nat.Coprime 2 (∏ x ∈ P, x) := Nat.coprime_prod_right_iff.mpr fun x hx =>
      (Nat.coprime_primes Nat.prime_two (hP x hx).1).2 (hP x hx).2.symm
    have cz : Nat.Coprime 2 (11^n.factorization 11) :=
      (show Nat.Coprime 2 11 by decide).pow_right _
    have co : Nat.Coprime (2^27) ((11^n.factorization 11)*(∏ x ∈ P, x)) :=
      (cz.mul_right cp).pow_left _
    have hh : 2^27 ∣ 2^(padicValNat 2 n+1) := co.dvd_of_dvd_mul_right (by simpa only [Nat.mul_assoc] using H2)
    exact Nat.le_of_succ_le_succ ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hh)
  have hpow : (11 : ℚ)^6 ≤ (11 : ℚ)^n.factorization 11 := pow_le_pow_right₀ (by norm_num) he
  have hp6 : (0 : ℚ) < (11 : ℚ)^6 := by positivity
  have hpe : (0 : ℚ) < (11 : ℚ)^n.factorization 11 := by positivity
  refine ⟨P, padicValNat 2 n, 11^n.factorization 11, 1+11^n.factorization 11, ?_,
    baseP,hzP,fun h => h13 (fromP _ h),toP,fromP⟩
  exact {
    hz := hz
    hz5 := by decide
    hP := hP
    E := E
    hK0 := by positivity
    hKK := Nat.le_add_left _ _
    hKq := by
      push_cast
      exact ratio_le hp6 hpow
    s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hnz hcz) p hp hd
    s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hnz hcz) p hp p' hp' hd hd'
    s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hnz hcz) p hp
    hc5 := S4 5 (by norm_num) (by decide) (hnz (by decide)) h5bin
    hc61 := S8 61 (by norm_num) (by decide) (hnz (by decide)) h61k
    hm := hm }

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
include rows_checked all_screened in
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn hS he er ha _ _ h7 h13 _ h127 h223 h241 h967 p q r hpp hqq hrr hp hq hr
  obtain ⟨P,m,K,D,C,hb,h11,h13P,toP,fromP⟩ :=
    problem_context hn hS he er ha h7 h13 h127 h223 h241 h967
  change p ∈ pOptions at hp
  change q ∈ qOptions at hq
  change r ∈ rOptions at hr
  have big (L : List ℕ) (hL : L.all (fun x => decide (11 < x)) = true) (x : ℕ) (hx : x ∈ L) : 11 < x :=
    of_decide_eq_true (List.all_eq_true.mp hL x hx)
  have pb := big pOptions (by decide +kernel) p hp
  have qb := big qOptions (by decide +kernel) q hq
  have rb := big rOptions (by decide +kernel) r hr
  have pP := toP p hpp.1 hpp.2.1 (ne_of_gt (lt_trans (by decide : 2 < 11) pb)) (ne_of_gt pb)
  have qP := toP q hqq.1 hqq.2.1 (ne_of_gt (lt_trans (by decide : 2 < 11) qb)) (ne_of_gt qb)
  have rP := toP r hrr.1 hrr.2.1 (ne_of_gt (lt_trans (by decide : 2 < 11) rb)) (ne_of_gt rb)
  obtain ⟨hclass, ⟨nq,nr⟩, necessary⟩ := classify rows_checked all_screened C hb h11 h13P hp hq hr pP qP rP
  refine ⟨⟨fromP _ (necessary 1783 (by decide)),fromP _ (necessary 5503 (by decide)),
    fromP _ (necessary 5323 (by decide)),fromP _ (necessary 8191 (by decide)),?_,?_⟩,hclass⟩
  · intro d
    have q' := toP 58321 prime58321 d (by decide) (by decide)
    exact nq (C.s3 241 (by norm_num) (by decide) (by decide) q qP 58321 q' hqq.2.2.2 (by decide))
  · intro d
    have r' := toP 15841393 prime15841393 d (by decide) (by decide)
    exact nr (C.s3 967 (by norm_num) (by decide) (by decide) r rP 15841393 r' hrr.2.2.2 (by decide))

end GeneralImplication

structure WorkCell where
  rank : ℕ
  state : SData
  children : List ℕ
  code : ℕ

def group0 : List WorkCell :=
  [⟨0, ([1048573, 524287, 524221, 468421, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[16381, 11, 13],1048573), [], 29962311995461092895092237068159012374211648601656390273018083226485151560635695409932586780011709121172493779902871411045658701119106392599936078102935930662199783205179800546742673299430429725359311379338205530940⟩,
    ⟨1, ([524287, 468421, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[524221, 16381, 11, 13],524287), [], 4527776573332754638111709370084460439645479281100365005982636235349043094854336422478124003166880897715427886968708631628297364271802704763880187650532412555744603252879015250760823648417570877127062593686454595072369713937267867935864419⟩,
    ⟨2, ([524221, 468421, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[16381, 11, 13],524221), [0], 717454969948044198117490766010828117092123982461009621029477787418149247949916867112349298657347039932485307075519799698604911992176048683626834897453526728160234588746332732511582574050173967466956567455086828060775323543423951341959880070479299525230194845384496004⟩,
    ⟨3, ([1352293, 1048573, 524287, 524221, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 16381, 11, 13],1352293), [], 1442632846876602395213754227166507882471244805188123814709397840346241549765700835142881077739811930474337169191740776506147272796703174684715934107528411587130999168577716712966676⟩,
    ⟨4, ([524287, 524221, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[1048573, 468421, 16381, 11, 13],1048573), [], 27250564012739283072622675443873071223061177791225671548249045874485189828158887617633538250496971380429958638239957662879950112287970301136493273027189652087677814247200653117754923684448906744944987372⟩,
    ⟨5, ([524287, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[524221, 468421, 16381, 11, 13],524287), [], 2108410267779952377054142061663607945291568748683658095695647016736172340394838214138689063938283761451151054145395532195261212524119121360465524783100794338684494916085926874770974568828319053600442094211097321854917502692778979⟩,
    ⟨6, ([524221, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 16381, 11, 13],524221), [3, 4], 37981749851125556061302856467957757735993402005049984630966173683315465692797845276119289873590304718899844507246365845658858920973827433501238636324426722255613105492996174706255841715727244535156004536624116056644019193427530674955753949286068⟩,
    ⟨7, ([524287, 524221, 468421, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 16381, 11, 13],524287), [], 4117988804257724621594852005804987529377721585752046854379510691932449021673470654130254845919699526089450852822400185348938474487363201563284511678986255954549679378779016808797584709706936906458106311776525838932112773246051⟩]

def group1 : List WorkCell :=
  [⟨8, ([468421, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[524221, 466567, 16381, 11, 13],468421), [], 2059766305244961078855742499938398777214684811720631152456456859362184846118161329879084640726545216342066804558123390484366234557216507337111814181152412021240088764426149767727003260815480404846534017107260618949642473756⟩,
    ⟨9, ([524287, 524221, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 16381, 11, 13],524287), [], 117040281232269748171400783979457124478005744443657071035305551150794275438717829359507819560930683780505870647281359675243651159666176195831872862868116810169088754860818139811927372441653308543461896347173017187⟩,
    ⟨10, ([262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[524221, 468421, 466567, 16381, 11, 13],524221), [], 1434909939661555788681040031741199437072788785410788386415976130313715813828151746719384313570156543561023517170906519549862276650073006219789688886718546441782774464036584892048183224150479719472598809301548355134308563383727236446880392377405823774093574881637094940⟩,
    ⟨11, ([466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[16381, 11, 13],466567), [2, 1, 6, 5], 43174323248972577358047630738483306706615163140556780080154687382418608993882737793006208891242578345577123370816900155819660842841480880826400926011479701728297896890533988⟩,
    ⟨12, ([1048447, 524287, 468421, 466567, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 16381, 11, 13],1048447), [], 9723326477193847401986546695170340603554263938023229855675039250100238140964483044910695684585362418111415614816704147296565116510577676348039544596810296880623487502065832661807254218689923657439618459834437576459661780515787003821867243856268524⟩,
    ⟨13, ([1048573, 1048447, 524287, 466567, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 262111, 16381, 11, 13],1048573), [], 1586191589754267889891395857854871682112122340610937083010379344215853663252558614717779007434139623669455038456368820280031694077246203826279330866911788835594208061203879402223796690712070676⟩,
    ⟨14, ([1048447, 524287, 466567, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 262111, 16381, 11, 13],1048447), [13], 4887830371343224862310582183041567844854624614283824965687554095400701348867439310256607633939264363133751796917420369159940146775477239313268365473233932681244⟩,
    ⟨15, ([466567, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[524287, 468421, 262111, 16381, 11, 13],466567), [], 194439866096046241589384676469641596587566109003240326829601065602270018518223339578359461522860131754377866110933684456964442811997092999550835118178814875372664768788081072234997968565155⟩]

def group2 : List WorkCell :=
  [⟨16, ([468421, 466567, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 16381, 11, 13],468421), [12], 376293978457189613239432552056954987712077952816142279954104714355091532613680013216322316556498229074867646165404386152464334390557544016839938164365563187823782788670723802006488930976291275690058385227452467249273571128748325933816390632535995319667380782456663118244⟩,
    ⟨17, ([1048447, 524287, 468421, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 262111, 16381, 11, 13],1048447), [], 29962312994369415083198886700655280093684377633573741186171871461314939551680610135542710406410856877480045392453396352782538976737368336149660672373020183484680067676817133673621951965103546099061039738621408644332⟩,
    ⟨18, ([1048573, 1048447, 524287, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 262111, 16381, 11, 13],1048573), [], 271329081890575663776509955400302651780991699952512981398959509789589101249101155160065647684966193655466346678990699976416356116094634299033268⟩,
    ⟨19, ([524287, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 262111, 16381, 11, 13],524287), [18], 87579936079171371410071497567371365217062678884469186553473785148541426645668320745310248749728963310167704939228601165566309121168172828930169276734544263604469274478247177987017622659447072632229027293603228113918272397571738248596275790196631734603101839494908⟩,
    ⟨20, ([468421, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 262111, 16381, 11, 13],468421), [17], 198348280287070757773530781447233710318240586396802667292656269623723244134125625324401637332072821901028413150464740097325612990688041961319730673563880696952852366812919469876187939408180⟩,
    ⟨21, ([234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 262111, 16381, 11, 13],234211), [20, 19], 185432306381269685353645969838754269206586941723293824591062287019557525177992891795850005333842970441659697023719201890732122099723929233516907720432073957070418019661877582372274403⟩,
    ⟨22, ([262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[16381, 11, 13],262111), [11, 7, 8, 9, 10], 67206827516777185321983930815638682890190210507966213091064478836298341300192868456403104037194488532016041396298197498827315564650708853980175333821319370119941260414844956⟩,
    ⟨23, ([524221, 466567, 262111, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 16381, 11, 13],524221), [], 9272886422185469935502462112021440379972333153387988809350927871163774384002779717716136266443648636172099140324667928054479724119137377544297069618691042797063074628187015230959503080427095415741613639519585315071096043522192843391205168476⟩]

def group3 : List WorkCell :=
  [⟨24, ([262111, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 234211, 16381, 11, 13],262111), [], 114777036145563556564128036210267805222001606715822376005340952340932042178364175253451084347604623190078004041785942411697324784742775835172484379109427927673994139125037299864939677855398269678622749496988963⟩,
    ⟨25, ([524287, 466567, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 234211, 16381, 11, 13],524287), [], 90058391596482098182070676686298262611356405778710516449022262263039755296330924460758982492434644491668197385487314007094263348830461005319230929432091492349186820267844918174246148790661164420871151508483006852758167735464352033608418609940797053746877701336143084⟩,
    ⟨26, ([228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 262111, 234211, 16381, 11, 13],456445), [], 8270557075453599741149958132476751054177845753408912089703459822036390470956733220339629653497457603326703672819080333484033487639968010557903177656694435819113390937895052836596983426865114986928622855777850171356120664314076⟩,
    ⟨27, ([228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 16381, 11, 13],228223), [23, 24, 25, 26], 714905505766328466686198016547195330102530288322639386261604610917073818513171334893377414851122603571642086079910330292742597082630628858069545350559171326581269859573354515571353043366204851065376581357604356⟩,
    ⟨28, ([524221, 468421, 466567, 262111, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 16381, 11, 13],524221), [], 14630037875701630073795439191358537875668615280308502657308509329726566864626121491602602245674550803154783030639770029065989824267902743463532635677142280352867106380870919003543016213101824664543259090751115548⟩,
    ⟨29, ([524221, 466567, 262111, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 228223, 16381, 11, 13],524221), [], 1434909939661555788681040031741199437072788785410788386415976130313715813828151746719384313570156543561023517170906519549862276650073006219789688886718546441782774464036584892048183224150479719472598809301548355134308563383727236446880392377405823774093574881637094940⟩,
    ⟨30, ([468421, 466567, 262111, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 16381, 11, 13],468421), [28], 831932985401182027614315388861754904569356667950627408668022135491356076185463566249856730893580828117343749685213193127299724845761009591656561249098399852951886651815266357223312431961656033308⟩,
    ⟨31, ([524221, 468421, 262111, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 228223, 16381, 11, 13],524221), [], 812130245037103184366790996330899507763863176448003694465833279618721431109898009733167375014525464155172741614795370532735052567941830337412783386580537515112371870496234897766543337895709167900⟩]

def group4 : List WorkCell :=
  [⟨32, ([524221, 262111, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 228223, 16381, 11, 13],524221), [], 40209221122633058228756130172527079797137144826614469371712207553058177765478770802681175426571089497989014162715799574114951382289039461107168829920214339928247292⟩,
    ⟨33, ([262111, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 228223, 16381, 11, 13],262111), [32], 42162424247886081665276187951787755225362878773712093835912499747155531808614667573192216204092206741443328514683882254227159260635111841969910663002418671704601832718563⟩,
    ⟨34, ([466567, 262111, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 16381, 11, 13],466567), [30, 29], 5526313375868489901830135877095290100770799578843799063003037474044112530943211412198667402106417031564335214551710893082858929122821947948066083124781847863381668973810057244⟩,
    ⟨35, ([524287, 468421, 466567, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 228223, 16381, 11, 13],524287), [], 62835522525905143530818874582839723141451809656276790284983963849939819633121920379673889830333704363358486080672140097893448299888791568554090547227504644287342322578778851165989540402635853702972225910978060620637081500⟩,
    ⟨36, ([1048447, 524287, 466567, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 262111, 228223, 16381, 11, 13],1048447), [], 368967210912003597289340298442259838840698318655335576554863100540345323064023858675629326158804860249383865432691851161620207562702489369577014859794353651564746234205490899454049616769475088258105422934466376817658767494732393440857309642148413889187639110012257505020⟩,
    ⟨37, ([466567, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 262111, 228223, 16381, 11, 13],466567), [36], 4039047171486270591930766145020405947975264765666360677925377317780638151482797178450500161907974495387047624845491353646900939765064622490310651502389291887908880052688118327251103360730672257246036820046763059148208146996⟩,
    ⟨38, ([1048447, 524287, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 262111, 228223, 16381, 11, 13],1048447), [], 1670510756720293561886848139013793730467318720796496021101052827320690849568837300021463869116056574484531599383401660115630596700076123577619202001154950608732400455016983636477748352544043310582612⟩,
    ⟨39, ([468421, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 262111, 228223, 16381, 11, 13],468421), [], 610259398871601167798722640055255163240731595330102650567381491527177790351807161764866469920968552216865188650323963996143862503349727912637820976811008942419518608126230492886592117236810550017700061104374431982671532125460907092244130107298540⟩]

def group5 : List WorkCell :=
  [⟨40, ([234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 262111, 228223, 16381, 11, 13],234211), [39, 38], 437914371809684635487265918553631943679624798744501050565415920190298259910603210725124784070240925248833935712194423685964328640209452583832971930205208317494020872200006514902369857199209341740747325667⟩,
    ⟨41, ([466567, 262111, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 228223, 16381, 11, 13],466567), [], 44210506168151395969011525044259294728262524141897766026112519248820155589323934771980527659753488548386708737364109064441158495569627477876479651687691699798702944260473424548⟩,
    ⟨42, ([131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 262111, 234211, 228223, 16381, 11, 13],262141), [], 25485621645407698157932170869206712634952677221948037021764843639446299188435007075476786566453579201039340828849500760466491124466895910530571683790396305632065449240559344476250515801728641827⟩,
    ⟨43, ([131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 234211, 228223, 16381, 11, 13],131071), [42], 5201622158102170700194241483020562228212149699703436535940306169791712883013729344306033908720001586479452080514822746600944297369061043202451157648633876953116609558218494847496787699969328541114531⟩,
    ⟨44, ([234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 16381, 11, 13],234211), [34, 31, 33, 35, 37, 40], 364757993692906265439630017201181874822358150593236617847191254005355415792026027939284782362080182833306057154338680186093974622100010912945563248024112281781385372163011238891187663515694221153918956014404⟩,
    ⟨45, ([131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 16381, 11, 13],131071), [44, 41, 43], 3821548413725710814126961590384673055910493882228321048181396827663436847940395249106835508465411620861903759091826510731011298124504519430258817063232507248668⟩,
    ⟨46, ([524221, 466567, 262111, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 131071, 16381, 11, 13],524221), [], 2340484708700856323630789421296624920629962861224454816543301822330125928591355652011171349866497993115502501227128337885483890232916156078617135403289324⟩,
    ⟨47, ([468421, 466567, 262111, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[131071, 16381, 11, 13],468421), [], 1344060227475036679083311702395704254215851231540118177381281047259009584732348941131668574451254994496983004695851022802342125634971635833528839778088741937392639477892⟩]

def group6 : List WorkCell :=
  [⟨48, ([524221, 262111, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 131071, 16381, 11, 13],524221), [], 517519170639741627467631438988950964916017666288709773803684686085928614681259861967997093224531412899222502272693660630434788238017743276⟩,
    ⟨49, ([468421, 262111, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 131071, 16381, 11, 13],468421), [], 149791021356854804714955264284667836263937015895971034458706804961151727558982104697307115452359412440530358837686685386488174095165740342196133867795712132⟩,
    ⟨50, ([262111, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 131071, 16381, 11, 13],262111), [49, 48], 8890911651802934751453169316155854798647756838815265021636381105448540054355866127510835699964247948653288903364328842624743392490103578403858186268⟩,
    ⟨51, ([524287, 466567, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 262111, 131071, 16381, 11, 13],524287), [], 8843313914616235152764067169683080071578140944649471393931851334634171561634127369674149177837909382247701380797596134971143564949918190678526210555917803865255583328908940244812728933686206728828876823634701698567876698204768408768268⟩,
    ⟨52, ([468421, 466567, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 131071, 16381, 11, 13],468421), [], 3672865156658033809988753995979471802159220030063529844756446883574159332644596718404463710382338349858734570938114819986368025990216783752863339909875166983270076868239230797005416081299975951780650958310805316⟩,
    ⟨53, ([524287, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 262111, 131071, 16381, 11, 13],524287), [], 914377227611371308894685789262192673770245975410760915352378542246241468554465866545462851938321642430677428225427467626661851975474129171471128632952449039363831794856647652372384378358402567417732136474840204⟩,
    ⟨54, ([468421, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 262111, 131071, 16381, 11, 13],468421), [], 3185702705675962269686556437696636596076261325735249009500875825065326883565698586068800939026470593148517166987468088994839310662384581970179558201941196353577316212131543481435301292115430756⟩,
    ⟨55, ([234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 131071, 16381, 11, 13],234211), [52, 51, 54, 53], 7703871100399533447133135440458747167231600280200044019777960697262395894995962567462942282140660956782502067904609096485662498141662502033999592461070492485031554482966557321722768121797508764259491663459883577445132⟩]

def group7 : List WorkCell :=
  [⟨56, ([466567, 262111, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 131071, 16381, 11, 13],466567), [], 136234140297214985107489396145563511039596974929710117484052539076539440028666017221719007877721314120801586815274003068767445631625888768132932⟩,
    ⟨57, ([466567, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 234211, 131071, 16381, 11, 13],466567), [], 312821133336512075334907981287131436097257501697611974956147024212238365568405707356200223311141995361737607093452896138603951393230477634350065478810250786311524⟩,
    ⟨58, ([262111, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 131071, 16381, 11, 13],262111), [56], 17781823312505995341726797613556696169003437665090437121891217738325561644822893516754400412556600140614042294189925470281768924765022145145800654876⟩,
    ⟨59, ([228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 131071, 16381, 11, 13],228223), [58, 57], 640657681073176730285891545676028205743660708450089699593875897690017402347066616317367408299505609472352619384932707728182467985623369863720758531662036083602259996⟩,
    ⟨60, ([466567, 262111, 234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 228223, 131071, 16381, 11, 13],466567), [], 22518440454040285831217137366041629024040272420505756388234757665258414775982509556641025033721901733251590646117111158835804383127018967863553683375285683260514375411908119668012686983028026980460967641414742273175584927999164895307702153798103290627120466996301340⟩,
    ⟨61, ([262111, 234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 228223, 131071, 16381, 11, 13],262111), [], 684218250617729250029977194361621096845716189804651553012641700674189519847577287767157238357437607075587785797956026019804401922660765719952829317819893896251970219906837722960289658286935266150030747684043108777776446232290932561023144888040288046077078695203⟩,
    ⟨62, ([466567, 262111, 234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 131071, 16381, 11, 13],466567), [60], 27805424278818178675479150772914530941565272821959814232696930613481067469841183986186191821364712238296515418128012321038195645993288194806219083508⟩,
    ⟨63, ([466567, 234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 262111, 228223, 131071, 16381, 11, 13],466567), [], 311146436896583168167685378727049571612330510259421811539743841271180857957476593342465237201706511615327487735328010729022153724410269688197177330621647666057821844148832775757682408229474157497854369477134546209615240402828303276889293350739580388⟩]

def group8 : List WorkCell :=
  [⟨64, ([234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 262111, 228223, 131071, 16381, 11, 13],468421), [], 2058994402126461090362286302851994424049542957906538658402011129595698579258053778284992834164512593719534553380259123725198035591827558504434126526697210987678057586022400408031613458929014620775664651198194906588243688625020⟩,
    ⟨65, ([466567, 234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 228223, 131071, 16381, 11, 13],466567), [63], 650202769762771337524280185377570278526518712462929566992538271223964110376716168038254238590000198309931510064352843325118037171132630400306394706079234619139576194777311855937098462496166067639316⟩,
    ⟨66, ([234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 228223, 131071, 16381, 11, 13],234211), [65, 64], 67206826516988032420215702362102235523547776655630591633454254035861442048924146648397606593107768057362804705302746053364995875897881951411858448563267724446216817754931228⟩,
    ⟨67, ([262111, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 228223, 131071, 16381, 11, 13],262111), [], 1274455805529890940274744197218744941807400276892413371416808927079650792566912762752255889887991924602756369384350121722493426183130464843374768677311911481133894139875008169066575069050001213058439226974787814991725948572167304900341176307997715795284⟩,
    ⟨68, ([117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 228223, 131071, 16381, 11, 13],117127), [67], 7315017577008337533905138876477092042404019240652482450995122059092914286993655185265485680666586138024220377054480555592697104621278571570425060773274194716177619368747924194287396695888086831939715042451390691⟩,
    ⟨69, ([117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 131071, 16381, 11, 13],117127), [62, 61, 66, 68], 65762675035335809880888256677816615070036724937398049704985317833492300994742166516365535770063173717899508475450208476521337923518991072495868875673137753792516236⟩,
    ⟨70, ([117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[131071, 16381, 11, 13],117127), [47, 46, 50, 55, 59, 69], 263225730499927239789206862201099171557754927768499235779971862101214759899079567564396125682243792263973777479177091543635515730020819591332889134709428756087640220⟩,
    ⟨71, ([524221, 466567, 262111, 234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 117127, 16381, 11, 13],524221), [], 36417174144012278454808158618650361129862413821057640368616612421156329033776255080256992080640976736878954565022280961946552749534601938784231561415380⟩]

def group9 : List WorkCell :=
  [⟨72, ([468421, 466567, 262111, 234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[117127, 16381, 11, 13],468421), [], 353684049345211167752092200354074357826100159184415092288137808655548332530756766539610871235969906167356881291798736137099009643246775118590408870936515073085722288887135406484⟩,
    ⟨73, ([524221, 262111, 234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 117127, 16381, 11, 13],524221), [], 517519170639741627467631438988950964916017666288709773803684686085928614681259861967997093224531412899222502272693660630434788238017743276⟩,
    ⟨74, ([468421, 262111, 234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 117127, 16381, 11, 13],468421), [], 18723877669606850589369408035583479532992126986996379307338350620143965944872763087163389431564141156831545877647951948748579982679051639938879667530172524⟩,
    ⟨75, ([466567, 262111, 234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[117127, 16381, 11, 13],466567), [72, 71], 68128695654165798822813609396683650753983840457179572410612681374810056678298787099517526298999437290748391681332476448970816206172035711795228⟩,
    ⟨76, ([524287, 466567, 234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 262111, 117127, 16381, 11, 13],524287), [], 958794015819821281595554046161392945091309443912314037576535682314394894130967600478775255434077554533390014978905832294094578097034760470104510177426747203899969288123604168734025321921540812018899269506090319809836⟩,
    ⟨77, ([468421, 466567, 234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 117127, 16381, 11, 13],468421), [], 3185702705675962269686556437696636596076261325735249009500875825065326883565698586068800939026470593148517166987468088994839310662384581970179558201941196353577316212131543481435301292115430756⟩,
    ⟨78, ([234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 262111, 117127, 16381, 11, 13],468421), [], 105877646006185739290729521573089536542891563183665489112486519285967556957213568197900645768708679361112911348955876047843467788121363751806493627270900601300908824347389431052762262732741439110204339307576382589449351868683998232423152544391086747574681695112230349817876658460624623076⟩,
    ⟨79, ([234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 262111, 117127, 16381, 11, 13],234211), [78], 5201622158102170700194241483020562228212149699703436535940306169791712883013729344306033908720001586479452080514822746600944297369061043202451157648633876953116609558218494847496787699969328541114531⟩]

def group10 : List WorkCell :=
  [⟨80, ([466567, 262111, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 117127, 16381, 11, 13],466567), [], 136234140297214985107489396145563511039596974929710117484052539076539440028666017221719007877721314120801586815274003068767445631625888768132932⟩,
    ⟨81, ([466567, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 234211, 117127, 16381, 11, 13],466567), [], 312821133336512075334907981287131436097257501697611974956147024212238365568405707356200223311141995361737607093452896138603951393230477634350065478810250786311524⟩,
    ⟨82, ([262111, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 117127, 16381, 11, 13],262111), [80], 2119758452270123385084484242917545248340212551684884109180774208753581470877196624424438090877804803176404925576301659015828779470468006969372⟩,
    ⟨83, ([234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[117127, 16381, 11, 13],234211), [75, 74, 73, 77, 76, 79], 140237377242563415950847773984904751563897514981112140976674754963017321446169297925266115438743202191081375745903710722227472404695980606937577798024920334213721383899802832734246674565376739879954692806835966937726263880799546455520377442303739635793301049176428468⟩,
    ⟨84, ([466567, 262111, 234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 228223, 117127, 16381, 11, 13],466567), [], 351850632094379466112767771344400453500629256570402443566168088519662730874726711822516016151904714582056103845579861856809443486359671372868026302738838800945537115811064369812698234109812921569057845929611612951008161562627895487649579763143134808265683775589868⟩,
    ⟨85, ([262111, 234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 466567, 228223, 117127, 16381, 11, 13],262111), [], 4747717848152222083659820520358007712033916621956715796503995204633264893978443855310124599114517097571599715262767723140020142594047376316635455386629944637827247954276957090919162060104163511491514532245132264466602427234249553188663812713763⟩,
    ⟨86, ([466567, 262111, 234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 117127, 16381, 11, 13],466567), [84], 27805424278818178675479150772914530941565272821959814232696930613481067469841183986186191821364712238296515418128012321038195645993288194806219083508⟩,
    ⟨87, ([466567, 234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 262111, 228223, 117127, 16381, 11, 13],466567), [], 311146436896583168167685378727049571612330510259421811539743841271180857957476593342465237201706511615327487735328010729022153724410269688197177330621647666057821844148832775757682408229474157497854369477134546209615240402828303276889293350739580388⟩]

def group11 : List WorkCell :=
  [⟨88, ([468421, 234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 262111, 228223, 117127, 16381, 11, 13],468421), [], 312821133336512075334907981287131436097257501697611974956147024212238365568405707356200223311141995361737607093452896138603951393230477634350065478810250786311524⟩,
    ⟨89, ([466567, 234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 228223, 117127, 16381, 11, 13],466567), [87], 9685524443477150994043409961820007625016497051683053057374106867423343490297730816739117862697648813920351955657518832844536120687005362725304320693166244362009244354377988933987298532987716⟩,
    ⟨90, ([262111, 234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 117127, 16381, 11, 13],262111), [86, 85], 3644512571073256315352403250107453399572843439319916771108052089370190475407023667437396534409915562498000868884874830943118379711632270269640747713593372⟩,
    ⟨91, ([262111, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 228223, 117127, 16381, 11, 13],262111), [], 18990871392635866109650495606940097843798332008803706044316625315175659471636187599078905000990735553435037656239380437688272670901329036586091974697503130532391831129412508013984310203688866987482414062556194625841422910669491482993961480293716⟩,
    ⟨92, ([131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 228223, 117127, 16381, 11, 13],131071), [91], 387253819002941625240052787413953250451513230687659241659155103645363743630882537618322577061698918114873474676161119722034636264222242948343555531082136142756586997197269185397543399751708⟩,
    ⟨93, ([131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 117127, 16381, 11, 13],131071), [90, 89, 88, 92], 147789374442705504086125661434499304640137527804661154157850393724245810222401695821591934641611878239705264772983346816568876006336946926105387294216546240860481860558818345856524554948⟩,
    ⟨94, ([466567, 262111, 234211, 228223, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[468421, 131071, 117127, 16381, 11, 13],466567), [], 198273948719283486238182527018835279662301617427483182913321891672385421937699091384642500088537391153381641134571265007444989469296219750546592737061986423418063510263294306159430552262478652⟩,
    ⟨95, ([262111, 234211, 228223, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[466567, 131071, 117127, 16381, 11, 13],262111), [], 385180632315164289193191601974595645742491944615649563248003846511094700485503621880034690272788792940551037967097996819444994069248054710778472884996490067648324691313909254943451483771120105769824810923485059600883020535857154579508531825005345653879490719053567938782891140⟩]

def group12 : List WorkCell :=
  [⟨96, ([466567, 234211, 228223, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 131071, 117127, 16381, 11, 13],466567), [], 4861663076509112002620084042610149556442656418499670138197280238851652205159231837805283473857780699750292176258213041674854811387515210654934597007198106850424259572912834354916207653323804195933383710224284533839261188759261872632122953562000436⟩,
    ⟨97, ([234211, 228223, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 131071, 117127, 16381, 11, 13],234211), [96], 1963610078931748747415378300752849164200059872660275181750803944793441228589299304772617109583387379468877723941187999420531684760141010578760599736459650749552156450054669171565817436651102629489441275831934363212611612⟩,
    ⟨98, ([228223, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[234211, 131071, 117127, 16381, 11, 13],228223), [], 85901033226166861843613266079322215972368130751830162547670875740765860357233258610095363271675490231458742690881071433792008007904928965575263308281600810244273212671844458820834995551193208425677582093082975664145837742275614130835674336422979616516325315164⟩,
    ⟨99, ([466567, 262111, 234211, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 131071, 117127, 16381, 11, 13],466567), [], 539753028551668481601680442104369526769749969361089178148809716883270189930326650046548029341468528154879516893873605582264440809747409697763775511252135802953252539453685149410472739252345256622738600027138323037194807481964497636⟩,
    ⟨100, ([234211, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[262111, 228223, 131071, 117127, 16381, 11, 13],234211), [], 312506138384076118540590927584424993155582817969225880179404614830731080864036843572798152718397259264635890315132927084085806377798507359562754386888508625292741383772528567523918104620346773349075430541673340848703317383334145172350334062642139436⟩,
    ⟨101, ([234211, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[228223, 131071, 117127, 16381, 11, 13],234211), [99, 100], 698159472954129912484710336987587098817259050729693446761922087147104410682491240133161362546290464204616147240959444286214185261867128162160875487344982167262057971921675183200698208374572236523168218944772⟩,
    ⟨102, ([228223, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[131071, 117127, 16381, 11, 13],228223), [94, 95, 97, 98], 980591623568699129016699740778128228895388168209877570337179134869410905248572748853582090956230762710824209647074048941930409131090173027923571243542712252⟩,
    ⟨103, ([8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[117127, 16381, 11, 13],65521), [83, 82, 81, 93, 102, 101], 5764720756235150232411942993104777535520156144206501390250740949645142067518934959986666931819697175876960534755264994666977734178213294978583067720438878929044192661857489863894545022664331526454292674938150352407758783120716753259435284175748801643712559611927623779⟩]

def group13 : List WorkCell :=
  [⟨104, ([8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[11, 13],8191), [22, 16, 14, 15, 21, 27, 45, 70, 103], 77697784598618012437041767949417188516876121583519962316850597061960529867920727446330350177834125953346574980194052215350606099626620510162618145657782963210556629510932031652209098979⟩,
    ⟨105, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[30271, 5503, 11, 13],16381), [], 436009038966997486061549615017131599597582315296055215936163132974196378785010103776456033398118083360332017082403142898433599434555775512540617815259009570312207845045215888505200066837675606993805697307⟩,
    ⟨106, ([8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[16381, 5503, 11, 13],16381), [], 311146436896583168167685222630949391321036574392199561295183928200708584921684675384094922503647661027072733574611169808519050908140515849406306643229868525876382926923495135336636271324635110727964704380227529075138188673934029744890936913612557068⟩,
    ⟨107, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[5503, 11, 13],5323), [105, 106], 223236620392043363335605545331202999496277355904990507478013221457394041825256710753138128498942705885456787017008470114806635662000447969985856298882651236272517184563590871707582575696833128075720281084332⟩,
    ⟨108, ([1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[5323, 11, 13],3565), [], 6655603074163709623706025885629735953452918537591648687554492255054037033284168824816050705082882509941809847633649015858998813786419085974085546978525475648330999761230309768339236970412381637860⟩,
    ⟨109, ([5323, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[1783, 11, 13],5323), [], 4359492582581970895688763162778121679584183778652403346014556575278321427313734355463491340747264755154242678488364070918341119450139891307710124⟩,
    ⟨110, ([43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[1783, 11, 13],1345), [109], 58835128088369529202078005722452531612576501899079110746411822329898805877717709028114554764554204642934537162302075016839395⟩,
    ⟨111, ([3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 680767],[11, 13],3), [104, 107, 108, 110], 82265600803591887189670939420719224940629423459021657741725947133797538033115907214349139032448367174248655784308396244294486598893498191587401193912388169410266843⟩]

def group14 : List WorkCell :=
  [⟨112, ([524221, 468421, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[16381, 11, 13],524221), [], 468161212098971994819281389678818274755068132908233006231561874101249017954320394924601265287292836418093266461122784521212388635475124297961454123205324057200521943876505239214404155590901860070358079529602830844⟩,
    ⟨113, ([524221, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[468421, 16381, 11, 13],524221), [], 738628155010795249755389644984291662293570120309824758058480190295055962035321708441051263003683650680695240309005417591225067858278718809970881500662447230638056781183087043826732452⟩,
    ⟨114, ([262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[468421, 466567, 16381, 11, 13],262111), [], 5605116951802952299535312716577612337182251686844603204331670328575504155175915383728082403339089500114507434745701448476737438678245656190292469285739457984632037076741460966562371334593972704007454834964822290095138928531265915988738488582292822018487572493792547⟩,
    ⟨115, ([466567, 262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[16381, 11, 13],466567), [112, 113], 2951033431822853500418701287107076776709198211147606516421934549012320175594033395878213388686391241515931142259527456641867597870205848113668175079137146310401909529149829894993839541027995162176138030695358876298404326004466625438032432909563756202268131061692834975004⟩,
    ⟨116, ([524287, 466567, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[468421, 262111, 16381, 11, 13],524287), [], 62835522525905143530818874582839723141451809656276790284983963849939819633121920379673889830333704363358486080672140097893448299888791568554090547227504644287342322578778851165989540402635853702972225910978060620637081500⟩,
    ⟨117, ([468421, 466567, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[262111, 16381, 11, 13],468421), [], 2490104668782861183116291678449913230651151265680437774519826053469887575187696561308185236941991708295260756014353220537580062259242758628124407658305398998959204406597261398057208231970181254411030104686302708624016384019428491572832102206084108⟩,
    ⟨118, ([524287, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[468421, 466567, 262111, 16381, 11, 13],524287), [], 62835522525905143530818874582839723141451809656276790284983963849939819633121920379673889830333704363358486080672140097893448299888791568554090547227504644287342322578778851165989540402635853702972225910978060620637081500⟩,
    ⟨119, ([234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[466567, 262111, 16381, 11, 13],234211), [118], 4883227356411936531550020411299143605368579219732623437976354758461084423791434596151500086486728313035968048827744768789855469132119097347189858534518007814481503510243993285776489937588529762744977938371644348747079436858079438515239315795646499⟩]

def group15 : List WorkCell :=
  [⟨120, ([262111, 234211, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[16381, 11, 13],262111), [115, 114], 453856353200590015927008410163027011356367558189001834637246038279488064371190048765176911063432780027365641073906069794584131429936220379312844793179201264765799185334340261109127910949628450132406455986073922709024199670482901056958791708⟩,
    ⟨121, ([466567, 262111, 228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[234211, 16381, 11, 13],466567), [], 2818698600720136111455719839686156593934198732612468528915285309830785608421070778390977335630617891023094541539998745090285488537624162501738772837682062457012592990204660428⟩,
    ⟨122, ([228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[262111, 234211, 16381, 11, 13],228223), [], 246481808289129582150959613272768159186849144760508292795867948398832700454087878603384288528449343350370827078295661541308476264395061951877882104619891314388467548321983549382311672414170904890316365441085299265922787⟩,
    ⟨123, ([466567, 262111, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[468421, 228223, 16381, 11, 13],466567), [], 407769954063055567642540433896002565764072884527710872337057466751979434916840994683494938261007186999765151868977246605942124295319735140204362413276763741474190649543889607380287658606129515060⟩,
    ⟨124, ([262111, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[468421, 466567, 228223, 16381, 11, 13],262111), [], 352205296800789802979227309271972209235909232486588390073348913565050876300317516398361092567699037839177829635988190220583038914739789265206845063628548414211921835784490470563⟩,
    ⟨125, ([466567, 262111, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[228223, 16381, 11, 13],466567), [123], 621082237074266176249017302538543641391087417847749972119881984218374677551249024178960827457441708832496281056424322574580409216328628159208602172083517394024418933600861929149886143175136116⟩,
    ⟨126, ([466567, 234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[468421, 262111, 228223, 16381, 11, 13],466567), [], 459186500334711876340695348296575037486118446336065743269073212472710062975357840302100585597050478539412390144398234890592581506838733786233384557728187000665908941397525886031830271713783560828916699463094564⟩,
    ⟨127, ([234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[466567, 262111, 228223, 16381, 11, 13],234211), [], 188898369740285974046034728444686365388754401702225751595688128995118695782908963688780437009439743306529641447302284133913170938946625056225269670481226609624726069198077734099132070065523629602880824784535491999883826887131871195427495510539198165823985708314475910157603⟩]

def group16 : List WorkCell :=
  [⟨128, ([234211, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[262111, 228223, 16381, 11, 13],234211), [126, 127], 31191171513302215277560761634930587788549044193839356946706210086727312848194151906960059124281663615730136131747888400010643683101928447139741495876734357476⟩,
    ⟨129, ([131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[262111, 234211, 228223, 16381, 11, 13],131071), [], 94544403862991365097895344175916583627209342471440881706598111171798429696076727354880600580973389250997696565860204699105024918822150956928929017619812256795014698370472814609431022371⟩,
    ⟨130, ([131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[234211, 228223, 16381, 11, 13],131071), [129], 16413425482030689898330116736463359468553663789925646471662543611431539854215987073710939101800116812340800670498226681190258781035467144929639300678437297431883566092572⟩,
    ⟨131, ([228223, 131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[16381, 11, 13],228223), [120, 117, 116, 119, 121, 122], 996432846837691048098504218274122161442626323490969948076076446228766510542706477343576686716392550424552812446202915097900699364539474163735352893035066183053125189684126859776663575729791927126123274250183757555898624436687221121117138108954691701796⟩,
    ⟨132, ([466567, 262111, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[131071, 16381, 11, 13],466567), [], 17763917320742251313100975207892334413013038545781670173146144696853142047414515212942430519613074090469153855599384404418078749601662472748857582614263706169060741316647920196746382566109097976859312440514590380064411594447333109074260⟩,
    ⟨133, ([466567, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[262111, 131071, 16381, 11, 13],466567), [], 2328352171063990284068661041247297525341411737164671572340621923445634935624826919021936900992172539638788607425355897791625443247478482911075937458702208453684223674182413179485083440298600462903953867943263679243099819980168229382922504548⟩,
    ⟨134, ([262111, 234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[131071, 16381, 11, 13],262111), [132], 514748617693329879699709467138762876980321123618129437770993832171759072934203381729540757141197577001200835049855777375436007071948115856587773887285678428825182924623311554486178539564744087492008248706178183066776901287964⟩,
    ⟨135, ([262111, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[234211, 131071, 16381, 11, 13],262111), [], 555682063212616900985614004958986701478312149714249461240520308422702670420550415750197427143290439303286608035574506920502349205380547619755984756⟩]

def group17 : List WorkCell :=
  [⟨136, ([234211, 228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[131071, 16381, 11, 13],234211), [134, 133], 303853952412311763702196464221351397139387423465858872682141474209312741696456583975966955200068591743897002025194229373514372085758057773914352282476536892352082795275996413424806483380829705817936749101458569210337125121605873730915848307638300⟩,
    ⟨137, ([466567, 262111, 234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[228223, 131071, 16381, 11, 13],466567), [], 109478592952437048815378277423833101409437913097629647560784788934869915278292173671616914849142063258570949374664176780751219091601392823692694959244431079072041716432256420282008031737366937963828676468⟩,
    ⟨138, ([466567, 234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[262111, 228223, 131071, 16381, 11, 13],466567), [], 2010736787864588534954887360046342200165912269021362390549390961873896482656128111141285869460106802201271085837968357075570268383018292564202900026589752943059978119391968860239161281441213154742962976232619559676902705484⟩,
    ⟨139, ([262111, 234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[228223, 131071, 16381, 11, 13],262111), [137], 14287143705111071059801963097747925137209905732916907156699137535988344566359817157223975845227673592667273761029018825180819514830133597080178808887740261401811161544140075623814234513252450249201516469059612⟩,
    ⟨140, ([262111, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[234211, 228223, 131071, 16381, 11, 13],262111), [], 264969855870176120565672873042612527214871725865120829055391162678049263262044644820002908093685190298304515496726701096842732007171544516396⟩,
    ⟨141, ([234211, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[228223, 131071, 16381, 11, 13],234211), [139, 138], 1744036154959449406091638035172410338825916894825662114750842657922063104385267949775849878850580782690159117739288050391542373262280122674867200070381039469413406183888235436316578661495296131937557053468⟩,
    ⟨142, ([228223, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[131071, 16381, 11, 13],228223), [136, 135], 343950484984867821564528347843284112409097431278991335115009357820024573274891009217802473212918982641434017513131973627794268486273750645724506899737589756153018104413716508⟩,
    ⟨143, ([131071, 117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[16381, 11, 13],131071), [131, 125, 124, 128, 130], 14602597716113989992144930478728754009505825718335265110733657120549469542374649046832433270701062771959105145494780015027583832312443809891520905244⟩]

def group18 : List WorkCell :=
  [⟨144, ([466567, 262111, 234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[117127, 16381, 11, 13],466567), [], 4336893877134338441852513831460484608915341728317378077014048364061075109991101963186664369981442119030402877818851810216436332471609410247657306449995261942186023129470028692515276499345263561951733201700047630078061694626955594180⟩,
    ⟨145, ([466567, 234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[262111, 117127, 16381, 11, 13],466567), [], 2328352171063990284068661041247297525341411737164671572340621923445634935624826919021936900992172539638788607425355897791625443247478482911075937458702208453684223674182413179485083440298600462903953867943263679243099819980168229382922504548⟩,
    ⟨146, ([262111, 234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[117127, 16381, 11, 13],262111), [144], 7670352126558570261295280860942048981492536121515944460877300921993574937390939994693475290911625021102880058370645268947295273251598970889118952184374194634554008212975155946924503158355320384221580761279737899810844⟩,
    ⟨147, ([262111, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[234211, 117127, 16381, 11, 13],262111), [], 69460257901577112623201750619873337235472252851519467288860146872952928425397762944586003081183234001852863731584361342916407915248054737777526644⟩,
    ⟨148, ([234211, 228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[117127, 16381, 11, 13],234211), [146, 145], 2210828478654079343136715275971281099299143416179687780550147495415390276888960371542547467447829476383129631565947609272940672833284978070356491571754583541529046279343394797747094903477923438243820617423062330164826617280279577395228⟩,
    ⟨149, ([466567, 262111, 234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[228223, 117127, 16381, 11, 13],466567), [], 103952671381740075463730817606942687732957194761250955068294514290312308653309457343910010121193596375733271525929734469769907364484243450016035745392561541523382398308004063111996237182459566950260⟩,
    ⟨150, ([466567, 234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[262111, 228223, 117127, 16381, 11, 13],466567), [], 1828754455222759620441945444368945343444724679779047403458907329703241272787853064802507954190801409738158708288872122356389467022910729674309177774241772195346050774131568319933648425786679267700154711854352556⟩,
    ⟨151, ([262111, 234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[228223, 117127, 16381, 11, 13],262111), [149], 1703160250796207315898175608843317644263494698156941790187256042476817865737621633815523725580047676382492254397108329468921268709070616742077063341763624864093499123598388167737747884830017576481882140⟩]

def group19 : List WorkCell :=
  [⟨152, ([262111, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[234211, 228223, 117127, 16381, 11, 13],262111), [], 33121231983772015070709109130326565901858965733115744779102670062556545012378280257517318262203678934036799064452682999665701202196023674668⟩,
    ⟨153, ([234211, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[228223, 117127, 16381, 11, 13],234211), [151, 150], 1586191642636048896830869157540664981594015348333106989913033119521117536701481952618961906777954002997031842746254870408193183009536769702823295614683566181943134248427015239019038163615645724⟩,
    ⟨154, ([228223, 131071, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[117127, 16381, 11, 13],228223), [148, 147], 41002092955692746825758021812830461550843409452318110352218411028718037627755590468644144119497400567055190964954145879367138891479466854163667338911968988588234276892⟩,
    ⟨155, ([466567, 262111, 234211, 228223, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[131071, 117127, 16381, 11, 13],466567), [], 1408821401846928223090860140388480861841231002891401546980962625356732859890704341414628120604685717553706955624552828606582906178961540522794352491326680935722450690197243496260⟩,
    ⟨156, ([466567, 234211, 228223, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[262111, 131071, 117127, 16381, 11, 13],466567), [], 9546543375759182451047915550638313171402969163238480863199922622862728243018762058677048194323913671834864180762595866893484578194363736425218836135176111932⟩,
    ⟨157, ([262111, 234211, 228223, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[131071, 117127, 16381, 11, 13],262111), [155], 2751603788143701188026215186839401941151287620500533437717085244337752312520243862435346130007150717346223748365623784361226863580745097067501429825914948806244763215044575260⟩,
    ⟨158, ([228223, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[234211, 131071, 117127, 16381, 11, 13],228223), [], 9818379787562853554182441484155887349067495341142247158080061776377598608090490222936169421788361968128796384514878883196651565875175812990127507391737243438348⟩,
    ⟨159, ([466567, 262111, 234211, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[228223, 131071, 117127, 16381, 11, 13],466567), [], 312821191583029950120855597981091214397071587714238904305510978677800367720527951917590553424042184389104144911373255441983951166848663849928108251778122563651300⟩]

def group20 : List WorkCell :=
  [⟨160, ([234211, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[228223, 131071, 117127, 16381, 11, 13],234211), [159], 2951537027191969804426509282095432817624890490543239551080600568681892703616433039395962985403587456230854224908104756060489260583255501012079201063988700088411571720897299779408559803615823684413286129050985271085659660052487825751736040732432950444055697855842926137268⟩,
    ⟨161, ([8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[131071, 117127, 16381, 11, 13],131041), [157, 156, 158, 160], 335550911039763027360426669073336381437266021047631592387958717718505617992478022835450454599157067365539249549501381380405613722381951847450288910271822919277416429066750984717079866599563396348173216761703384117892667842639537238468465607390524669767127412⟩,
    ⟨162, ([117127, 8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[16381, 11, 13],117127), [143, 142, 141, 140], 610978776048587676869382399303999245314290913009435288246486694905707848497656425285730137743471704314332658354747758602459178941341146131860850400027001520156⟩,
    ⟨163, ([8191, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[11, 13],8191), [162, 154, 153, 152, 161], 64093424507298244998396037564960724957373262936375408619065124853767050390116260386483232055388202984223952433724309347320094184136618227363365494859956050459727233251⟩,
    ⟨164, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[30271, 5503, 11, 13],16381), [], 436009038966997486061549615017131599597582315296055215936163132974196378785010103776456033398118083360332017082403142898433599434555775512540617815259009570312207845045215888505200066837675606993805697307⟩,
    ⟨165, ([8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[16381, 5503, 11, 13],16381), [], 311146436896583168167685222630949391321036574392199561295183928200708584921684675384094922503647661027072733574611169808519050908140515849406306643229868525876382926923495135336636271324635110727964704380227529075138188673934029744890936913612557068⟩,
    ⟨166, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[5503, 11, 13],5323), [164, 165], 223236620392043363335605545331202999496277355904990507478013221457394041825256710753138128498942705885456787017008470114806635662000447969985856298882651236272517184563590871707582575696833128075720281084332⟩,
    ⟨167, ([1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[5323, 11, 13],3565), [], 48425885864444059725108861207479901738791657681516143839358790537910229274216240009120007286976646446785674491191461861567707946212919352482632207451580808200957657865228372890728336316⟩]

def group21 : List WorkCell :=
  [⟨168, ([5323, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[1783, 11, 13],5323), [], 4359492582581970895688763162778121679584183778652403346014556575278321427313734355463491340747264755154242678488364070918341119450139891307710124⟩,
    ⟨169, ([43, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[1783, 11, 13],1345), [168], 58835128088369529202078005722452531612576501899079110746411822329898805877717709028114554764554204642934537162302075016839395⟩,
    ⟨170, ([3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 127, 2704591],[11, 13],3), [163, 166, 167, 169], 82265600803591887189670939420719224940629423459021657741725947133797538033115907214349139032448367174248655784308396244294486598893498191587401193912388169410266843⟩,
    ⟨171, ([524221, 468421, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[16381, 11, 13],524221), [], 1227297473445534219626755730686116719108392292885918508921120623281593476124762937249970449396540935611714384732394588822877417260274675863177138806604238998588⟩,
    ⟨172, ([524221, 466567, 262111, 234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[468421, 16381, 11, 13],524221), [], 527102665123886195928689143038124807484588801635415027609592411637812553976455697572890773422874552186488291701722170073008723476000757838337182526408300625901344180822974526935259687714720375307726259877557148183678988579295340⟩,
    ⟨173, ([466567, 262111, 234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[468421, 16381, 11, 13],466567), [172], 436009038739858298259771060848365306774059909867895278389627184414054219627529185688398963585722591333108741311498433088011859279569291148739824681366413043204885647336353987739800289050844082445223493660⟩,
    ⟨174, ([524221, 262111, 234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[468421, 466567, 16381, 11, 13],524221), [], 3326485484215676896232403972574927232734967482423696979661286142575618492874532375588603332889271981278187590680338885382225320295017551549754457504916854685203202886811209632226768033401006014910572⟩,
    ⟨175, ([468421, 262111, 234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[466567, 16381, 11, 13],468421), [], 2263888707824125776646992528323292575688268386718333890778073619319483687881750697950807758774713507484098896572867730129833655874484858130949949236238739563968981966981208397153285723437452968609540889162048076898274758089843314110172428⟩]

def group22 : List WorkCell :=
  [⟨176, ([262111, 234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[466567, 16381, 11, 13],262111), [175, 174], 17365064474307833428919298728749712025130835720160909607827482365934954092293835862665058443646835071766754857172942583483187052112313144735858716⟩,
    ⟨177, ([524287, 466567, 234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[468421, 262111, 16381, 11, 13],524287), [], 5739638690884582154046727632230610111505393129324101356477309809066242807858962700496304850261655333513266010608486510124092134389205609880687339590341989066018657832404379390949297777675054532633490392001538891187526784879541037299217844485855445274579005066740699740⟩,
    ⟨178, ([468421, 466567, 234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[262111, 16381, 11, 13],468421), [], 91834236138339564996312897722955603786862070655919046116473123439865894862374674178469397882704226750106587048726657081518292538958018673782088465564066491644760420679002817586414885241344568296659201799237971608017863178087045932689883926974832936908310382151622923740⟩,
    ⟨179, ([524287, 234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[468421, 466567, 262111, 16381, 11, 13],524287), [], 40000785713161762959456421312373866307736180149578315482799556212298349983647156056613559747394617166035405147942541851408987330974129506752057837079654278674716376294207062916378723307591946461164729125742393660954238546515050828549613645686088864188⟩,
    ⟨180, ([234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[466567, 262111, 16381, 11, 13],234211), [179], 10000876291167790448851420838230925412666733582579172809971599826150067532069790724414509467639517860593686587673750585968386825112090279764660390545229406924336546191193583520379443736505110282124909470770402233832655335947776830334300318492543979043⟩,
    ⟨181, ([262111, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[234211, 16381, 11, 13],262111), [], 21986912428012889446642403690918665827899165714233781790690151630153795534076192704784455840045756556676029617863972099029229588886192583358166891951698229938746908992634632807082094037278660690232049090783118888491952673168305096151322855049909309534872086450172⟩,
    ⟨182, ([234211, 228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[16381, 11, 13],234211), [171, 173, 176, 178, 177, 180], 4380887162731662392213598684408832975557535473940212160553123211581699961999718653718611867249426228697957570526727034418888098152326471184068663831692739280202989891943858763109681280045290845959905710257061031313585013859191769898375881226140480154033467444104868⟩,
    ⟨183, ([466567, 262111, 234211, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[468421, 228223, 16381, 11, 13],466567), [], 1434909720559350209996281932697435915549178287057979539867492356261388971322804242467944475060677718390114103073925857838867759921088020733322266662099731309230638069298515565081208169421064860511572057170999189157687872781211142855446391631716080076035596590345293316⟩]

def group23 : List WorkCell :=
  [⟨184, ([262111, 234211, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[468421, 466567, 228223, 16381, 11, 13],262111), [], 479397007909910641331182187210489693967422761498213143602658233172018948486125224007386751321020170891524970046683088862071368720370721698628862803562652093611240482529601760955012736616382596163760801840934403204643⟩,
    ⟨185, ([466567, 262111, 234211, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[228223, 16381, 11, 13],466567), [183], 134413655033554565861338546066090478753085041651598255438272387498441440602524613482984664629746618902478829908479110879514298688029502746163230170183037509439899183822213508⟩,
    ⟨186, ([466567, 234211, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[468421, 262111, 228223, 16381, 11, 13],466567), [], 34695151017069671810696438569535278161487159063083266987183298216680202231976615826308824568031876508590784846037454393250220834141347819752549560417776048194039083390421745392789510289354423866121615712279882457084473874218814215044⟩,
    ⟨187, ([234211, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[466567, 262111, 228223, 16381, 11, 13],234211), [], 368942128398996043058661578993528057399910940824659671085328376943590287376141388560677861645287402999160056433646969242554139647534483348855168554465947682383081318688369282275729898353974007708032531799429269295651007956668230653186060750139077002210701464161007194147⟩,
    ⟨188, ([234211, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[262111, 228223, 16381, 11, 13],234211), [186, 187], 31191171513302215277560761634930587788549044193839356946706210086727312848194151906960059124281663615730136131747888400010643683101928447139741495876734357476⟩,
    ⟨189, ([131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[262111, 234211, 228223, 16381, 11, 13],131071), [], 90164569718203301489836594167830104036828238001030865157577939267177516712036976295248041833592596405391238432519735572300675840504770084069833337988998908217122005167077941857059⟩,
    ⟨190, ([131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[234211, 228223, 16381, 11, 13],131071), [189], 911128144155986524528884992005970359571701766006371152143569403593722491841776893390422115237565581910050875352648318616380839727809331121297619140022124⟩,
    ⟨191, ([228223, 131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[16381, 11, 13],228223), [182, 181], 224173898722373980627671347313269651919517077440567202571281039489652085152636462774702784853115502619740097614608804671032409045797123282570921181949767916526016814547984377122146882843814378115370745102364⟩]

def group24 : List WorkCell :=
  [⟨192, ([466567, 262111, 234211, 228223, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[131071, 16381, 11, 13],466567), [], 167775455519881503306594623065019446183523444680231631284670842321145073188834318492717829696945394922555294719941392458576433162091807898888249374086240820395372678171405142901560787463023162075394763485486285554038321114041142491824194327928017434272925876⟩,
    ⟨193, ([466567, 234211, 228223, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[262111, 131071, 16381, 11, 13],466567), [], 2328352171063990284068661041247297525341411737164671572340621923445634935624826919021936900992172539638788607425355897791625443247478482911075937458702208453684223674182413179485083440298600462903953867943263679243099819980168229382922504548⟩,
    ⟨194, ([262111, 234211, 228223, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[131071, 16381, 11, 13],262111), [192], 17272097489484834301952081734863853519760550479795146405718449942017108333412658626642255501880085683851426689270892577322401893549244359815993811130918398993208482577266719383636239403476977600805249721868483366222172266469519818780⟩,
    ⟨195, ([262111, 228223, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[234211, 131071, 16381, 11, 13],262111), [], 8682532237697139077900218827484167154434031606439933411107518359119116052514508718071479340773973457665034328200883069313622417928497424819619676⟩,
    ⟨196, ([234211, 228223, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[131071, 16381, 11, 13],234211), [194, 193], 2210828478654079343136715275971281099299143416179687780550147495415390276888960371542547467447829476383129631565947609272940672833284978070356491571754583541529046279343394797747094903477923438243820617423062330164826617280279577395228⟩,
    ⟨197, ([466567, 262111, 234211, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[228223, 131071, 16381, 11, 13],466567), [], 103952671381740075463730817606942687732957194761250955068294514290312308653309457343910010121193596375733271525929734469769907364484243450016035745392561541523382398308004063111996237182459566950260⟩,
    ⟨198, ([466567, 234211, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[262111, 228223, 131071, 16381, 11, 13],466567), [], 1828754455222759620441945444368945343444724679779047403458907329703241272787853064802507954190801409738158708288872122356389467022910729674309177774241772195346050774131568319933648425786679267700154711854352556⟩,
    ⟨199, ([262111, 234211, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[228223, 131071, 16381, 11, 13],262111), [197], 1703160250796207315898175608843317644263494698156941790187256042476817865737621633815523725580047676382492254397108329468921268709070616742077063341763624864093499123598388167737747884830017576481882140⟩]

def group25 : List WorkCell :=
  [⟨200, ([262111, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[234211, 228223, 131071, 16381, 11, 13],262111), [], 4140153997971501883838638641290820737732370716639468097387833757819568126547285032187374087264750937744113902413700667957712483745003144980⟩,
    ⟨201, ([234211, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[228223, 131071, 16381, 11, 13],234211), [199, 198], 1586191642636048896830869157540664981594015348333106989913033119521117536701481952618961906777954002997031842746254870408193183009536769702823295614683566181943134248427015239019038163615645724⟩,
    ⟨202, ([228223, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[131071, 16381, 11, 13],228223), [196, 195], 41002092955692746825758021812830461550843409452318110352218411028718037627755590468644144119497400567055190964954145879367138891479466854163667338911968988588234276892⟩,
    ⟨203, ([131071, 117127, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[16381, 11, 13],131071), [191, 185, 184, 188, 190], 1913936188741751353591917425760190933252987236050069172716828461976160816679080954000349409040157447478351254680304735681485628858687489752691416441061404⟩,
    ⟨204, ([466567, 262111, 234211, 228223, 131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[117127, 16381, 11, 13],466567), [], 19073860985358976825704460952880444195775015860863485580066150729961403286616573540026673715376284529057768499318589253366438178878695874032960432410263663940194619880075847713900454890412019482783465272938442107439960255566178954989850327713948⟩,
    ⟨205, ([466567, 234211, 228223, 131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[262111, 117127, 16381, 11, 13],466567), [], 2210828478654088130149440725081886900729932119908763508153362448569625424690141400613115949091069282031799972357069996167515434250221426001476009568989225171041346004320049639680702845950361412672913495781966552097125714656473964939620⟩,
    ⟨206, ([262111, 234211, 228223, 131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[117127, 16381, 11, 13],262111), [204], 15708881155191951895132735203209316314096713976864654255876712288242841471776645109132237395754629574045587798009809251718631420845881303864164388891139873151424736574388591588305063659817039123791983692249638128123936796⟩,
    ⟨207, ([262111, 228223, 131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[234211, 117127, 16381, 11, 13],262111), [], 8682532237697139077900218827484167154434031606439933411107518359119116052514508718071479340773973457665034328200883069313622417928497424819619676⟩]

def group26 : List WorkCell :=
  [⟨208, ([234211, 228223, 131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[117127, 16381, 11, 13],234211), [206, 205], 276353559831759917892089409496410137412392927022460972568768436926923784611120046442818433430978684547891203945743451159117584104160203786656365949521936617573195398056450869112882958152302791877952424609853641511110958292142233518108⟩,
    ⟨209, ([466567, 262111, 234211, 131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[228223, 117127, 16381, 11, 13],466567), [], 103952671381740075463730817606942687732957194761250955068294514290312308653309457343910010121193596375733271525929734469769907364484243450016035745392561541523382398308004063111996237182459566950260⟩,
    ⟨210, ([466567, 234211, 131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[262111, 228223, 117127, 16381, 11, 13],466567), [], 12689533141088391174646953260325319852752122786664855919304264956168940293611870946012276391051860865919727932045411219526012233562360944596491754567112653380997698578636012362524187930796296364⟩,
    ⟨211, ([262111, 234211, 131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[228223, 117127, 16381, 11, 13],262111), [209], 1703160250796207315898175608843317644263494698156941790187256042476817865737621633815523725580047676382492254397108329468921268709070616742077063341763624864093499123598388167737747884830017576481882140⟩,
    ⟨212, ([131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[234211, 228223, 117127, 16381, 11, 13],131071), [], 91834222115799632154748526029937000117928722334339415243165642099389090068354486296424626568842576821813379519691300138863317851010136010354985808229281984857967064328281873961171336297007203758035025059264983243351276422883499724362818053643406502516663489477061054052⟩,
    ⟨213, ([131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[228223, 117127, 16381, 11, 13],131071), [211, 210, 212], 38742097877196933147256944492855137267904158940092474047323834357652769932687874020786353812592655472874220861407485350880756556878072449552003302878425590463346406153225376551466215651349332⟩,
    ⟨214, ([466567, 262111, 234211, 228223, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[131071, 117127, 16381, 11, 13],466567), [], 167944598418108013044698255108413799028543353425431435940380405748763237575378298854158050202365532134570201105078743987767461666717627921743467319748537951131853083313964⟩,
    ⟨215, ([234211, 228223, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[262111, 131071, 117127, 16381, 11, 13],234211), [], 193445081078300005047489704457001775860507819704377336043364464754564549083758433834006053671292042540748208842466687605772565391778748299662542066295806925346338028352292466640033257994325859839149107396408243768674360623431529835011563117673338697184535027321659740748976228⟩]

def group27 : List WorkCell :=
  [⟨216, ([234211, 228223, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[131071, 117127, 16381, 11, 13],234211), [214, 215], 512926572769153497005262538769666623718761008978702826328119056311002148316584620049446500064612646257649967186071734357809562775171752338441868582664482730898394386676⟩,
    ⟨217, ([262111, 234211, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[228223, 131071, 117127, 16381, 11, 13],262111), [], 1440934265547378439121882482754113277228271879052516944719207042783478808040947878877789153634940287155679059275649239306463661167625598859813590576328977822272340638867667532427527394914988209189589891297430326303096802117427386827683083379554535782389458200704913332⟩,
    ⟨218, ([8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[228223, 131071, 117127, 16381, 11, 13],131041), [217], 74908293056978411591248978746998624229346715848542952916028917608385555378031507537061689041459680421746229885007752733177647819551857329544233208504584020⟩,
    ⟨219, ([131071, 8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[117127, 16381, 11, 13],131071), [208, 207, 213], 1001459757926534015343656922727273579913005003914791335740711325311369253763230853475410126497470206767510297688035973128942662987504586289528183472843859690479095980⟩,
    ⟨220, ([8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[117127, 16381, 11, 13],65521), [219, 216, 218], 1822281251119714425868479969744465256565807437994498848207328766266687403783784368429052537412091761478204363598868696671931052882033296570606424602968291⟩,
    ⟨221, ([8191, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[11, 13],8191), [203, 202, 201, 200, 220], 8400853314624287487251212727458519308280046201891079405940900849531939407914277861359486002818830425052976095217790348473607556036472439315453626906195470693173396501430499⟩,
    ⟨222, ([1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[11, 13],1783), [221], 8663228258681031401254172783430160321076258613239953245996305843616092705236271512487613538669775601299929279515248245183891668656614259648082265466025501203915174357826988580002801898537483209360644534188432297359952210906602915⟩,
    ⟨223, ([3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5503, 1397761],[11, 13],3), [222], 428269626338648491058290546646896571617837317006680453076612125315416290708722869927579926155589415064220579547⟩]

def group28 : List WorkCell :=
  [⟨224, ([466567, 262111, 234211, 131071, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[468421, 16381, 11, 13],466567), [], 388879732192092483179607805152895513309548267867766258561189142944316325108376497920508325825699636075312788566692057374248195325100420528884202598825667509044613624591694690604784516270484⟩,
    ⟨225, ([262111, 234211, 131071, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[468421, 466567, 16381, 11, 13],262111), [], 320328851216349584576380361688969803141389359027417490739228139120266736063905771664296984463087128219149029309638286086287119800715625294596458173529895368123763875⟩,
    ⟨226, ([466567, 262111, 234211, 131071, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[16381, 11, 13],466567), [224], 15310859242346771079113377490552146661072517209062154723994906895443764577375016821061005055845294612100658202839905347157785059319002456415758397986117430612012⟩,
    ⟨227, ([466567, 234211, 131071, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[468421, 262111, 16381, 11, 13],466567), [], 379830170622948017327609736815239313263991413775118504102250052060613999660946216414376026093697767713550034352207049234305189237253391508231116650532013599589414455588640196942572490404⟩,
    ⟨228, ([234211, 131071, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[466567, 262111, 16381, 11, 13],234211), [], 20480402285138812504753457132884889435592897834174079323717364395007217013685651338976582238898116627943138758552138428775935932928257047806961253157503874523207053743717371453616214116170961948566539894001593493982424748336372957804238903322131323965475⟩,
    ⟨229, ([234211, 131071, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[262111, 16381, 11, 13],234211), [227, 228], 31191171513302215277560761634930587788549044193839356946706210086727312848194151906960059124281663615730136131747888400010643683101928447139741495876734357476⟩,
    ⟨230, ([131071, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[262111, 234211, 16381, 11, 13],131071), [], 90164569718203301489836594167830104036828238001030865157577939267177516712036976295248041833592596405391238432519735572300675840504770084069833337988998908217122005167077941857059⟩,
    ⟨231, ([131071, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[234211, 16381, 11, 13],131071), [230], 911128144155986524528884992005970359571701766006371152143569403593722491841776893390422115237565581910050875352648318616380839727809331121297619140022124⟩]

def group29 : List WorkCell :=
  [⟨232, ([466567, 262111, 234211, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[131071, 16381, 11, 13],466567), [], 103952671381740075463730817606942687732957194761250955068294514290312308653309457343910010121193596375733271525929734469769907364484243450016035745392561541523382398308004063111996237182459566950260⟩,
    ⟨233, ([466567, 234211, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[262111, 131071, 16381, 11, 13],466567), [], 1828754455222759620441945444368945343444724679779047403458907329703241272787853064802507954190801409738158708288872122356389467022910729674309177774241772195346050774131568319933648425786679267700154711854352556⟩,
    ⟨234, ([262111, 234211, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[131071, 16381, 11, 13],262111), [232], 1703160250796207315898175608843317644263494698156941790187256042476817865737621633815523725580047676382492254397108329468921268709070616742077063341763624864093499123598388167737747884830017576481882140⟩,
    ⟨235, ([262111, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[234211, 131071, 16381, 11, 13],262111), [], 4140153997971501883838638641290820737732370716639468097387833757819568126547285032187374087264750937744113902413700667957712483745003144980⟩,
    ⟨236, ([234211, 117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[131071, 16381, 11, 13],234211), [234, 233], 1586191642636048896830869157540664981594015348333106989913033119521117536701481952618961906777954002997031842746254870408193183009536769702823295614683566181943134248427015239019038163615645724⟩,
    ⟨237, ([117127, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[131071, 16381, 11, 13],117127), [236, 235], 35563645421561533402964845259208188235893083795057335417163947999111135053544795681124677517420595064429371754798791289938333149844614447319231135772⟩,
    ⟨238, ([466567, 262111, 234211, 131071, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[117127, 16381, 11, 13],466567), [], 103952671381740075463730817606942687732957194761250955068294514290312308653309457343910010121193596375733271525929734469769907364484243450016035745392561541523382398308004063111996237182459566950260⟩,
    ⟨239, ([466567, 234211, 131071, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[262111, 117127, 16381, 11, 13],466567), [], 12689533141088391174646953260325319852752122786664855919304264956168940293611870946012276391051860865919727932045411219526012233562360944596491754567112653380997698578636012362524187930796296364⟩]

def group30 : List WorkCell :=
  [⟨240, ([262111, 234211, 131071, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[117127, 16381, 11, 13],262111), [238], 1624260187908370319263191308308403877709448827823941040922795806125884751047248663012647002500436854152492168802165058967581038741091005732570345142157122344544533824931533411266365717744230891548⟩,
    ⟨241, ([131071, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[234211, 117127, 16381, 11, 13],131071), [], 607707905141201410639969221067946977545170402787657750455864922354596821527642204130117967215523465538990282675158403988006327573122498040214343337453916770148761776942784145305298235992426272653936833153580750648832151205290309419863355248545220⟩,
    ⟨242, ([262111, 234211, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[131071, 117127, 16381, 11, 13],262111), [], 1440934265547378439121882482754113277228271879052516944719207042783478808040947878877789153634940287155679059275649239306463661167625598859813590576328977822272340638867667532427527394914988209189589891297430326303096802117427386827683083379554535782389458200704913332⟩,
    ⟨243, ([131071, 8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[117127, 16381, 11, 13],131071), [240, 239, 241], 38742097877196933147256944492855137267904158940092474047323834357652769932687874020786353812592655472874220861407485350880756556878072449552003302878425590463346406153225376551466215651349332⟩,
    ⟨244, ([8191, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[117127, 16381, 11, 13],65521), [243, 242], 78547038300514194912705489138612829399911461917601775396877938310130492116074766047181997648337625857912974747901889329944485240034408351184173880840902693617891⟩,
    ⟨245, ([16381, 8191, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[5503, 11, 13],16381), [], 82004185954105626789371515681552790801062182993388730905583128422376828141488918289017375749895328667579696953821142468424003413108837821023329719018368938455220144484⟩,
    ⟨246, ([5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[11, 13],5503), [226, 225, 229, 231, 237, 244], 914377367380803614708108260839492189171084310136765691321540605412818826777973763168121280755523469065522154162111962935519052264660462613030973286381527160224491661755376617816188587523383095460908823016427564⟩,
    ⟨247, ([43, 3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[5323, 11, 13],2689), [], 1035426338369645139773634374499255870280287881022400400644269767241795961163495957125647597808526369436596154977281181372161866107206051⟩]

def group31 : List WorkCell :=
  [⟨248, ([3, 5, 31, 61, 241, 58321, 967, 680767, 7, 127, 223, 1783, 1811527],[11, 13],3), [246, 245, 247], 90451958048312604210855595591038036599250231920565967557358040066961367274413223324015771518613409146553292424130690821832059557739948750329201608151054399887081903916760155867⟩,
    ⟨249, ([57968863, 46137211, 10307263, 7496191, 3874111, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[131071, 117127, 11, 13],57968863), [], 277950953361851943586087650136223573034309621152408411568216720316726228702692166596493313341493980532949994416271773294078527203098973198289132⟩,
    ⟨250, ([10307263, 7496191, 3874111, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[131071, 117127, 11, 13],10307263), [249], 11479277381770837714604287921824989485904372013577022169962743635116462913017301437495334701021645608970371625600734976752870044847118652408886413776753358330255784457406116821113478704369311197931098966119534457618500640357976194402087505218999131971864708789739691291⟩,
    ⟨251, ([10307263, 3874111, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[7496191, 131071, 117127, 11, 13],10307263), [], 8894244498167700459295398676521296891917597371188305002751468060118457376986321374490429055208040574681947616482181961060661647632068091268198683⟩,
    ⟨252, ([7496191, 3874111, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[131071, 117127, 11, 13],7496191), [250], 9326291318910694676825579565921529225277864313823851092461300993175466970876615258649478120809678680140717535471305965880294365630722595583071708676124⟩,
    ⟨253, ([10307263, 7496191, 5326903, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[3874111, 131071, 117127, 11, 13],10307263), [], 436172481050014922892946858628555878435458313021064294652386109673861343884263898170981717964446642177047557181495195689179806454382486080417668357677602191607302803859241371967015357990442601199933723⟩,
    ⟨254, ([10307263, 5326903, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[7496191, 3874111, 131071, 117127, 11, 13],10307263), [], 138972570283870319676485965239800371491431506754973528182703583943364120006131150569852700503220503909484558596324214668208292342345063242820379⟩,
    ⟨255, ([7496191, 5326903, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[3874111, 131071, 117127, 11, 13],7496191), [253], 17856481237036562528008850131591300518981721017134696620845076519613466227265149608805692111462649029967531738788239251821212618701769068285531684892⟩]

def group32 : List WorkCell :=
  [⟨256, ([46137211, 29297971, 10307263, 7496191, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[5326903, 3874111, 131071, 117127, 11, 13],46137211), [], 5628649581571299553703954029578039039114791309013368328305912489239504375393662823458226552332008792349251141786812341283266213198572444741850588012031579122473495757586071982013937113862910006059411194261853710261666617894837105198130511614538941665670527437180332⟩,
    ⟨257, ([10307263, 7496191, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[29297971, 5326903, 3874111, 131071, 117127, 11, 13],20614525), [], 17371571285483789959560745654975046436428938344371691022837947992920515000766393821231587562902562988685569824540526833526036542793132905352547⟩,
    ⟨258, ([46137211, 29297971, 7496191, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[10307263, 5326903, 3874111, 131071, 117127, 11, 13],46137211), [], 6652969951474976874620505119453001985250924184085217552602062012160746706068423784005019343478425842729910961023901524213652583075939070738031063460123858617419669600545390921508257861258541329484556⟩,
    ⟨259, ([7496191, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[10307263, 5326903, 3874111, 131071, 117127, 11, 13],7496191), [258], 263551283472494375783069479257098003093690498714863785914614645247956453174088738055958413479471874134989512446333410973035494260541920896677157817177573356380571597919237399975660284688878887755607592648523142316605165872374947⟩,
    ⟨260, ([29297971, 10307263, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[7496191, 5326903, 3874111, 131071, 117127, 11, 13],29297971), [], 5345455082951009765859196876154467984776142315390974522918028469112388848838481405626421720248044504911044806925826974839240940739103539920211756658862659240005184025410338961794167192195311677253673631076401973550801762446512233477340632384706304447846355084⟩,
    ⟨261, ([1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[7496191, 5326903, 3874111, 131071, 117127, 11, 13],4194289), [260], 101414040160828825421112451933598960854966881536861691418137346646201495606298225986213951824809404477096588553025018666730439172202957833719262217735337924505726161286658994060558005504676210102831277448335238924354811787119455265759208906403828041224717960340376170405863782497443⟩,
    ⟨262, ([1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[5326903, 3874111, 131071, 117127, 11, 13],4194289), [256, 257, 259, 261], 3565001757088466607204169930942767757036187534813729713925700604202662509431319435831585060284674334579021694658656235352777540339412290521599628⟩,
    ⟨263, ([3874111, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[131071, 117127, 11, 13],3874111), [252, 251], 2232060154629570316001106266448912564872715127142575172166413408579690647676911215576388529134562696116856267634296269743767549696641144001407647772⟩]

def group33 : List WorkCell :=
  [⟨264, ([720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[3874111, 1048573, 131071, 117127, 11, 13],2883049), [], 24784248204646087413231180222949963090192781976665172259127054590648516710332094302148925960654810241487271773688959904386452461329847618430419709389069828852667030649436242127469510868403948⟩,
    ⟨265, ([1048573, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[3874111, 720763, 131071, 117127, 11, 13],2097145), [], 92328502200210227741944862897995750288730345768703408004317077883065657351599348645897992388739547517833379892855761246807908014985816460010238071549611314861237636415141134224000932⟩,
    ⟨266, ([524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[3874111, 1048573, 720763, 131071, 117127, 11, 13],2097145), [], 94957542655750792532227553676068169166567985985850626633558593595897868431271684244435483176111623767199416536599909470982485722745636943798753531231639216045738593444840562246279694876⟩,
    ⟨267, ([720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[131071, 117127, 11, 13],720763), [263, 255, 254, 262, 264], 1648459865235276739342949505090906599302030951346922274796836235818298456628991559494180812728588004614423483300996196981353837848053364006367397022218995330225619925770417928136548026236538497096655794031986371395249408361156372⟩,
    ⟨268, ([16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[524287, 131071, 117127, 11, 13],524161), [], 56053039591639633342370037574864889221689763916520924051095894465973133369271627521203271082123298059534233692440683529589634560514984704447357533031775271186875769702110362346193096379270548010060952815500⟩,
    ⟨269, ([16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],16381), [267, 265, 266, 268], 93360175027871367360868044650509414479224639474125350855569791409473427151745744567880535077308040296861929678559543045657774922393193164487897896884697532188379912378597875301093161283561012423271215729215259⟩,
    ⟨270, ([5503, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],5503), [269], 30810226036062835683349522611752995282470906925135391072521613980407520727398908161102049730462118885680747303835024165815518844149695942749155957384884262528334602796890246857018969926809745997280340072874203743310796⟩,
    ⟨271, ([3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],3), [270], 9806801321703950937491503639768086840461236367789251882034144987450960863473932125859562526435594512215432295356384930511599020493740681552426948379905378011⟩]

def group34 : List WorkCell :=
  [⟨272, ([1866301, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[5326903, 3874111, 131071, 117127, 11, 13],3732601), [], 198273948719283486238182514586536899816417966225563137086520347907882974203667923651520998218045506016443050637149887829553508376220593780133451745295568089057604316502273930292929310762753379⟩,
    ⟨273, ([3874111, 1866301, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[131071, 117127, 11, 13],3874111), [], 514748617693334664982294742567885116012527332495168611819184782716660042315569151449801729040671772209283374516596084144846110398758833094518166686755449457264183504025086454849274647636366358248510243399132441472856737647988⟩,
    ⟨274, ([1866301, 1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[131071, 117127, 11, 13],1866301), [273, 272], 2364629991083239967629011856219382112493936172009619649131724770833799402535002089562751866424333158915505435620791210136779068094303377951565667483806672022065038959987982691332648075491⟩,
    ⟨275, ([1866301, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[1048573, 131071, 117127, 11, 13],1866301), [], 812130121029649485386096856461686815961498347858519887750662623752133357943584739730644216396592401678185853865467812837801165209347154354394568095622270131785400035055385692841842121159528163427⟩,
    ⟨276, ([720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[1048573, 131071, 117127, 11, 13],720763), [275], 11006417202645838854123761893118842350181958788690880100656013554509042996189897089362967139532652200714102426758776439459238394252848515903499882414942281035753262621949952227⟩,
    ⟨277, ([1866301, 1048573, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[720763, 131071, 117127, 11, 13],1866301), [], 114297170903918977853854103823745815790983119058457961963316931312086785300745411834476017011370601741611132636135666034829790079420632378510684541323201386656320542020154399549971771924653577084842553288176803⟩,
    ⟨278, ([1866301, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[1048573, 720763, 131071, 117127, 11, 13],1866301), [], 258499018975121445748292242842322427144924704929375892757283675723671881835032712859774838271517096618258342146862327798370024622819286571924074395300092677990660018719807041178077787144427753191863788075318214270912425376995⟩,
    ⟨279, ([524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[1048573, 720763, 131071, 117127, 11, 13],1048573), [278], 32312377371894856616886510251739903566266047490317112538341070866064554573982286871716411542839481908719004841372744384578245653079550511287590901579478387986415058842553024331912259849629076000746329258371285893374959583260⟩]

def group35 : List WorkCell :=
  [⟨280, ([524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[720763, 131071, 117127, 11, 13],524287), [277, 279], 4103356370507672466118274297809665345851666621906406120938691460987018478080611695883858379888745886587223833434675695567068369678156852705019893322030230510462196811683⟩,
    ⟨281, ([16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[720763, 524287, 131071, 117127, 11, 13],524161), [], 6497040968237256281419240069286742941341214089192356075341558947698175441708341889600345262817820036468891367544795800340069902365619667203030043659185785942967108405332438184259443512377344415523⟩,
    ⟨282, ([524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[131071, 117127, 11, 13],524287), [274, 276, 280], 16352500256147022355008656880765163316894522763447360220790809148936933203228559144827310071940957923591817058274479312916662576003758032957068816703088369902358652⟩,
    ⟨283, ([8191, 5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[16381, 11, 13],16381), [], 5398063942644502387288001244982721151970819680535893317359396936006155783901357433113477732359629318238349134073046887610211241136143654757265711317913398559971222334099227⟩,
    ⟨284, ([5503, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],5503), [282, 281, 283], 855155558478560720118965734646338488319314657937221073653436559810819923115103557965838152886184590813940203391870564515199954675266844294858973069246526853509773963602125142408089119457873105638707732⟩,
    ⟨285, ([3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],3), [284], 9806801321703950937491503639768086840461236367789251882034144987450960863473932125859562526435594512215432295356384930511599020493740681552426948379905378011⟩,
    ⟨286, ([228223, 131071, 117127, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],228223), [], 14987205729559954536190649303257678217752158618086465410596908902946295818148718238800442155824120913955486438254840889747942342964698652796409836711047151216066551440821474623642608686515053097513699130376393164⟩,
    ⟨287, ([228223, 117127, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 8191, 15841393],[131071, 11, 13],228223), [], 33134600921691385442149317419725441126981521100367817023803047368496573249169631261393691254240174999057151881334637580737481205871610380⟩]

def group36 : List WorkCell :=
  [⟨288, ([131071, 117127, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],131071), [286], 34744147296063475677091999316788137317812613001775029707471532511139082359078174502736394285599421334146294746714089957737781372316955834875932⟩,
    ⟨289, ([228223, 131071, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 8191, 15841393],[117127, 11, 13],228223), [], 33134600921691385442149317419725441126981521100367817023803047368496573249169631261393691254240174999057151881334637580737481205871610380⟩,
    ⟨290, ([5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 8191, 15841393],[131071, 117127, 11, 13],85153), [], 596882644410284459316834601631413831280415361457754734548853449548150979854955402355651555198590245277118462883109406467238059875144373264033688592072867⟩,
    ⟨291, ([117127, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],117127), [288, 287], 7929870794006684893535578292391621307576899036104868306739151555537183049025318829101193407622596845395793275892312309744691666518044⟩,
    ⟨292, ([3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],17), [291, 289, 290], 8457659190337848660528227039159493784338618306459347446303206727732632369548969685823071244238275878983240950442379511799754012650521912029836161631200015708675102927663756491204103398675283009108928866149945869325892897060571⟩,
    ⟨293, ([3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],3), [292], 1243⟩,
    ⟨294, ([3, 5, 31, 61, 7, 223, 241, 429943, 43, 127, 5286247, 967, 8191, 15841393],[11, 13],3), [], 421495689900465174235⟩,
    ⟨295, ([262111, 228223, 131071, 117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[16381, 11, 13],262111), [], 240704895473583570682074252942224910588322436841715937609616221455038692672455242749738272280347022601990301495181912376363478796617142742504458533954929486646285630341818026353236775448084808269403755529509665049644⟩]

def group37 : List WorkCell :=
  [⟨296, ([131071, 117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[262111, 228223, 16381, 11, 13],131071), [], 90164569718203301489836594167830104036828238001030865157577939267177516712036976295248041833592596405391238432519735572300675840504770084069833337988998908217122005167077941857059⟩,
    ⟨297, ([228223, 131071, 117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[16381, 11, 13],228223), [295], 12444151194078377810496380113284822894721253074866007680214843283386776670731225390137563427579187192980608590276370410467455198999360459631342633698967587803411988503793652436467608338202652⟩,
    ⟨298, ([262111, 228223, 117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[131071, 16381, 11, 13],262111), [], 8682532237697139077900218827484167154434031606439933411107518359119116052514508718071479340773973457665034328200883069313622417928497424819619676⟩,
    ⟨299, ([262111, 117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[228223, 131071, 16381, 11, 13],262111), [], 4140153997971501883838638641290820737732370716639468097387833757819568126547285032187374087264750937744113902413700667957712483745003144980⟩,
    ⟨300, ([228223, 117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[131071, 16381, 11, 13],228223), [298], 37291186304803656481233721763447157673766386735513251871651310492523441669396188871036560266927517588812157134660935871167858177488368802340347116721176604⟩,
    ⟨301, ([131071, 117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[16381, 11, 13],131071), [297, 296], 119423388110813465743050013672206546969782093873987079653761928867836394450685380970469407488418195952114188334222320417686269424803424648730721535920979869724⟩,
    ⟨302, ([262111, 228223, 131071, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[117127, 16381, 11, 13],262111), [], 1085316529644241397931613366776727451760559485771739933922243334709671648321916107046522582759581477221149783525110854268584191633811454973511516⟩,
    ⟨303, ([131071, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[228223, 117127, 16381, 11, 13],131071), [], 607707905141201410639969221067946977545170402787657750455864922354596821527642204130117967215523465538990282675158403988006327573122498040214343337453916770148761776942784145305298235992426272653936833153580750648832151205290309419863355248545220⟩]

def group38 : List WorkCell :=
  [⟨304, ([8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[131071, 117127, 16381, 11, 13],131041), [], 7006629948955971557406792775183293505315477816717401049300714248251596830379978014491998505526002035180093212749599063093246371206861860160186114326190637085403535270689676073368451443709006313365842627716⟩,
    ⟨305, ([8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[117127, 16381, 11, 13],65521), [302, 303, 304], 7984619254022700280132716382713304765210263025799418971455563788870433755813023166853071581468663203355732648534771545122915269739249382850758592310636137971811⟩,
    ⟨306, ([16381, 8191, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[5503, 11, 13],16381), [], 142254586242838867090570777045849944978222474201624726560260964584021733812519378975422949739909192740622553360939669529854938759638938837355241981764⟩,
    ⟨307, ([5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[11, 13],5503), [301, 300, 299, 305], 29260075756185715670672783765614988917869378522190921215219428184922006353062788869298822409402783690346679053270106136725998021498944626896514274439180389385065136356561301032282014095952599823649580769405882564⟩,
    ⟨308, ([1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[11, 13],1783), [307, 306], 23645452082248076037650679606428455861271536782293690387603785592549093369075296674079636224566133597333147102845904757771687059863078759898817052933501692206875751073103865737117923⟩,
    ⟨309, ([3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 5323, 41178727],[11, 13],3), [308], 2451700146458209257392490211639971578982128402426726014941214409033563930926718690392559415107768810617938054783029547646357264085010095117717741867501569755⟩,
    ⟨310, ([228223, 131071, 117127, 8191, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 5323, 41178727],[16381, 11, 13],228223), [], 47470670433605042347983827135612158484505280634739793225117948939714647100171318781742082860700944863359629646580688482797715578420471094836685562843690607600423754388315614492034665020⟩,
    ⟨311, ([228223, 117127, 8191, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 5323, 41178727],[131071, 16381, 11, 13],228223), [], 312821191602601323645615698483026345881349119317453346017553377291791378959326688876886234300437031401638886806225847122833697291883120392902952443437443254650860⟩]

def group39 : List WorkCell :=
  [⟨312, ([131071, 117127, 8191, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 5323, 41178727],[16381, 11, 13],131071), [310], 2688120454950073519001752438173274242571273931883020160840124028453819016699846868220213306692126063933527282587163796122120193876575984724394317794537880519083766087708⟩,
    ⟨313, ([228223, 131071, 8191, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 5323, 41178727],[117127, 16381, 11, 13],228223), [], 312821191602601323645615698483026345881349119317453346017553377291791378959326688876886234300437031401638886806225847122833697291883120392902952443437443254650860⟩,
    ⟨314, ([8191, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 5323, 41178727],[131071, 117127, 16381, 11, 13],131041), [], 321728668878906142362441683511758149222037348014496872025612035318294495707442241729257462367590915514011544567406132988383274820267228567537550289009652103299926100⟩,
    ⟨315, ([117127, 8191, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 5323, 41178727],[16381, 11, 13],117127), [312, 311], 1039561396090327257676940349453781728361351547879747265911030908758847488238451334921534230228882054393529626989454150638008052956662366236⟩,
    ⟨316, ([1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 5323, 41178727],[11, 13],1783), [315, 313, 314], 47478771327868502165953906949918475343759497889803971124259215447511776913313796996567653737428051677598274319735592915048663668437898015211920415849192948002621145797170986352299450651⟩,
    ⟨317, ([3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5503, 1397761, 967, 5323, 41178727],[11, 13],3), [316], 19250520028657977667532133851102802152635435705972479858559175997147⟩,
    ⟨318, ([466567, 234211, 228223, 131071, 117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 8191, 15841393],[11, 13],466567), [], 2340484753106374525639088068812854415271714508937774249043575394487442508560893522480505861024735920870979697300218549843435286973412511321824235582588396⟩,
    ⟨319, ([234211, 131071, 117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 8191, 15841393],[228223, 11, 13],234211), [], 3421206029763657775480571169494784419044934784300926486274524725414361573934812068287897684997515829458570265556118578425684982675829751628063668309356642768885293993148103925192705209908947202584152676⟩]

def group40 : List WorkCell :=
  [⟨320, ([228223, 131071, 117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 8191, 15841393],[11, 13],228223), [318], 112086951487503745910746163196035153506473841705705233751682832212217833781784007958345602485648247004417288336606707927574357481647360913492739580234163301796369205237094976706610692254615753888716447747460⟩,
    ⟨321, ([228223, 117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 8191, 15841393],[131071, 11, 13],228223), [], 167045502445670905186579894943890506551814779116642760818499428417754366340470183993899122980422671919246381836555300976940209022981715177162566837592056079871679416004668139031377919775154743956188991784423687734508660342007774643074724851551707285738689380⟩,
    ⟨322, ([117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 8191, 15841393],[131071, 11, 13],117127), [321], 282986088524264124248237519982102949764956949884948111421131297319295421765627031485512397106422204835917165585510629792611238958949261336673476590774754949452795919532473170897830640879378805616611651646574838486745112221290447976824860⟩,
    ⟨323, ([228223, 131071, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 8191, 15841393],[117127, 11, 13],228223), [], 167045502445670905186579894943890506551814779116642760818499428417754366340470183993899122980422671919246381836555300976940209022981715177162566837592056079871679416004668139031377919775154743956188991784423687734508660342007774643074724851551707285738689380⟩,
    ⟨324, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 8191, 15841393],[131071, 117127, 11, 13],88033), [], 67469141120436330409929094267954565506745610188076348245667086726852926096941130517470663812534414417420799105427092008060103979345750366041094611514198489876355937348947469165621887057723414835525790039048834606480140971996118115⟩,
    ⟨325, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 8191, 15841393],[117127, 11, 13],88033), [323, 324], 383811971458905951554462652098427036402151785414441956441715405124231162199024737638529369912638304048116245054254250366449161337626786274997524007153273213793212318373492731381090035770289784379146694573996073588037180⟩,
    ⟨326, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 8191, 15841393],[11, 13],5323), [320, 319, 322, 325], 42763642089347945137621994226715543714777986881683110101407655296706656287076556893311383697706359194243415351575995670443050628731396766488397098252309922689612175926359707351463715151053290368555820945632961339035974482205276848870672048100010439374901004812⟩,
    ⟨327, ([3, 5, 7, 31, 61, 223, 241, 58321, 127, 676147, 967, 8191, 15841393],[11, 13],3), [326], 11041475866013381680142946606772563519037466979671917879792139872246576237179917175236472805447983585459516617372191238653776311355737569506439571246585514841587372689802971⟩]

def group41 : List WorkCell :=
  [⟨328, ([228223, 131071, 117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 8191, 15841393],[11, 13],228223), [], 387410187994864038168011046331894277011527389059007906826247320492902074686600771952852743529771084006458751058683518916203606524365580572165583071855075021146748664823563840919500295972⟩,
    ⟨329, ([228223, 117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 8191, 15841393],[131071, 11, 13],228223), [], 33134600921691385442149317419725441126981521100367817023803047368496573249169631261393691254240174999057151881334637580737481205871610380⟩,
    ⟨330, ([131071, 117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 8191, 15841393],[11, 13],131071), [328], 34744147296063475677091999316788137317812613001775029707471532511139082359078174502736394285599421334146294746714089957737781372316955834875932⟩,
    ⟨331, ([228223, 131071, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 8191, 15841393],[117127, 11, 13],228223), [], 33134600921691385442149317419725441126981521100367817023803047368496573249169631261393691254240174999057151881334637580737481205871610380⟩,
    ⟨332, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 8191, 15841393],[131071, 117127, 11, 13],88033), [], 596882644410284459316834601631413831280415361457754734548853449548150979854955402355651555198590245277118462883109406467238059875144373264033688592072867⟩,
    ⟨333, ([117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 8191, 15841393],[11, 13],117127), [330, 329], 66520577581574484331710921491181743926752317906287893663279347900668598157331936109023297560566862772295187487344448148644940810094909095964⟩,
    ⟨334, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 8191, 15841393],[11, 13],5503), [333, 331, 332], 55610848642500547693843008130597629605848279233480726336371903178776745031634079423248228841415865812175225144435826401481484750642168347805784065755⟩,
    ⟨335, ([1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 8191, 15841393],[11, 13],1783), [334], 34557866933634972066509906614770239863634939174053999631370025651488534760598223182903224144051835148877897282628814421552745865290680859178531408076462158196272260344421799668891060622464329849057766502080650601213085194619750627⟩]

def group42 : List WorkCell :=
  [⟨336, ([3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 8191, 15841393],[11, 13],3), [335], 26211270524725477088398067793119466850446948721242432532349451768828553510660840050413099577425564475868891⟩,
    ⟨337, ([3, 5, 7, 31, 61, 223, 43, 127, 240283, 241, 493567, 967, 5323, 41178727],[11, 13],3), [], 21002281364872935679823627307636665714765625531040453945739231696964921928933508400635897033719545649426669658574519624908729148913344222964085729693996461752518031067⟩,
    ⟨338, ([3, 5, 31, 61, 43, 241, 1326463, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],3), [], 322052959810899723648756169523320464905651101958717403629221925577055678609115⟩,
    ⟨339, ([720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[3874111, 1048573, 131071, 117127, 11, 13],2883049), [], 212895070989803321358772986751945390603907464332898444864676644242890429362669178948136198826563497579117876731224508224648679795786645008490750250206593230333614171150963570724734274154551894807873940⟩,
    ⟨340, ([1048573, 720763, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[131071, 117127, 11, 13],1048573), [], 446473323916409680894281139073866998437853972071246560646222324315410302350750442401638202588580032126570484331526490369505410554516551450962784479611766770234822379857987149131297580589447688978883271994211⟩,
    ⟨341, ([1048573, 524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[3874111, 720763, 131071, 117127, 11, 13],2097145), [], 12742810822703849078966081750333581581585941829308665481241439683030222565891151034582188245468347899999545126282194198586596353320075570638537482867646403894572650901991505134721108137061976540⟩,
    ⟨342, ([524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[3874111, 1048573, 720763, 131071, 117127, 11, 13],2097145), [], 752305922491624325853782162373165529566309627507686174192321730416455946134515651031804320371315468239724971259597399700702926401943852933314413196259464374885712636599541524472485437193284376168688801625834503993495217366265759334799536953269441410326710011171176665124876⟩,
    ⟨343, ([524287, 16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[720763, 131071, 117127, 11, 13],1048573), [341, 342], 70118688621281707975423886992452375825223725584889808893588536850167008904839015198663459646518335604244219716038751484898915496960684567889855446092186530745553312293395016237006421056952419200256489533817107374904820820279843001282731974879980927717217204904184444⟩]

def group43 : List WorkCell :=
  [⟨344, ([16381, 8191, 5503, 43, 3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[524287, 131071, 117127, 11, 13],524161), [], 1512710230480240723548085913868767320565802590086755640987966891987184607091068154555757704486148168568984427282754696824831564126153519839089840820085044883984694224923974713621667564052⟩,
    ⟨345, ([8191, 5503, 43, 3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[16381, 11, 13],16381), [], 5398063942644502387288001244982721151970819680535893317359396936006155783901357433113477732359629318238349134073046887610211241136143654757265711317913398559971222334099227⟩,
    ⟨346, ([5503, 43, 3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],5503), [340, 339, 343, 344, 345], 80418442245266116459097954305414999501714229967625818047089650767104110526750830914388772172728550118323501419749361836097582206409712609222325340990028230478581308⟩,
    ⟨347, ([3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],3), [346], 9806801321703950937491503639768086840461236367789251882034144987450960863473932125859562526435594512215432295356384930511599020493740681552426948379905378011⟩,
    ⟨348, ([228223, 131071, 117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 5323, 41178727],[16381, 11, 13],228223), [], 896695611900029998975337006302689802892004051034129194401385682280433759403163572685302395641596196324041081758441969825427336235760039649628612663274743025967154192795850914091376008294973200012932614392972⟩,
    ⟨349, ([228223, 117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 5323, 41178727],[131071, 16381, 11, 13],228223), [], 2513076367844628402571180923823801159779723318313459556872448695369862584913863773696831161767851649817438315135165703504671267751139301122041538829600530788845548⟩,
    ⟨350, ([131071, 117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 5323, 41178727],[16381, 11, 13],131071), [348], 2688120454950073519001752438173274242571273931883020160840124028453819016699846868220213306692126063933527282587163796122120193876575984724394317794537880519083766087708⟩,
    ⟨351, ([228223, 131071, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 5323, 41178727],[117127, 16381, 11, 13],228223), [], 312821191602601323645615698483026345881349119317453346017553377291791378959326688876886234300437031401638886806225847122833697291883120392902952443437443254650860⟩]

def group44 : List WorkCell :=
  [⟨352, ([8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 5323, 41178727],[131071, 117127, 16381, 11, 13],131041), [], 2698855685586943097070717205840202504629176273853192576649025324367327753047415648507982982876472094608161354850499626435415846223492235699474036326011024697181564250425612⟩,
    ⟨353, ([117127, 8191, 5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 5323, 41178727],[16381, 11, 13],117127), [350, 349], 76711388432535895432493193065480460018055490558194481159415320624375073467342181880186341020908821256011467395787679972257054221131448490922190782165092433948⟩,
    ⟨354, ([16381, 8191, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 5323, 41178727],[5503, 11, 13],16381), [], 142254586242838867090570777045849944978222474201624726560260964584021733812519378975422949739909192740622553360939669529854938759638938837355241981764⟩,
    ⟨355, ([5503, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 5323, 41178727],[11, 13],5503), [353, 351, 352], 59924635148668345693510582982244209571402784990239342220573431833474145174403542924093042501565179444611185674612321124421444552031527085784526513348001771171390659420393240335825727008466323456076665463097448255796⟩,
    ⟨356, ([1783, 43, 3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 5323, 41178727],[11, 13],1783), [355, 354], 23645452082248076037650679606428455861271536782293690387603785592549093369075296674079636224566133597333147102845904757771687059863078759898817052933501692206875751073103865737117923⟩,
    ⟨357, ([3, 5, 7, 31, 61, 223, 241, 58321, 127, 2704591, 967, 5323, 41178727],[11, 13],3), [356], 2451700146458209257392490211639971578982128402426726014941214409033563930926718690392559415107768810617938054783029547646357264085010095117717741867501569755⟩,
    ⟨358, ([3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 699007, 967, 5323, 41178727],[11, 13],3), [], 1344146007351867883508712147688746605745000033986589052527310828605755003451744537640697410158050921563306858298892276960584719553647875272571540534373580699107786077915⟩,
    ⟨359, ([3, 5, 31, 61, 127, 7, 223, 241, 429943, 967, 5323, 41178727],[11, 13],3), [], 661665490980088490053707081266247682476083237780937183941387155666630647531227⟩]

def group45 : List WorkCell :=
  [⟨360, ([131071, 117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 933151, 967, 8191, 15841393],[11, 13],131071), [], 417556433950845049431808845014758565280205271172690760430555956733269697817178056198430589223246031083388679013514132443514466368921515231258569603337505724227999363978547589669721540001442074397844⟩,
    ⟨361, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 933151, 967, 8191, 15841393],[11, 13],5503), [360], 1110055401022551202028030525174101547308810075356500772688786563965230005726797586009884364011027518032968174262950410616745689108517467951579329212510963057042882252250639501386508101224336382615319745846615296890644928577608964196059⟩,
    ⟨362, ([1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 933151, 967, 8191, 15841393],[11, 13],1783), [361], 31430196880714876957890652752003224908216852030867812237711428362207275095532370746345129758347341221603837832473335628329041515113804062949736603764832510622809484322041766799898025898678757562872689273600386925100771⟩,
    ⟨363, ([3, 5, 7, 31, 61, 223, 127, 676147, 241, 933151, 967, 8191, 15841393],[11, 13],3), [362], 26211270524725477088398067793119466850446948721242432532349451768828553510660840050413099577425564475868891⟩,
    ⟨364, ([131071, 117127, 8191, 5503, 43, 3, 5, 31, 61, 241, 58321, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[16381, 11, 13],131071), [], 20508731498337352897657413010965532246179763274253999029847137668257286199187064119111734822785385619610040913293180817582093764317138555331377546650221866753263596⟩,
    ⟨365, ([8191, 5503, 43, 3, 5, 31, 61, 241, 58321, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[117127, 16381, 11, 13],65521), [], 855301507440914496753758883689366882973080788173510870275966094757275003708493409968244661637472007269299116101581378883352748234959216532559745418088802394708483428231454433056922789225688850100674595⟩,
    ⟨366, ([5503, 43, 3, 5, 31, 61, 241, 58321, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],5503), [364, 365], 2688120454950073358167436745725026352968995283400614362394847485123073222039537041643335908545243894940069557571689734188927659550146662662384181433666697855909739679388⟩,
    ⟨367, ([3, 5, 31, 61, 241, 58321, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],3), [366], 203679294779834479813119797971130557808367898505005428602534182157058319373492200217295421940588535505695138503729539189264415794446274081341337998632727670688898376579988945142284685639501531⟩]

def group46 : List WorkCell :=
  [⟨368, ([117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 676147, 967, 8191, 15841393],[11, 13],117127), [], 2220110807310313465844394773780331467064149020027636362583694781404929688418804453054281619506344905110412794847098399059156440636339359380276788062135440774040934885125654892545293819198020355277905777015457364589268834946510615548020⟩,
    ⟨369, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 676147, 967, 8191, 15841393],[11, 13],5503), [368], 19173251097447420606679201773808510986942258143388386206901027041735407032645768285884814262995881824437550243764835872143237661868364339760372442134885811931⟩,
    ⟨370, ([1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 676147, 967, 8191, 15841393],[11, 13],1783), [369], 31430196880714876957890652752003224908216852030867812237711428362207275095532370746345129758347341221603837832473335628329041515113804062949736603764832510622809484322041766799898025898678757562872689273600386925100771⟩,
    ⟨371, ([3, 5, 7, 31, 61, 223, 241, 493567, 127, 676147, 967, 8191, 15841393],[11, 13],3), [370], 26211270524725477088398067793119466850446948721242432532349451768828553510660840050413099577425564475868891⟩,
    ⟨372, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 676147, 967, 680767],[11, 13, 5503],16381), [], 276353550618131976209225909721371736135551850659020413666370728491119053381046308097940733159402822866424844847772125686836022039083050663348573866629814655955649484676302414666390564363663258855475078005109114797422785848835926706724⟩,
    ⟨373, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 676147, 967, 680767],[11, 13, 5503],5323), [372], 9723326153015750838149447783196520443375108345947897043409454923400559436690658894081665323846428668461760487789853002939305521974760863847122650975538185711241516638369993396078026207750900422323566091516912409908195435860207323586848285154399716⟩,
    ⟨374, ([43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 676147, 967, 680767],[11, 13, 5503],673), [373], 16867285605284262129429531020502223736964334429506020497749368624372778033261515966766144670204466393759206688108495219358578186134424270075925022523252708651757709212517952321518488316141763456564420662376442392191219159167023139⟩,
    ⟨375, ([3, 5, 7, 31, 61, 223, 241, 493567, 127, 676147, 967, 680767],[11, 13, 5503],3), [374], 102939145148024539⟩]

def group47 : List WorkCell :=
  [⟨376, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 933151],[11, 13, 5503],16381), [], 4318024228408312128269154719425774143533065208971358317143276493100959929205977667616092723184196856371361412168653799481636508743375815341498774541996672589512518823688190781073003096297800461942188017763873068904318991378818845220⟩,
    ⟨377, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 933151],[11, 13, 5503],5323), [376], 9723326153015750838149447783196520443375108345947897043409454923400559436690658894081665323846428668461760487789853002939305521974760863847122650975538185711241516638369993396078026207750900422323566091516912409908195435860207323586848285154399716⟩,
    ⟨378, ([43, 3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 933151],[11, 13, 5503],673), [377], 16867285605284262129429531020502223736964334429506020497749368624372778033261515966766144670204466393759206688108495219358578186134424270075925022523252708651757709212517952321518488316141763456564420662376442392191219159167023139⟩,
    ⟨379, ([3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 933151],[11, 13, 5503],3), [378], 102939145148024539⟩,
    ⟨380, ([3, 5, 7, 31, 61, 223, 241, 493567, 43, 127, 5286247, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨381, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 1283083],[11, 13, 5503],16381), [], 4318024228408312128269154719425774143533065208971358317143276493100959929205977667616092723184196856371361412168653799481636508743375815341498774541996672589512518823688190781073003096297800461942188017763873068904318991378818845220⟩,
    ⟨382, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 1283083],[11, 13, 5503],5323), [381], 9723326153015750838149447783196520443375108345947897043409454923400559436690658894081665323846428668461760487789853002939305521974760863847122650975538185711241516638369993396078026207750900422323566091516912409908195435860207323586848285154399716⟩,
    ⟨383, ([43, 3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 1283083],[11, 13, 5503],673), [382], 16867285605284262129429531020502223736964334429506020497749368624372778033261515966766144670204466393759206688108495219358578186134424270075925022523252708651757709212517952321518488316141763456564420662376442392191219159167023139⟩]

def group48 : List WorkCell :=
  [⟨384, ([3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 1283083],[11, 13, 5503],3), [383], 102939145148024539⟩,
    ⟨385, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 127, 2704591],[11, 13, 5503],16381), [], 4318024228408312128269154719425774143533065208971358317143276493100959929205977667616092723184196856371361412168653799481636508743375815341498774541996672589512518823688190781073003096297800461942188017763873068904318991378818845220⟩,
    ⟨386, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 127, 2704591],[11, 13, 5503],5323), [385], 9723326153015750838149447783196520443375108345947897043409454923400559436690658894081665323846428668461760487789853002939305521974760863847122650975538185711241516638369993396078026207750900422323566091516912409908195435860207323586848285154399716⟩,
    ⟨387, ([43, 3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 127, 2704591],[11, 13, 5503],673), [386], 16867285605284262129429531020502223736964334429506020497749368624372778033261515966766144670204466393759206688108495219358578186134424270075925022523252708651757709212517952321518488316141763456564420662376442392191219159167023139⟩,
    ⟨388, ([3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 127, 2704591],[11, 13, 5503],3), [387], 102939145148024539⟩,
    ⟨389, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 967, 680767, 241, 933151, 127, 2704591],[11, 13, 5503],16381), [], 4318024228408312128269154719425774143533065208971358317143276493100959929205977667616092723184196856371361412168653799481636508743375815341498774541996672589512518823688190781073003096297800461942188017763873068904318991378818845220⟩,
    ⟨390, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 967, 680767, 241, 933151, 127, 2704591],[11, 13, 5503],5323), [389], 9723326153015750838149447783196520443375108345947897043409454923400559436690658894081665323846428668461760487789853002939305521974760863847122650975538185711241516638369993396078026207750900422323566091516912409908195435860207323586848285154399716⟩,
    ⟨391, ([43, 3, 5, 7, 31, 61, 223, 967, 680767, 241, 933151, 127, 2704591],[11, 13, 5503],337), [390], 16867285605284262129429458922918796640600416511620342420650849586487995908950447167439017666087544719553341284582868137717956198259737899993837883845695179657818907663259625603072410837940431021805865256053947083477664322523611419⟩]

def group49 : List WorkCell :=
  [⟨392, ([3, 5, 7, 31, 61, 223, 967, 680767, 241, 933151, 127, 2704591],[11, 13, 5503],3), [391], 12867393118684891⟩,
    ⟨393, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 967, 680767, 241, 1283083, 127, 2704591],[11, 13, 5503],16381), [], 4318024228408312128269154719425774143533065208971358317143276493100959929205977667616092723184196856371361412168653799481636508743375815341498774541996672589512518823688190781073003096297800461942188017763873068904318991378818845220⟩,
    ⟨394, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 967, 680767, 241, 1283083, 127, 2704591],[11, 13, 5503],5323), [393], 9723326153015750838149447783196520443375108345947897043409454923400559436690658894081665323846428668461760487789853002939305521974760863847122650975538185711241516638369993396078026207750900422323566091516912409908195435860207323586848285154399716⟩,
    ⟨395, ([43, 3, 5, 7, 31, 61, 223, 967, 680767, 241, 1283083, 127, 2704591],[11, 13, 5503],337), [394], 16867285605284262129429458922918796640600416511620342420650849586487995908950447167439017666087544719553341284582868137717956198259737899993837883845695179657818907663259625603072410837940431021805865256053947083477664322523611419⟩,
    ⟨396, ([3, 5, 7, 31, 61, 223, 967, 680767, 241, 1283083, 127, 2704591],[11, 13, 5503],3), [395], 12867393118684891⟩,
    ⟨397, ([117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 1283083, 967, 8191, 15841393],[11, 13],117127), [], 14691460940212335074501730182565518454909220975116830230702560834065857929391426707657865603824568230729542637835218026078902753830295587169298739594437721787897911988918063162976175388203412149303407888643460620⟩,
    ⟨398, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 1283083, 967, 8191, 15841393],[11, 13],5503), [397], 19173251097447420606679201773808510986942258143388386206901027041735407032645768285884814262995881824437550243764835872143237661868364339760372442134885811931⟩,
    ⟨399, ([1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 1283083, 967, 8191, 15841393],[11, 13],1783), [398], 31430196880714876957890652752003224908216852030867812237711428362207275095532370746345129758347341221603837832473335628329041515113804062949736603764832510622809484322041766799898025898678757562872689273600386925100771⟩]

def group50 : List WorkCell :=
  [⟨400, ([3, 5, 7, 31, 61, 223, 127, 676147, 241, 1283083, 967, 8191, 15841393],[11, 13],3), [399], 26211270524725477088398067793119466850446948721242432532349451768828553510660840050413099577425564475868891⟩,
    ⟨401, ([3, 5, 7, 31, 61, 223, 43, 127, 240283, 241, 933151, 967, 5323, 41178727],[11, 13],3), [], 21002281364872935679823627307636665714765625531040453945739231696964921928933508400635897033719545649426669658574519624908729148913344222964085729693996461752518031067⟩,
    ⟨402, ([3, 5, 31, 61, 43, 127, 240283, 7, 223, 241, 9458767, 967, 8191, 15841393],[11, 13],3), [], 421495689900465174235⟩,
    ⟨403, ([117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 933151, 127, 2704591, 967, 8191, 15841393],[11, 13],117127), [], 14010868969166121553899507696691053824338170027844267111494599184099061898604799945505014041790842091363786982790927829793967153672192784635609941328934923217114127820402332577373317744017378378728900988268⟩,
    ⟨404, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 933151, 127, 2704591, 967, 8191, 15841393],[11, 13],5503), [403], 19173251097447420606679201773808510986942258143388386206901027041735407032645768285884814262995881824437550243764835872143237661868364339760372442134885811931⟩,
    ⟨405, ([1783, 43, 3, 5, 7, 31, 61, 223, 241, 933151, 127, 2704591, 967, 8191, 15841393],[11, 13],1783), [404], 31430196880714876957890652752003224908216852030867812237711428362207275095532370746345129758347341221603837832473335628329041515113804062949736603764832510622809484322041766799898025898678757562872689273600386925100771⟩,
    ⟨406, ([3, 5, 7, 31, 61, 223, 241, 933151, 127, 2704591, 967, 8191, 15841393],[11, 13],3), [405], 26211270524725477088398067793119466850446948721242432532349451768828553510660840050413099577425564475868891⟩,
    ⟨407, ([117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 2704591, 967, 8191, 15841393],[11, 13],117127), [], 185432306821040637529070347020585685385652267439158590948795073525191987747399139355921220392875119248568840742664854955314442869080964295825867952180301711803606426839035083790027532⟩]

def group51 : List WorkCell :=
  [⟨408, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 2704591, 967, 8191, 15841393],[11, 13],5503), [407], 19173251097447420606679201773808510986942258143388386206901027041735407032645768285884814262995881824437550243764835872143237661868364339760372442134885811931⟩,
    ⟨409, ([1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 2704591, 967, 8191, 15841393],[11, 13],1783), [408], 31430196880714876957890652752003224908216852030867812237711428362207275095532370746345129758347341221603837832473335628329041515113804062949736603764832510622809484322041766799898025898678757562872689273600386925100771⟩,
    ⟨410, ([3, 5, 7, 31, 61, 223, 241, 493567, 127, 2704591, 967, 8191, 15841393],[11, 13],3), [409], 26211270524725477088398067793119466850446948721242432532349451768828553510660840050413099577425564475868891⟩,
    ⟨411, ([117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 1283083, 127, 2704591, 967, 8191, 15841393],[11, 13],117127), [], 2763156694487342797652935192295695623541657141434529288840220474082112129738914062916058605748566335959014771999049972900909494393248477199523520854963882355554010035024366140⟩,
    ⟨412, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 1283083, 127, 2704591, 967, 8191, 15841393],[11, 13],5503), [411], 19173251097447420606679201773808510986942258143388386206901027041735407032645768285884814262995881824437550243764835872143237661868364339760372442134885811931⟩,
    ⟨413, ([1783, 43, 3, 5, 7, 31, 61, 223, 241, 1283083, 127, 2704591, 967, 8191, 15841393],[11, 13],1783), [412], 31430196880714876957890652752003224908216852030867812237711428362207275095532370746345129758347341221603837832473335628329041515113804062949736603764832510622809484322041766799898025898678757562872689273600386925100771⟩,
    ⟨414, ([3, 5, 7, 31, 61, 223, 241, 1283083, 127, 2704591, 967, 8191, 15841393],[11, 13],3), [413], 26211270524725477088398067793119466850446948721242432532349451768828553510660840050413099577425564475868891⟩,
    ⟨415, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 967, 680767, 127, 241, 979423],[11, 13, 5503],16381), [], 7670351870829094537408030020175443963821043739815803501067674544010819165350311958663693716966050303750227999334554340205452105019976477604693916374045999764036073891983295932573344774659827006405804172328936193706508⟩]

def group52 : List WorkCell :=
  [⟨416, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 967, 680767, 127, 241, 979423],[11, 13, 5503],5323), [415], 514748600531484344214952503150143974760508647956985242569353656055350908702222512364083167671860258882047328080986717807216552182920404699877672476862736700219561715142700345606713246143136918761520419954897783975541095322516⟩,
    ⟨417, ([43, 3, 5, 7, 31, 61, 223, 967, 680767, 127, 241, 979423],[11, 13, 5503],43), [416], 16867285605152356803370016904901677914155399793331102904132810481677852747841690534903267485035971360256840336155216034790319819034379092469106129052850831409709242720030591615147743074265841113149997181811403254243643893393536731⟩,
    ⟨418, ([3, 5, 7, 31, 61, 223, 967, 680767, 127, 241, 979423],[11, 13, 5503],3), [417], 25131598595803⟩,
    ⟨419, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 967, 7457503],[11, 13, 5503],16381), [], 958793983853636817176003752521930495477630467476975437633459318001352395668788994832961714620756287968778499916819292525681513127497059700170692387470856673316084402475560652350310319843123330411401926643337296136692⟩,
    ⟨420, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 967, 7457503],[11, 13, 5503],5323), [419], 514748600531484344214952503150143974760508647956985242569353656055350908702222512364083167671860258882047328080986717807216552182920404699877672476862736700219561715142700345606713246143136918761520419954897783975541095322516⟩,
    ⟨421, ([43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 967, 7457503],[11, 13, 5503],43), [420], 16867285605152356803370016904901677914155399793331102904132810481677852747841690534903267485035971360256840336155216034790319819034379092469106129052850831409709242720030591615147743074265841113149997181811403254243643893393536731⟩,
    ⟨422, ([3, 5, 7, 31, 61, 223, 127, 676147, 241, 967, 7457503],[11, 13, 5503],3), [421], 25131598595803⟩,
    ⟨423, ([8191, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 933151, 967, 5323, 41178727],[11, 13, 5503],8191), [], 2736873002470917000036919184691306538282531607947025078992891010790097886621271628143905628463861568135478636039392225750092089283858576459989600866374151570734857389262827226745693790519122831323778015579011644326615481782834412613892053927031309060903827694691⟩]

def group53 : List WorkCell :=
  [⟨424, ([3, 5, 7, 31, 61, 223, 127, 676147, 241, 933151, 967, 5323, 41178727],[11, 13, 5503],3), [423], 472180272672243695108141097999709164993064837242059732284093018933382924209946222115031267811281614780605755944639443453659⟩,
    ⟨425, ([131071, 117127, 5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],131071), [], 265076807373531155983673090490632151167393592848015058192989597405541094658494373342410234722895975754900320028031081830885172823463102988⟩,
    ⟨426, ([5503, 5323, 43, 3, 5, 31, 61, 241, 58321, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[117127, 11, 13],88033), [], 52194553129794965827445070849366350158178518843575033797650428040022627614637267637998874528688219662723596580658329718272364644271057476754102103910157751044206663342981574894284013698899505253564⟩,
    ⟨427, ([5323, 43, 3, 5, 31, 61, 241, 58321, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],5323), [425, 426], 8271968607203882172273740418677218651602837543390479866591338977520395562779400029089274909704121579723682127097178971502411936561595127218601401235191068367266406391743123362045761943018871146670067011294669914338601899314756⟩,
    ⟨428, ([3, 5, 31, 61, 241, 58321, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],3), [427], 154056013708319914772243650417969213125583013927854524929395826411227⟩,
    ⟨429, ([117127, 5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 241, 979423, 967, 8191, 15841393],[11, 13],117127), [], 2396656392864833851803880303533724977928986590020838950317230426208692352483849554337836702245864650659945883220134133814857369383238502954362064937254455388⟩,
    ⟨430, ([5503, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 241, 979423, 967, 8191, 15841393],[11, 13],5503), [429], 19173251097447420606679201773808510986942258143388386206901027041735407032645768285884814262995881824437550243764835872143237661868364339760372442134885811931⟩,
    ⟨431, ([1783, 43, 3, 5, 7, 31, 61, 223, 127, 241, 979423, 967, 8191, 15841393],[11, 13],1783), [430], 29974171524729611356187327905181948605906155630318777553210372780615406321813158913358652640274010735997756386004253922946325252180665230371806865285603357437826046546685813095671044907005890849034213914704379619⟩]

def group54 : List WorkCell :=
  [⟨432, ([3, 5, 7, 31, 61, 223, 127, 241, 979423, 967, 8191, 15841393],[11, 13],3), [431], 3276408764509485221475472205938231472243057780326999797459948893480029165119488334926612332071598100760283⟩,
    ⟨433, ([16381, 8191, 5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 2704591, 241, 967, 7457503],[11, 13, 5503],16381), [], 958793983853636817176003752521930495477630467476975437633459318001352395668788994832961714620756287968778499916819292525681513127497059700170692387470856673316084402475560652350310319843123330411401926643337296136692⟩,
    ⟨434, ([5323, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 2704591, 241, 967, 7457503],[11, 13, 5503],5323), [433], 29271651879618760073070273010334883062864970621644839550733125037248541122397534442595544959803499584680864429766753595276932818230515238125629201052758539979374590898324015830554844853202636528647366648583060⟩,
    ⟨435, ([43, 3, 5, 7, 31, 61, 223, 127, 2704591, 241, 967, 7457503],[11, 13, 5503],43), [434], 16867285605152356803370016904901677914155399793331102904132810481677852747841690534903267485035971360256840336155216034790319819034379092469106129052850831409709242720030591615147743074265841113149997181811403254243643893393536731⟩,
    ⟨436, ([3, 5, 7, 31, 61, 223, 127, 2704591, 241, 967, 7457503],[11, 13, 5503],3), [435], 25131598595803⟩,
    ⟨437, ([117127, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 493567, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],117127), [], 2763156694487342797652935192295695623541657141434529288840220474082112129738914062916058605748566335959014771999049972900909494393248477199523520854963882355554010035024366140⟩,
    ⟨438, ([1783, 3, 5, 7, 31, 61, 223, 241, 493567, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],1783), [437], 13684824119052644858977059954800998360156990659411588245048198180531949250207613861218896856268118081035854326402200624587884100121549247767909146512599246413768996542389441884941319511320355304904229731⟩,
    ⟨439, ([3, 5, 7, 31, 61, 223, 241, 493567, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],3), [438], 15923656949269653400250368410038836663269083⟩]

def group55 : List WorkCell :=
  [⟨440, ([117127, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 933151, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],117127), [], 5658944910310078049593211273821584637013313825657915983544771530920165641705296000852088024573063856044062253054054342755848947975885089317730335442761856312493022094591990631060⟩,
    ⟨441, ([1783, 3, 5, 7, 31, 61, 223, 241, 933151, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],1783), [440], 13684824119052644858977059954800998360156990659411588245048198180531949250207613861218896856268118081035854326402200624587884100121549247767909146512599246413768996542389441884941319511320355304904229731⟩,
    ⟨442, ([3, 5, 7, 31, 61, 223, 241, 933151, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],3), [441], 15923656949269653400250368410038836663269083⟩,
    ⟨443, ([117127, 5323, 1783, 3, 5, 7, 31, 61, 223, 241, 1283083, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],117127), [], 2396656392864833851803880303533724977928986590020838950317230426208692352483849554337836702245864650659945883220134133814857369383238502954362064937254455388⟩,
    ⟨444, ([1783, 3, 5, 7, 31, 61, 223, 241, 1283083, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],1783), [443], 13684824119052644858977059954800998360156990659411588245048198180531949250207613861218896856268118081035854326402200624587884100121549247767909146512599246413768996542389441884941319511320355304904229731⟩,
    ⟨445, ([3, 5, 7, 31, 61, 223, 241, 1283083, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],3), [444], 15923656949269653400250368410038836663269083⟩,
    ⟨446, ([8191, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 676147, 967, 5323, 41178727],[11, 13, 5503],8191), [], 2736873002470917000036919184691306538282531607947025078992891010790097886621271628143905628463861568135478636039392225750092089283858576459989600866374151570734857389262827226745693790519122831323778015579011644326615481782834412613892053927031309060903827694691⟩,
    ⟨447, ([3, 5, 7, 31, 61, 223, 241, 493567, 127, 676147, 967, 5323, 41178727],[11, 13, 5503],3), [446], 472180272672243695108141097999709164993064837242059732284093018933382924209946222115031267811281614780605755944639443453659⟩]

def group56 : List WorkCell :=
  [⟨448, ([3, 5, 31, 61, 127, 676147, 7, 223, 241, 9458767, 967, 5323, 41178727],[11, 13],3), [], 661665490980088490053707081266247682476083237780937183941387155666630647531227⟩,
    ⟨449, ([8191, 1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 1283083, 967, 5323, 41178727],[11, 13, 5503],8191), [], 2736873002470917000036919184691306538282531607947025078992891010790097886621271628143905628463861568135478636039392225750092089283858576459989600866374151570734857389262827226745693790519122831323778015579011644326615481782834412613892053927031309060903827694691⟩,
    ⟨450, ([3, 5, 7, 31, 61, 223, 127, 676147, 241, 1283083, 967, 5323, 41178727],[11, 13, 5503],3), [449], 472180272672243695108141097999709164993064837242059732284093018933382924209946222115031267811281614780605755944639443453659⟩,
    ⟨451, ([8191, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 493567, 127, 2704591, 967, 5323, 41178727],[11, 13, 5503],8191), [], 2736873002470917000036919184691306538282531607947025078992891010790097886621271628143905628463861568135478636039392225750092089283858576459989600866374151570734857389262827226745693790519122831323778015579011644326615481782834412613892053927031309060903827694691⟩,
    ⟨452, ([3, 5, 7, 31, 61, 223, 241, 493567, 127, 2704591, 967, 5323, 41178727],[11, 13, 5503],3), [451], 472180272672243695108141097999709164993064837242059732284093018933382924209946222115031267811281614780605755944639443453659⟩,
    ⟨453, ([8191, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 933151, 127, 2704591, 967, 5323, 41178727],[11, 13, 5503],8191), [], 342109125308864625004614898086413317285316450993378134874111376348762235827658953517988203557982696016934829504924028218761511160482322057498700108296768946341857173657853403343211723814890353915472251947376455540785909780851394226541542042660487784305491731363⟩,
    ⟨454, ([3, 5, 7, 31, 61, 223, 241, 933151, 127, 2704591, 967, 5323, 41178727],[11, 13, 5503],3), [453], 472180272672243695108141097999709164993064837242059732284093018933382924209946222115031267811281614780605755944639443453659⟩,
    ⟨455, ([8191, 1783, 43, 3, 5, 7, 31, 61, 223, 241, 1283083, 127, 2704591, 967, 5323, 41178727],[11, 13, 5503],8191), [], 342109125308864625004614898086413317285316450993378134874111376348762235827658953517988203557982696016934829504924028218761511160482322057498700108296768946341857173657853403343211723814890353915472251947376455540785909780851394226541542042660487784305491731363⟩]

def group57 : List WorkCell :=
  [⟨456, ([3, 5, 7, 31, 61, 223, 241, 1283083, 127, 2704591, 967, 5323, 41178727],[11, 13, 5503],3), [455], 472180272672243695108141097999709164993064837242059732284093018933382924209946222115031267811281614780605755944639443453659⟩,
    ⟨457, ([5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 240283, 967, 680767],[11, 13],5323), [], 527102566945076396110023655823694946240500434745760591037118384557408118886414305787925804705818837635269026348569624624728407913904341893305163247936698921274620710033199972718916310262213866078619439374609629114631495639160236⟩,
    ⟨458, ([3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 240283, 967, 680767],[11, 13],3), [457], 16179569032412857362489734996847803780906662088720937105169233295084004264190533154109055444991247254617550735647959652577182751766235⟩,
    ⟨459, ([5323, 1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 699007],[11, 13],5323), [], 527102566945076396110023655823694946240500434745760591037118384557408118886414305787925804705818837635269026348569624624728407913904341893305163247936698921274620710033199972718916310262213866078619439374609629114631495639160236⟩,
    ⟨460, ([3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 699007],[11, 13],3), [459], 16179569032412857362489734996847803780906662088720937105169233295084004264190533154109055444991247254617550735647959652577182751766235⟩,
    ⟨461, ([1783, 3, 5, 7, 31, 61, 127, 223, 241, 58321, 43, 967, 1829563],[11, 13],1783), [], 1372324961217257092636572753674822365891788689716788521138100399311241494635620396852260111766001267481601098754280996569988267992142663256879432945910314427230551145975529933225265401876949401920556496424846260887864184800288901695585486148463407722260904163⟩,
    ⟨462, ([3, 5, 7, 31, 61, 127, 223, 241, 58321, 43, 967, 1829563],[11, 13],3), [461], 6086077438828972222922718648111376684815615516561690822617711609450191605639890519438984798385883⟩,
    ⟨463, ([1783, 3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5286247],[11, 13],1783), [], 1372324961217257092636572753674822365891788689716788521138100399311241494635620396852260111766001267481601098754280996569988267992142663256879432945910314427230551145975529933225265401876949401920556496424846260887864184800288901695585486148463407722260904163⟩]

def group58 : List WorkCell :=
  [⟨464, ([3, 5, 7, 31, 61, 223, 241, 58321, 967, 680767, 43, 127, 5286247],[11, 13],3), [463], 6086077438828972222922718648111376684815615516561690822617711609450191605639890519438984798385883⟩,
    ⟨465, ([1783, 43, 3, 5, 7, 31, 61, 223, 127, 241, 979423, 967, 5323, 41178727],[11, 13, 5503],1783), [], 5099841016464593388483041733001217944884162800041523056077922789392696623459313336467828155452995355050642907697618678025674238740925481105377972256311301817519180202714360868213822748327506869846660496170737943845729904150535108326810519280173837083⟩,
    ⟨466, ([3, 5, 7, 31, 61, 223, 127, 241, 979423, 967, 5323, 41178727],[11, 13, 5503],3), [465], 12498507749903429550360711952740164964627936396959907210023674011047983799340885722555692554065659611⟩,
    ⟨467, ([1783, 43, 3, 5, 7, 31, 61, 127, 223, 241, 493567, 967, 680767],[11, 13, 5323],1783), [], 707368113788071186507268948690147567110176751703139304248015428442934848199294334077771487936066698151370489567869907851767808017297518955260084554186518781803239556201170099299⟩,
    ⟨468, ([3, 5, 7, 31, 61, 127, 223, 241, 493567, 967, 680767],[11, 13, 5323],3), [467], 4355094255421075444808619480513309387823188953073209146931436599824360883303439877762407847151598756490896381854398651445785851718774793094875⟩,
    ⟨469, ([3, 5, 31, 61, 43, 127, 699007, 7, 223, 241, 9458767, 967, 8191, 15841393],[11, 13],3), [], 421495689900465174235⟩,
    ⟨470, ([1783, 43, 3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 933151],[11, 13, 5323],1783), [], 707368113788071186507268948690147567110176751703139304248015428442934848199294334077771487936066698151370489567869907851767808017297518955260084554186518781803239556201170099299⟩,
    ⟨471, ([3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 933151],[11, 13, 5323],3), [470], 4355094255421075444808619480513309387823188953073209146931436599824360883303439877762407847151598756490896381854398651445785851718774793094875⟩]

def group59 : List WorkCell :=
  [⟨472, ([1783, 43, 3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 1283083],[11, 13, 5323],1783), [], 707368113788071186507268948690147567110176751703139304248015428442934848199294334077771487936066698151370489567869907851767808017297518955260084554186518781803239556201170099299⟩,
    ⟨473, ([3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 1283083],[11, 13, 5323],3), [472], 4355094255421075444808619480513309387823188953073209146931436599824360883303439877762407847151598756490896381854398651445785851718774793094875⟩,
    ⟨474, ([1783, 3, 5, 7, 31, 61, 127, 223, 43, 241, 82903, 967, 680767],[11, 13],1783), [], 258105638304528081179895876202263860280875200335954595544667161723708128209384226764527351711391381868216353314877584626937545077802264051739820017955236035894644430452391647934321651731213446407241284881034837221438954083⟩,
    ⟨475, ([3, 5, 7, 31, 61, 127, 223, 43, 241, 82903, 967, 680767],[11, 13],3), [474], 6086077438828972222922718648111376684815615516561690822617711609450191605639890519438984798385883⟩,
    ⟨476, ([5323, 43, 3, 5, 31, 61, 241, 493567, 967, 680767, 7, 127, 223, 1783, 1811527],[11, 13, 5503],5323), [], 593464731019957329011687434538979069609993898435202238156318512596896231330645199416394545473585905929830935844804940121035079066325416473000401516233391507966572170032803037563699399135926445505160530901573972297764968009884758746422088095228⟩,
    ⟨477, ([3, 5, 31, 61, 241, 493567, 967, 680767, 7, 127, 223, 1783, 1811527],[11, 13, 5503],3), [476], 22201811388025083089561540450105303805573212313245100953995932585394918969181199746779⟩,
    ⟨478, ([5503, 5323, 43, 3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],5503), [], 9361939012425498343105078991117439301054332512684517690587762793320342571561550988627800991363984279567279872154266095863650043366401059205842120862222043⟩,
    ⟨479, ([3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],3), [478], 39227205286815803749966013590065827812481364277723777835514008016140561786076055901664448099855185012556722428124324100994923773137816463677278914598631720667⟩]

def group60 : List WorkCell :=
  [⟨480, ([5323, 43, 3, 5, 31, 61, 967, 680767, 241, 933151, 7, 127, 223, 1783, 1811527],[11, 13, 5503],5323), [], 593464731019957329011687434538979069609993898435202238156318512596896231330645199416394545473585905929830935844804940121035079066325416473000401516233391507966572170032803037563699399135926445505160530901573972297764968009884758746422088095228⟩,
    ⟨481, ([3, 5, 31, 61, 967, 680767, 241, 933151, 7, 127, 223, 1783, 1811527],[11, 13, 5503],3), [480], 22201811388025083089561540450105303805573212313245100953995932585394918969181199746779⟩,
    ⟨482, ([5503, 5323, 43, 3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],5503), [], 9361939012425498343105078991117439301054332512684517690587762793320342571561550988627800991363984279567279872154266095863650043366401059205842120862222043⟩,
    ⟨483, ([3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],3), [482], 39227205286815803749966013590065827812481364277723777835514008016140561786076055901664448099855185012556722428124324100994923773137816463677278914598631720667⟩,
    ⟨484, ([5323, 43, 3, 5, 31, 61, 967, 680767, 241, 1283083, 7, 127, 223, 1783, 1811527],[11, 13, 5503],5323), [], 593464731019957329011687434538979069609993898435202238156318512596896231330645199416394545473585905929830935844804940121035079066325416473000401516233391507966572170032803037563699399135926445505160530901573972297764968009884758746422088095228⟩,
    ⟨485, ([3, 5, 31, 61, 967, 680767, 241, 1283083, 7, 127, 223, 1783, 1811527],[11, 13, 5503],3), [484], 22201811388025083089561540450105303805573212313245100953995932585394918969181199746779⟩,
    ⟨486, ([5503, 5323, 43, 3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],5503), [], 9361939012425498343105078991117439301054332512684517690587762793320342571561550988627800991363984279567279872154266095863650043366401059205842120862222043⟩,
    ⟨487, ([3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],3), [486], 39227205286815803749966013590065827812481364277723777835514008016140561786076055901664448099855185012556722428124324100994923773137816463677278914598631720667⟩]

def group61 : List WorkCell :=
  [⟨488, ([5323, 43, 3, 5, 7, 31, 61, 127, 223, 241, 493567, 967, 680767],[11, 13, 1783],5323), [], 544936572822746361961095395347265209948022972331550418251819571909790178414216792992525925428696991219569032430407018440332303560097314029504148⟩,
    ⟨489, ([3, 5, 7, 31, 61, 127, 223, 241, 493567, 967, 680767],[11, 13, 1783],3), [488], 4355094255421075444808619480513309387823188953073209146931436599824360883303439877762407847151598756490896381854398651445785491868410231310043⟩,
    ⟨490, ([5323, 43, 3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 933151],[11, 13, 1783],5323), [], 544936572822746361961095395347265209948022972331550418251819571909790178414216792992525925428696991219569032430407018440332303560097314029504148⟩,
    ⟨491, ([3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 933151],[11, 13, 1783],3), [490], 4355094255421075444808619480513309387823188953073209146931436599824360883303439877762407847151598756490896381854398651445785491868410231310043⟩,
    ⟨492, ([3, 5, 31, 61, 127, 2704591, 7, 223, 241, 9458767, 967, 5323, 41178727],[11, 13],3), [], 661665490980088490053707081266247682476083237780937183941387155666630647531227⟩,
    ⟨493, ([5323, 43, 3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 1283083],[11, 13, 1783],5323), [], 544936572822746361961095395347265209948022972331550418251819571909790178414216792992525925428696991219569032430407018440332303560097314029504148⟩,
    ⟨494, ([3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 1283083],[11, 13, 1783],3), [493], 4355094255421075444808619480513309387823188953073209146931436599824360883303439877762407847151598756490896381854398651445785491868410231310043⟩,
    ⟨495, ([1783, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 967, 7457503],[11, 13, 5323],1783), [], 4680969517309572044808319451957662106546492471596133375175435509450168257636582079980405743902933423103840476268142637313209542474962732522193775276607779⟩]

def group62 : List WorkCell :=
  [⟨496, ([3, 5, 7, 31, 61, 223, 127, 676147, 241, 967, 7457503],[11, 13, 5323],3), [495], 68048347740954301849012931957566570461283426641738987305536501926581585940902295004374790082550188959808605820734841508482869196610956674779⟩,
    ⟨497, ([1783, 43, 3, 5, 7, 31, 61, 223, 967, 680767, 127, 241, 979423],[11, 13, 5323],1783), [], 4680969517309572044808319451957662106546492471596133375175435509450168257636582079980405743902933423103840476268142637313209542474962732522193775276607779⟩,
    ⟨498, ([3, 5, 7, 31, 61, 223, 967, 680767, 127, 241, 979423],[11, 13, 5323],3), [497], 68048347740954301849012931957566570461283426641738987305536501926581585940902295004374790082550188959808605820734841508482869196610956674779⟩,
    ⟨499, ([1783, 43, 3, 5, 7, 31, 61, 223, 127, 2704591, 241, 967, 7457503],[11, 13, 5323],1783), [], 4680969517309572044808319451957662106546492471596133375175435509450168257636582079980405743902933423103840476268142637313209542474962732522193775276607779⟩,
    ⟨500, ([3, 5, 7, 31, 61, 223, 127, 2704591, 241, 967, 7457503],[11, 13, 5323],3), [499], 68048347740954301849012931957566570461283426641738987305536501926581585940902295004374790082550188959808605820734841508482869196610956674779⟩,
    ⟨501, ([1783, 3, 5, 7, 31, 61, 223, 43, 127, 240283, 241, 493567, 967, 680767],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨502, ([3, 5, 7, 31, 61, 223, 43, 127, 240283, 241, 493567, 967, 680767],[11, 13],3), [501], 6086077438828972222922718648111376684815615516561690822617711609450191605639890519438984798385883⟩,
    ⟨503, ([1783, 3, 5, 7, 31, 61, 223, 43, 127, 240283, 967, 680767, 241, 933151],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩]

def group63 : List WorkCell :=
  [⟨504, ([3, 5, 7, 31, 61, 223, 43, 127, 240283, 967, 680767, 241, 933151],[11, 13],3), [503], 6086077438828972222922718648111376684815615516561690822617711609450191605639890519438984798385883⟩,
    ⟨505, ([1783, 3, 5, 7, 31, 61, 223, 43, 127, 240283, 967, 680767, 241, 1283083],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨506, ([3, 5, 7, 31, 61, 223, 43, 127, 240283, 967, 680767, 241, 1283083],[11, 13],3), [505], 6086077438828972222922718648111376684815615516561690822617711609450191605639890519438984798385883⟩,
    ⟨507, ([1783, 3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 43, 127, 699007],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨508, ([3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 43, 127, 699007],[11, 13],3), [507], 6086077438828972222922718648111376684815615516561690822617711609450191605639890519438984798385883⟩,
    ⟨509, ([1783, 3, 5, 7, 31, 61, 223, 967, 680767, 43, 127, 699007, 241, 933151],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨510, ([3, 5, 7, 31, 61, 223, 967, 680767, 43, 127, 699007, 241, 933151],[11, 13],3), [509], 6086077438828972222922718648111376684815615516561690822617711609450191605639890519438984798385883⟩,
    ⟨511, ([1783, 3, 5, 7, 31, 61, 223, 967, 680767, 43, 127, 699007, 241, 1283083],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩]

def group64 : List WorkCell :=
  [⟨512, ([3, 5, 7, 31, 61, 223, 967, 680767, 43, 127, 699007, 241, 1283083],[11, 13],3), [511], 6086077438828972222922718648111376684815615516561690822617711609450191605639890519438984798385883⟩,
    ⟨513, ([1783, 3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 43, 127, 5286247],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨514, ([3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 43, 127, 5286247],[11, 13],3), [513], 6086077438828972222922718648111376684815615516561690822617711609450191605639890519438984798385883⟩,
    ⟨515, ([3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5286247, 967, 5323, 41178727],[11, 13],3), [], 168018250918983485438589018461093325718125004248323631565913853575719375431468067205087176269756365195413357268596156999286899804586302174988184532856628723794223937243⟩,
    ⟨516, ([3, 5, 31, 61, 43, 241, 82903, 7, 127, 223, 1783, 1811527, 967, 5323, 41178727],[11, 13],3), [], 322052959810899723648756169523320464905651101958717403629221925577055678609115⟩,
    ⟨517, ([1783, 3, 5, 7, 31, 61, 127, 223, 241, 493567, 43, 967, 1829563],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨518, ([3, 5, 7, 31, 61, 127, 223, 241, 493567, 43, 967, 1829563],[11, 13],3), [517], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨519, ([1783, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 933151, 43, 967, 1829563],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩]

def group65 : List WorkCell :=
  [⟨520, ([3, 5, 7, 31, 61, 223, 127, 676147, 241, 933151, 43, 967, 1829563],[11, 13],3), [519], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨521, ([1783, 3, 5, 7, 31, 61, 127, 223, 967, 680767, 43, 241, 1326463],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨522, ([3, 5, 7, 31, 61, 127, 223, 967, 680767, 43, 241, 1326463],[11, 13],3), [521], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨523, ([1783, 3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 43, 241, 7295551],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨524, ([3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 43, 241, 7295551],[11, 13],3), [523], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨525, ([1783, 3, 5, 7, 31, 61, 127, 223, 241, 933151, 43, 967, 1829563],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨526, ([3, 5, 7, 31, 61, 127, 223, 241, 933151, 43, 967, 1829563],[11, 13],3), [525], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨527, ([1783, 3, 5, 7, 31, 61, 223, 967, 680767, 127, 2704591, 43, 241, 7295551],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩]

def group66 : List WorkCell :=
  [⟨528, ([3, 5, 7, 31, 61, 223, 967, 680767, 127, 2704591, 43, 241, 7295551],[11, 13],3), [527], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨529, ([1783, 3, 5, 7, 31, 61, 223, 967, 680767, 241, 933151, 43, 127, 5286247],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨530, ([3, 5, 7, 31, 61, 223, 967, 680767, 241, 933151, 43, 127, 5286247],[11, 13],3), [529], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨531, ([1783, 3, 5, 7, 31, 61, 223, 967, 680767, 241, 1283083, 43, 127, 5286247],[11, 13],1783), [], 57310964486251965417350690268852599969146055588698950421437308505303171603936058079337667983430866651287950056498662260592867907016914911433183049837786073698135965198431408415802963219905227895776042585443⟩,
    ⟨532, ([3, 5, 7, 31, 61, 223, 967, 680767, 241, 1283083, 43, 127, 5286247],[11, 13],3), [531], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨533, ([5323, 43, 3, 5, 7, 31, 61, 223, 127, 676147, 241, 967, 7457503],[11, 13, 1783],5323), [], 495616925782265754798467956888732123712308596788217212061472419249701284926745091351893743011859687848952690212640009911207065748844⟩,
    ⟨534, ([3, 5, 7, 31, 61, 223, 127, 676147, 241, 967, 7457503],[11, 13, 1783],3), [533], 68048347740954301849012931957566570461283426641738987305536501926581585940902295004374790082550188959808605820734841508482509346246394889947⟩,
    ⟨535, ([5323, 43, 3, 5, 7, 31, 61, 223, 967, 680767, 127, 241, 979423],[11, 13, 1783],5323), [], 495616925782265754798467956888732123712308596788217212061472419249701284926745091351893743011859687848952690212640009911207065748844⟩]

def group67 : List WorkCell :=
  [⟨536, ([3, 5, 7, 31, 61, 223, 967, 680767, 127, 241, 979423],[11, 13, 1783],3), [535], 68048347740954301849012931957566570461283426641738987305536501926581585940902295004374790082550188959808605820734841508482509346246394889947⟩,
    ⟨537, ([5323, 43, 3, 5, 7, 31, 61, 223, 127, 2704591, 241, 967, 7457503],[11, 13, 1783],5323), [], 495616925782265754798467956888732123712308596788217212061472419249701284926745091351893743011859687848952690212640009911207065748844⟩,
    ⟨538, ([3, 5, 7, 31, 61, 223, 127, 2704591, 241, 967, 7457503],[11, 13, 1783],3), [537], 68048347740954301849012931957566570461283426641738987305536501926581585940902295004374790082550188959808605820734841508482509346246394889947⟩,
    ⟨539, ([1783, 3, 5, 7, 31, 61, 127, 223, 241, 1283083, 43, 967, 1829563],[11, 13],1783), [], 416992148429940901531886558724019231707360389925672779548122433687635348006363866533747304424746342861385088177849879755035438298002630181398212635497230174498155212363098861013998186772678870051⟩,
    ⟨540, ([3, 5, 7, 31, 61, 127, 223, 241, 1283083, 43, 967, 1829563],[11, 13],3), [539], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨541, ([3, 5, 31, 61, 43, 127, 5286247, 7, 223, 241, 9458767, 967, 8191, 15841393],[11, 13],3), [], 421495689900465174235⟩,
    ⟨542, ([1783, 3, 5, 7, 31, 61, 223, 43, 127, 240283, 241, 967, 7457503],[11, 13],1783), [], 52124018553742612691485819840502403963420048740709097443515304210954418500795483316718413053093292857673136022231234969379429787250328772674776579437153739260287896059106390776040744640745866083⟩,
    ⟨543, ([3, 5, 7, 31, 61, 223, 43, 127, 240283, 241, 967, 7457503],[11, 13],3), [542], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩]

def group68 : List WorkCell :=
  [⟨544, ([5323, 43, 3, 5, 31, 61, 7, 127, 223, 1783, 1811527, 241, 967, 7457503],[11, 13, 5503],5323), [], 457369560619043126195876273378695700474387271042291353755469679684304373451200270424403345562559367223533309028129384604476281804325581334533583716164432690940053562157877968641478749296434082507831001011044⟩,
    ⟨545, ([3, 5, 31, 61, 7, 127, 223, 1783, 1811527, 241, 967, 7457503],[11, 13, 5503],3), [544], 22201811388025083089561540450105303805573212313245100953995932585394918969181199746779⟩,
    ⟨546, ([1783, 3, 5, 7, 31, 61, 223, 43, 127, 699007, 241, 967, 7457503],[11, 13],1783), [], 160619533047118015745105786509033778146179803862659684511385800248447781359696051397880328203324125650234731470998335875001096857296902796613188008243341631711331⟩,
    ⟨547, ([3, 5, 7, 31, 61, 223, 43, 127, 699007, 241, 967, 7457503],[11, 13],3), [546], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨548, ([1783, 3, 5, 7, 31, 61, 223, 127, 241, 979423, 43, 967, 1829563],[11, 13],1783), [], 160619533047118015745105786509033778146179803862659684511385800248447781359696051397880328203324125650234731470998335875001096857296902796613188008243341631711331⟩,
    ⟨549, ([3, 5, 7, 31, 61, 223, 127, 241, 979423, 43, 967, 1829563],[11, 13],3), [548], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩,
    ⟨550, ([1783, 3, 5, 7, 31, 61, 223, 43, 127, 5286247, 241, 967, 7457503],[11, 13],1783), [], 19147340422525169342172835649136755245468593104202709735797143012100193662607199120268860841193690973548261102556983932852875780453721710855762156960899747⟩,
    ⟨551, ([3, 5, 7, 31, 61, 223, 43, 127, 5286247, 241, 967, 7457503],[11, 13],3), [550], 760759679853610224422414352507200873373940363386669293763245532622872988705004380616810933630683⟩]

def group69 : List WorkCell :=
  [⟨552, ([43, 3, 5, 7, 31, 61, 127, 223, 241, 493567, 967, 680767],[11, 13, 8191],43), [], 128687176553987595591961212630380917932677259400883695778993704638677914311398253504167454586105203732725254360784881828333716727216781273949417679814548213899584504627569747821320828701596884137656511368208492251361136490203⟩,
    ⟨553, ([3, 5, 7, 31, 61, 127, 223, 241, 493567, 967, 680767],[11, 13, 8191],3), [552], 25131598595803⟩,
    ⟨554, ([43, 3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 933151],[11, 13, 8191],43), [], 128687176553987595591961212630380917932677259400883695778993704638677914311398253504167454586105203732725254360784881828333716727216781273949417679814548213899584504627569747821320828701596884137656511368208492251361136490203⟩,
    ⟨555, ([3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 933151],[11, 13, 8191],3), [554], 25131598595803⟩,
    ⟨556, ([43, 3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 1283083],[11, 13, 8191],43), [], 128687176553987595591961212630380917932677259400883695778993704638677914311398253504167454586105203732725254360784881828333716727216781273949417679814548213899584504627569747821320828701596884137656511368208492251361136490203⟩,
    ⟨557, ([3, 5, 7, 31, 61, 223, 127, 676147, 967, 680767, 241, 1283083],[11, 13, 8191],3), [556], 25131598595803⟩,
    ⟨558, ([43, 3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 933151],[11, 13, 8191],43), [], 128687176553987595591961212630380917932677259400883695778993704638677914311398253504167454586105203732725254360784881828333716727216781273949417679814548213899584504627569747821320828701596884137656511368208492251361136490203⟩,
    ⟨559, ([3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 933151],[11, 13, 8191],3), [558], 25131598595803⟩]

def group70 : List WorkCell :=
  [⟨560, ([43, 3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 1283083],[11, 13, 8191],43), [], 128687176553987595591961212630380917932677259400883695778993704638677914311398253504167454586105203732725254360784881828333716727216781273949417679814548213899584504627569747821320828701596884137656511368208492251361136490203⟩,
    ⟨561, ([3, 5, 7, 31, 61, 127, 223, 967, 680767, 241, 1283083],[11, 13, 8191],3), [560], 25131598595803⟩,
    ⟨562, ([43, 3, 5, 7, 31, 61, 223, 967, 680767, 127, 241, 979423],[11, 13, 8191],43), [], 251342141705041480114618927488836659468791383746948108350419372804655601632866226339040891215733993645545431740312329887915255589886859643768554172506960691830335972575737293365667425391723661265946840879696473613894039259⟩,
    ⟨563, ([3, 5, 7, 31, 61, 223, 967, 680767, 127, 241, 979423],[11, 13, 8191],3), [562], 25131598595803⟩,
    ⟨564, ([3, 5, 7, 31, 61, 127, 223, 241, 967, 7457503],[11, 13, 8191],3), [], 30057755867280977078923020343957793226181991701845521735317299703285941629021636383854952908893293879068789895593247698663402259026843354737095527573010967847690183543231914740786449303548402681859369123095168731⟩,
    ⟨565, ([3, 5, 7, 31, 61, 223, 127, 2704591, 241, 967, 7457503],[11, 13, 8191],3), [], 30057755867280977078923020343957793226181991701845521735317299703285941629021636383854952908893293879068789895593247698663402259026843354737095527573010967847690183543231914740786449303548402681859369123095168731⟩,
    ⟨566, ([3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 240283, 967, 5323, 41178727],[11, 13],3), [], 1344146007351867883508712147688746605745000033986589052527310828605755003451744537640697410158050921563306858298892276960584719553647875272571540534373580699107786077915⟩,
    ⟨567, ([3, 5, 7, 31, 61, 223, 241, 933151, 43, 127, 5286247, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩]

def group71 : List WorkCell :=
  [⟨568, ([3, 5, 7, 31, 61, 223, 43, 127, 240283, 241, 1283083, 967, 5323, 41178727],[11, 13],3), [], 21002281364872935679823627307636665714765625531040453945739231696964921928933508400635897033719545649426669658574519624908729148913344222964085729693996461752518031067⟩,
    ⟨569, ([3, 5, 7, 31, 61, 127, 223, 43, 241, 82903, 967, 5323, 41178727],[11, 13],3), [], 21002281364872935679823627307636665714765625531040453945739231696964921928933508400635897033719545649426669658574519624908729148913344222964085729693996461752518031067⟩,
    ⟨570, ([3, 5, 7, 31, 61, 223, 241, 493567, 43, 127, 699007, 967, 5323, 41178727],[11, 13],3), [], 21002281364872935679823627307636665714765625531040453945739231696964921928933508400635897033719545649426669658574519624908729148913344222964085729693996461752518031067⟩,
    ⟨571, ([3, 5, 7, 31, 61, 127, 223, 241, 493567, 967, 5323, 41178727],[11, 13, 1783],3), [], 18704987689653085765018388455505154258591677874959762687234607002514373252309560320988154717313909993117813528312908536120279419593888054792550256920283⟩,
    ⟨572, ([3, 5, 7, 31, 61, 223, 127, 676147, 241, 933151, 967, 5323, 41178727],[11, 13, 1783],3), [], 18704987689653085765018388455505154258591677874959762687234607002514373252309560320988154717313909993117813528312908536120279419593888054792550256920283⟩,
    ⟨573, ([3, 5, 7, 31, 61, 223, 127, 676147, 241, 1283083, 967, 5323, 41178727],[11, 13, 1783],3), [], 18704987689653085765018388455505154258591677874959762687234607002514373252309560320988154717313909993117813528312908536120279419593888054792550256920283⟩,
    ⟨574, ([3, 5, 7, 31, 61, 223, 127, 241, 979423, 967, 5323, 41178727],[11, 13, 1783],3), [], 18704987689653085765018388455505154258591677874959762687234607002514373252309560320988154717313909993117813528312908536120279419593888054792550256920283⟩,
    ⟨575, ([3, 5, 7, 31, 61, 127, 223, 241, 933151, 967, 5323, 41178727],[11, 13, 1783],3), [], 18704987689653085765018388455505154258591677874959762687234607002514373252309560320988154717313909993117813528312908536120279419593888054792550256920283⟩]

def group72 : List WorkCell :=
  [⟨576, ([3, 5, 7, 31, 61, 127, 223, 241, 1283083, 967, 5323, 41178727],[11, 13, 1783],3), [], 18704987689653085765018388455505154258591677874959762687234607002514373252309560320988154717313909993117813528312908536120279419593888054792550256920283⟩,
    ⟨577, ([3, 5, 31, 61, 241, 58321, 7, 127, 223, 1783, 1811527, 43, 967, 1829563],[11, 13],3), [], 80334248855182319465483775839403225356062231728821511322069591434851745914936701397218409577386226065823213915673304316806486000248835340282405855672286650939099⟩,
    ⟨578, ([3, 5, 31, 61, 127, 241, 58321, 7, 223, 967, 1725127],[11, 13],3), [], 17012086935238575956281665256233414600799801996281499629509516084102793768579823604003662779282428331977506352851702657408430509609972844251⟩,
    ⟨579, ([3, 5, 31, 61, 127, 7, 223, 241, 429943, 967, 680767],[11, 13],3), [], 17012086935238575956281665256233414600799801996281499629509516084102793768579823604003662779282428331977506352851702657408430509609972844251⟩,
    ⟨580, ([3, 5, 31, 61, 43, 241, 82903, 967, 680767, 7, 127, 223, 1783, 1811527],[11, 13],3), [], 612901678887804561351652342524743845795152524786541071487957698324979750937932597329852367991533096815667830777536806605878483933215121863872069207300355803⟩,
    ⟨581, ([3, 5, 31, 61, 127, 241, 493567, 7, 223, 967, 1725127],[11, 13],3), [], 2126510866904821994535203732854263228341371129410294906629859598126109856574860013566700098308967078203281248878847765724076510377271183067⟩,
    ⟨582, ([3, 5, 31, 61, 127, 676147, 241, 933151, 7, 223, 967, 1725127],[11, 13],3), [], 2126510866904821994535203732854263228341371129410294906629859598126109856574860013566700098308967078203281248878847765724076510377271183067⟩,
    ⟨583, ([3, 5, 31, 61, 127, 676147, 241, 1283083, 7, 223, 967, 1725127],[11, 13],3), [], 2126510866904821994535203732854263228341371129410294906629859598126109856574860013566700098308967078203281248878847765724076510377271183067⟩]

def group73 : List WorkCell :=
  [⟨584, ([3, 5, 31, 61, 127, 676147, 967, 680767, 7, 223, 241, 9458767],[11, 13],3), [], 2126510866904821994535203732854263228341371129410294906629859598126109856574860013566700098308967078203281248878847765724076510377271183067⟩,
    ⟨585, ([3, 5, 31, 61, 241, 493567, 967, 680767, 7, 127, 223, 1783, 1811527],[11, 13, 5323],3), [], 4355094649765625645970799164843800661070347618703254210545525535688423800368851932144719060566759709196886039217900070277562652213582291715803⟩,
    ⟨586, ([3, 5, 31, 61, 241, 493567, 7, 127, 223, 1783, 1811527, 43, 967, 1829563],[11, 13],3), [], 76612709860975570168956542815592980724394065598317633935994712290622468867241574666231545998941637101958478847192100793945024164806203905356574133645588187⟩,
    ⟨587, ([3, 5, 31, 61, 967, 680767, 241, 933151, 7, 127, 223, 1783, 1811527],[11, 13, 5323],3), [], 4355094649765625645970799164843800661070347618703254210545525535688423800368851932144719060566759709196886039217900070277562652213582291715803⟩,
    ⟨588, ([3, 5, 31, 61, 967, 680767, 241, 1283083, 7, 127, 223, 1783, 1811527],[11, 13, 5323],3), [], 4355094649765625645970799164843800661070347618703254210545525535688423800368851932144719060566759709196886039217900070277562652213582291715803⟩,
    ⟨589, ([3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 5286247, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨590, ([3, 5, 31, 61, 7, 127, 223, 1783, 1811527, 241, 967, 7457503],[11, 13, 5323],3), [], 4355094649765625645970799164843800661070347618703254210545525535688423800368851932144719060566759709196886039217900070277562652213582291715803⟩,
    ⟨591, ([3, 5, 31, 61, 127, 241, 933151, 7, 223, 967, 1725127],[11, 13],3), [], 2126510866904821994535203732854263228341371129410294906629859598126109856574860013566700098308967078203281248878847765724076510377271183067⟩]

def group74 : List WorkCell :=
  [⟨592, ([3, 5, 31, 61, 127, 241, 1283083, 7, 223, 967, 1725127],[11, 13],3), [], 2126510866904821994535203732854263228341371129410294906629859598126109856574860013566700098308967078203281248878847765724076510377271183067⟩,
    ⟨593, ([3, 5, 31, 61, 967, 680767, 127, 2704591, 7, 223, 241, 9458767],[11, 13],3), [], 2126510866904821994535203732854263228341371129410294906629859598126109856574860013566700098308967078203281248878847765724076510377271183067⟩,
    ⟨594, ([3, 5, 7, 31, 61, 223, 127, 676147, 43, 241, 1326463, 967, 5323, 41178727],[11, 13],3), [], 1111851517722024516357372131046691707033488820413858946354092210226364979717095067498443233350791486520072441239416495974336256568007168552187611⟩,
    ⟨595, ([3, 5, 7, 31, 61, 223, 43, 127, 699007, 241, 933151, 967, 5323, 41178727],[11, 13],3), [], 1111851517722024516357372131046691707033488820413858946354092210226364979717095067498443233350791486520072441239416495974336256568007168552187611⟩,
    ⟨596, ([3, 5, 7, 31, 61, 223, 43, 127, 699007, 241, 1283083, 967, 5323, 41178727],[11, 13],3), [], 1111851517722024516357372131046691707033488820413858946354092210226364979717095067498443233350791486520072441239416495974336256568007168552187611⟩,
    ⟨597, ([3, 5, 31, 61, 127, 241, 979423, 7, 223, 967, 1725127],[11, 13],3), [], 265813858363102741597451998465248351974614054057252632231758184258317383780967182695934944047902753992155218350927183971956296070816843483⟩,
    ⟨598, ([3, 5, 7, 31, 61, 127, 223, 43, 241, 1326463, 967, 5323, 41178727],[11, 13],3), [], 1111851517722024516357372131046691707033488820413858946354092210226364979717095067498443233350791486520072441239416495974336256568007168552187611⟩,
    ⟨599, ([3, 5, 7, 31, 61, 223, 241, 493567, 43, 127, 5286247, 967, 5323, 41178727],[11, 13],3), [], 1111851517722024516357372131046691707033488820413858946354092210226364979717095067498443233350791486520072441239416495974336256568007168552187611⟩]

def group75 : List WorkCell :=
  [⟨600, ([3, 5, 7, 31, 61, 223, 241, 933151, 43, 127, 5286247, 967, 5323, 41178727],[11, 13],3), [], 1111851517722024516357372131046691707033488820413858946354092210226364979717095067498443233350791486520072441239416495974336256568007168552187611⟩,
    ⟨601, ([3, 5, 7, 31, 61, 223, 241, 1283083, 43, 127, 5286247, 967, 5323, 41178727],[11, 13],3), [], 1111851517722024516357372131046691707033488820413858946354092210226364979717095067498443233350791486520072441239416495974336256568007168552187611⟩,
    ⟨602, ([3, 5, 7, 31, 61, 127, 223, 43, 241, 7295551, 967, 5323, 41178727],[11, 13],3), [], 138981439715253064544671516380836463379186102551732368294261526278295622464636883437305404168848935815009023365140735151105704370694576925423323⟩,
    ⟨603, ([3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 43, 127, 5503, 1397761],[11, 13, 5323],3), [], 138981439715253064544671516380836463379186102551732368294261526278295622464636883437305404168848935815009023365140735151105704370694576925423323⟩,
    ⟨604, ([3, 5, 7, 31, 61, 223, 967, 680767, 241, 933151, 43, 127, 5503, 1397761],[11, 13, 5323],3), [], 138981439715253064544671516380836463379186102551732368294261526278295622464636883437305404168848935815009023365140735151105704370694576925423323⟩,
    ⟨605, ([3, 5, 7, 31, 61, 223, 967, 680767, 241, 1283083, 43, 127, 5503, 1397761],[11, 13, 5323],3), [], 138981439715253064544671516380836463379186102551732368294261526278295622464636883437305404168848935815009023365140735151105704370694576925423323⟩,
    ⟨606, ([3, 5, 7, 31, 61, 223, 43, 127, 5503, 1397761, 241, 967, 7457503],[11, 13, 5323],3), [], 138981439715253064544671516380836463379186102551732368294261526278295622464636883437305404168848935815009023365140735151105704370694576925423323⟩,
    ⟨607, ([3, 5, 7, 31, 61, 223, 127, 2704591, 43, 241, 7295551, 967, 5323, 41178727],[11, 13],3), [], 138981439715253064544671516380836463379186102551732368294261526278295622464636883437305404168848935815009023365140735151105704370694576925423323⟩]

def group76 : List WorkCell :=
  [⟨608, ([3, 5, 7, 31, 61, 127, 223, 241, 493567, 967, 5323, 41178727],[11, 13, 8191],3), [], 3960935212780564838733713279810130240784692853139547139107832488147736333667170534396508762569888174047826937991412564023016867547⟩,
    ⟨609, ([3, 5, 7, 31, 61, 127, 223, 241, 933151, 967, 5323, 41178727],[11, 13, 8191],3), [], 495116901597570604841714159976266280098086606642443392388479061018467041708396316799563595289446235429132774307274597042055366363⟩,
    ⟨610, ([3, 5, 7, 31, 61, 127, 223, 241, 1283083, 967, 5323, 41178727],[11, 13, 8191],3), [], 495116901597570604841714159976266280098086606642443392388479061018467041708396316799563595289446235429132774307274597042055366363⟩,
    ⟨611, ([3, 5, 7, 31, 61, 223, 127, 241, 979423, 967, 5323, 41178727],[11, 13, 8191],3), [], 472180272672243695108141097999826698396765333788340942753295002957369718994273598712262124836551818302263594374309447419611⟩,
    ⟨612, ([3, 5, 31, 61, 241, 933151, 7, 127, 223, 1783, 1811527, 43, 967, 1829563],[11, 13],3), [], 4055843089417545974362853166390815748190147112834061975648103498378642268236068164235664999896694093971256087509118572040584969434843⟩,
    ⟨613, ([3, 5, 31, 61, 7, 223, 241, 429943, 43, 127, 699007, 967, 8191, 15841393],[11, 13],3), [], 421495689900465174235⟩,
    ⟨614, ([3, 5, 31, 61, 241, 1283083, 7, 127, 223, 1783, 1811527, 43, 967, 1829563],[11, 13],3), [], 4055843089417545974362853166390815748190147112834061975648103498378642268236068164235664999896694093971256087509118572040584969434843⟩,
    ⟨615, ([3, 5, 31, 61, 967, 680767, 43, 241, 1326463, 7, 127, 223, 1783, 1811527],[11, 13],3), [], 4055843089417545974362853166390815748190147112834061975648103498378642268236068164235664999896694093971256087509118572040584969434843⟩]

def group77 : List WorkCell :=
  [⟨616, ([3, 5, 31, 61, 967, 680767, 7, 127, 223, 1783, 1811527, 43, 241, 7295551],[11, 13],3), [], 4055843089417545974362853166390815748190147112834061975648103498378642268236068164235664999896694093971256087509118572040584969434843⟩,
    ⟨617, ([3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 43, 127, 5503, 1397761],[11, 13, 8191],3), [], 235443716991329843763794770922844857197384687513264996081546742007280928841302008553888691531260114430349912293864517777115⟩,
    ⟨618, ([3, 5, 7, 31, 61, 223, 967, 680767, 241, 933151, 43, 127, 5503, 1397761],[11, 13, 8191],3), [], 235443716991329843763794770922844857197384687513264996081546742007280928841302008553888691531260114430349912293864517777115⟩,
    ⟨619, ([3, 5, 7, 31, 61, 223, 967, 680767, 241, 1283083, 43, 127, 5503, 1397761],[11, 13, 8191],3), [], 235443716991329843763794770922844857197384687513264996081546742007280928841302008553888691531260114430349912293864517777115⟩,
    ⟨620, ([3, 5, 31, 61, 241, 493567, 967, 680767, 7, 127, 223, 1783, 1811527],[11, 13, 8191],3), [], 115278395523825400223655752284773889171387128039068088603343428574524475974091203308761806467814610692155613940055885531⟩,
    ⟨621, ([3, 5, 31, 61, 967, 680767, 241, 933151, 7, 127, 223, 1783, 1811527],[11, 13, 8191],3), [], 115278395523825400223655752284773889171387128039068088603343428574524475974091203308761806467814610692155613940055885531⟩,
    ⟨622, ([3, 5, 31, 61, 967, 680767, 241, 1283083, 7, 127, 223, 1783, 1811527],[11, 13, 8191],3), [], 115278395523825400223655752284773889171387128039068088603343428574524475974091203308761806467814610692155613940055885531⟩,
    ⟨623, ([3, 5, 7, 31, 61, 223, 241, 493567, 967, 680767, 43, 127, 5503, 1397761],[11, 13, 1783],3), [], 3267437945088565758196186421561405728285501991322940468418976786158876729650290450497283372158732743849691⟩]

def group78 : List WorkCell :=
  [⟨624, ([3, 5, 7, 31, 61, 223, 967, 680767, 241, 933151, 43, 127, 5503, 1397761],[11, 13, 1783],3), [], 3267437945088565758196186421561405728285501991322940468418976786158876729650290450497283372158732743849691⟩,
    ⟨625, ([3, 5, 7, 31, 61, 223, 967, 680767, 241, 1283083, 43, 127, 5503, 1397761],[11, 13, 1783],3), [], 3267437945088565758196186421561405728285501991322940468418976786158876729650290450497283372158732743849691⟩,
    ⟨626, ([3, 5, 7, 31, 61, 223, 43, 127, 5503, 1397761, 241, 967, 7457503],[11, 13, 1783],3), [], 3267437945088565758196186421561405728285501991322940468418976786158876729650290450497283372158732743849691⟩,
    ⟨627, ([3, 5, 31, 61, 7, 127, 223, 1783, 1811527, 241, 967, 7457503],[11, 13, 8191],3), [], 799904555952478392597369496710762363237748866155541628961961360765199913567711737061566759221658437339⟩,
    ⟨628, ([3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 240283, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨629, ([3, 5, 7, 31, 61, 223, 43, 127, 240283, 241, 493567, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨630, ([3, 5, 7, 31, 61, 223, 43, 127, 240283, 241, 933151, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨631, ([3, 5, 7, 31, 61, 223, 43, 127, 240283, 241, 1283083, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩]

def group79 : List WorkCell :=
  [⟨632, ([3, 5, 7, 31, 61, 127, 223, 43, 241, 82903, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨633, ([3, 5, 7, 31, 61, 223, 127, 676147, 43, 241, 1326463, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨634, ([3, 5, 7, 31, 61, 223, 127, 676147, 43, 241, 7295551, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨635, ([3, 5, 7, 31, 61, 223, 241, 58321, 43, 127, 699007, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨636, ([3, 5, 7, 31, 61, 223, 241, 493567, 43, 127, 699007, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨637, ([3, 5, 7, 31, 61, 223, 43, 127, 699007, 241, 933151, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨638, ([3, 5, 7, 31, 61, 223, 43, 127, 699007, 241, 1283083, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨639, ([3, 5, 7, 31, 61, 223, 43, 127, 5503, 1397761, 241, 967, 7457503],[11, 13, 8191],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩]

def group80 : List WorkCell :=
  [⟨640, ([3, 5, 7, 31, 61, 127, 223, 43, 241, 1326463, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨641, ([3, 5, 7, 31, 61, 223, 127, 2704591, 43, 241, 7295551, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨642, ([3, 5, 7, 31, 61, 223, 241, 1283083, 43, 127, 5286247, 967, 8191, 15841393],[11, 13],3), [], 204214871568049672268490751551564593699523385695997880447402190363103045435414428808792831245480478226139⟩,
    ⟨643, ([3, 5, 31, 61, 7, 127, 223, 1783, 1811527, 43, 241, 7295551, 967, 5323, 41178727],[11, 13],3), [], 322052959810899723648756169523320464905651101958717403629221925577055678609115⟩,
    ⟨644, ([3, 5, 7, 31, 61, 223, 241, 493567, 43, 127, 5503, 1397761, 967, 5323, 41178727],[11, 13, 8191],3), [], 2406315003583758380569453488686325075264318435006095380995971593947⟩,
    ⟨645, ([3, 5, 7, 31, 61, 223, 241, 933151, 43, 127, 5503, 1397761, 967, 5323, 41178727],[11, 13, 8191],3), [], 2406315003583758380569453488686325075264318435006095380995971593947⟩,
    ⟨646, ([3, 5, 7, 31, 61, 223, 241, 1283083, 43, 127, 5503, 1397761, 967, 5323, 41178727],[11, 13, 8191],3), [], 2406315003583758380569453488686325075264318435006095380995971593947⟩,
    ⟨647, ([3, 5, 7, 31, 61, 223, 241, 493567, 43, 127, 5503, 1397761, 967, 5323, 41178727],[11, 13, 1783],3), [], 146869812230361768093354292687246720524867520950107420819830491⟩]

def group81 : List WorkCell :=
  [⟨648, ([3, 5, 7, 31, 61, 223, 241, 933151, 43, 127, 5503, 1397761, 967, 5323, 41178727],[11, 13, 1783],3), [], 146869812230361768093354292687246720524867520950107420819830491⟩,
    ⟨649, ([3, 5, 7, 31, 61, 223, 241, 1283083, 43, 127, 5503, 1397761, 967, 5323, 41178727],[11, 13, 1783],3), [], 146869812230361768093354292687246720524867520950107420819830491⟩,
    ⟨650, ([3, 5, 31, 61, 127, 7, 223, 241, 429943, 967, 8191, 15841393],[11, 13],3), [], 8967239394936549933741513617608188578870164102077917939419⟩,
    ⟨651, ([3, 5, 31, 61, 127, 676147, 7, 223, 241, 9458767, 967, 8191, 15841393],[11, 13],3), [], 8967239394936549933741513617608188578870164102077917939419⟩,
    ⟨652, ([3, 5, 31, 61, 127, 2704591, 7, 223, 241, 9458767, 967, 8191, 15841393],[11, 13],3), [], 8967239394936549933741513617608188578870164102077917939419⟩,
    ⟨653, ([3, 5, 31, 61, 241, 58321, 43, 127, 5503, 1397761, 7, 223, 967, 1725127],[11, 13],3), [], 133577245417113198502512805594366893917454100969179⟩,
    ⟨654, ([3, 5, 31, 61, 7, 223, 241, 429943, 967, 680767, 43, 127, 5503, 1397761],[11, 13],3), [], 133577245417113198502512805594366893917454100969179⟩,
    ⟨655, ([3, 5, 31, 61, 241, 493567, 43, 127, 5503, 1397761, 7, 223, 967, 1725127],[11, 13],3), [], 133577245417113198502512805594366893917454100969179⟩]

def group82 : List WorkCell :=
  [⟨656, ([3, 5, 31, 61, 241, 933151, 43, 127, 5503, 1397761, 7, 223, 967, 1725127],[11, 13],3), [], 133577245417113198502512805594366893917454100969179⟩,
    ⟨657, ([3, 5, 31, 61, 241, 1283083, 43, 127, 5503, 1397761, 7, 223, 967, 1725127],[11, 13],3), [], 133577245417113198502512805594366893917454100969179⟩,
    ⟨658, ([3, 5, 31, 61, 967, 680767, 43, 127, 5503, 1397761, 7, 223, 241, 9458767],[11, 13],3), [], 133577245417113198502512805594366893917454100969179⟩,
    ⟨659, ([3, 5, 31, 61, 43, 241, 82903, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],3), [], 560431185607126488038155608724256179309404939403779749595⟩,
    ⟨660, ([3, 5, 31, 61, 43, 241, 1326463, 7, 127, 223, 1783, 1811527, 967, 8191, 15841393],[11, 13],3), [], 560431185607126488038155608724256179309404939403779749595⟩,
    ⟨661, ([3, 5, 31, 61, 7, 127, 223, 1783, 1811527, 43, 241, 7295551, 967, 8191, 15841393],[11, 13],3), [], 560431185607126488038155608724256179309404939403779749595⟩,
    ⟨662, ([3, 5, 31, 61, 241, 58321, 43, 127, 240283, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨663, ([3, 5, 31, 61, 43, 127, 240283, 7, 223, 241, 429943, 967, 680767],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩]

def group83 : List WorkCell :=
  [⟨664, ([3, 5, 31, 61, 43, 127, 240283, 241, 493567, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨665, ([3, 5, 31, 61, 43, 127, 240283, 241, 933151, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨666, ([3, 5, 31, 61, 43, 127, 240283, 241, 1283083, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨667, ([3, 5, 31, 61, 43, 127, 240283, 967, 680767, 7, 223, 241, 9458767],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨668, ([3, 5, 31, 61, 127, 43, 241, 82903, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨669, ([3, 5, 31, 61, 127, 7, 223, 241, 429943, 43, 967, 1829563],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨670, ([3, 5, 31, 61, 127, 676147, 43, 241, 1326463, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨671, ([3, 5, 31, 61, 127, 676147, 7, 223, 967, 1725127, 43, 241, 7295551],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩]

def group84 : List WorkCell :=
  [⟨672, ([3, 5, 31, 61, 127, 676147, 43, 967, 1829563, 7, 223, 241, 9458767],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨673, ([3, 5, 31, 61, 241, 58321, 43, 127, 699007, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨674, ([3, 5, 31, 61, 7, 223, 241, 429943, 967, 680767, 43, 127, 699007],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨675, ([3, 5, 31, 61, 241, 493567, 43, 127, 699007, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨676, ([3, 5, 31, 61, 43, 127, 699007, 241, 933151, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨677, ([3, 5, 31, 61, 43, 127, 699007, 241, 1283083, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨678, ([3, 5, 31, 61, 967, 680767, 43, 127, 699007, 7, 223, 241, 9458767],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨679, ([3, 5, 31, 61, 127, 43, 241, 1326463, 7, 223, 967, 1725127],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩]

def group85 : List WorkCell :=
  [⟨680, ([3, 5, 31, 61, 7, 223, 967, 1725127, 127, 2704591, 43, 241, 7295551],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨681, ([3, 5, 31, 61, 43, 967, 1829563, 127, 2704591, 7, 223, 241, 9458767],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨682, ([3, 5, 31, 61, 241, 58321, 7, 223, 967, 1725127, 43, 127, 5286247],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨683, ([3, 5, 31, 61, 7, 223, 241, 429943, 967, 680767, 43, 127, 5286247],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨684, ([3, 5, 31, 61, 241, 493567, 7, 223, 967, 1725127, 43, 127, 5286247],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨685, ([3, 5, 31, 61, 241, 933151, 7, 223, 967, 1725127, 43, 127, 5286247],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨686, ([3, 5, 31, 61, 241, 1283083, 7, 223, 967, 1725127, 43, 127, 5286247],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩,
    ⟨687, ([3, 5, 31, 61, 967, 680767, 43, 127, 5286247, 7, 223, 241, 9458767],[11, 13],3), [], 2087134411239505779962111038080026100697207256795⟩]

def group86 : List WorkCell :=
  [⟨688, ([3, 5, 31, 61, 7, 223, 241, 429943, 43, 127, 5503, 1397761, 967, 5323, 41178727],[11, 13],3), [], 28294561031700367236429362907⟩,
    ⟨689, ([3, 5, 31, 61, 43, 127, 5503, 1397761, 7, 223, 241, 9458767, 967, 5323, 41178727],[11, 13],3), [], 28294561031700367236429362907⟩,
    ⟨690, ([3, 5, 31, 61, 43, 127, 240283, 7, 223, 241, 429943, 967, 5323, 41178727],[11, 13],3), [], 3535760245992761738446878427⟩,
    ⟨691, ([3, 5, 31, 61, 43, 127, 240283, 7, 223, 241, 9458767, 967, 5323, 41178727],[11, 13],3), [], 3535760245992761738446878427⟩,
    ⟨692, ([3, 5, 31, 61, 7, 223, 241, 429943, 43, 127, 699007, 967, 5323, 41178727],[11, 13],3), [], 3535760245992761738446878427⟩,
    ⟨693, ([3, 5, 31, 61, 43, 127, 699007, 7, 223, 241, 9458767, 967, 5323, 41178727],[11, 13],3), [], 3535760245992761738446878427⟩,
    ⟨694, ([3, 5, 31, 61, 7, 223, 241, 429943, 43, 127, 5286247, 967, 5323, 41178727],[11, 13],3), [], 3535760245992761738446878427⟩,
    ⟨695, ([3, 5, 31, 61, 43, 127, 5286247, 7, 223, 241, 9458767, 967, 5323, 41178727],[11, 13],3), [], 3535760245992761738446878427⟩]

def group87 : List WorkCell :=
  [⟨696, ([3, 5, 31, 61, 7, 223, 241, 429943, 43, 127, 5503, 1397761, 967, 8191, 15841393],[11, 13],3), [], 3371965935583620871899⟩,
    ⟨697, ([3, 5, 31, 61, 43, 127, 5503, 1397761, 7, 223, 241, 9458767, 967, 8191, 15841393],[11, 13],3), [], 3371965935583620871899⟩,
    ⟨698, ([3, 5, 31, 61, 43, 127, 240283, 7, 223, 241, 429943, 967, 8191, 15841393],[11, 13],3), [], 421495689900465174235⟩]

def groups : List (List WorkCell) := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34, group35, group36, group37, group38, group39, group40, group41, group42, group43, group44, group45, group46, group47, group48, group49, group50, group51, group52, group53, group54, group55, group56, group57, group58, group59, group60, group61, group62, group63, group64, group65, group66, group67, group68, group69, group70, group71, group72, group73, group74, group75, group76, group77, group78, group79, group80, group81, group82, group83, group84, group85, group86, group87]

def cellAt (i : ℕ) : Option WorkCell := do
  let row ← groups[i/8]?
  row[i%8]?

def workOK (c : WorkCell) : Bool :=
  c.children.all (fun i => (cellAt i).any (fun d => decide (d.rank < c.rank))) &&
    cellCheck c.state ((c.children.filterMap cellAt).map WorkCell.state) c.code

set_option maxHeartbeats 0 in
theorem allWorkOK : groups.all (fun g => g.all workOK) = true := by
  unfold groups
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel


set_option maxHeartbeats 1500000 in
private theorem appendChecks {α : Type} {xs ys : List α} {f : α → Bool}
    (left : xs.all f = true) (right : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,left,right] <;> rfl

private theorem consChecks {α : Type} {x : α} {xs : List α} {f : α → Bool}
    (first : f x = true) (rest : xs.all f = true) : (x::xs).all f = true := by
  rw [List.all_cons,first,rest] <;> rfl

set_option maxRecDepth 8192 in
theorem rootBlock0 : rows0.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock1 : rows1.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock2 : rows2.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock3 : rows3.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock4 : rows4.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock5 : rows5.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock6 : rows6.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock7 : rows7.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock8 : rows8.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock9 : rows9.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock10 : rows10.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock11 : rows11.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock12 : rows12.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock13 : rows13.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock14 : rows14.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock15 : rows15.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock16 : rows16.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock17 : rows17.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock18 : rows18.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock19 : rows19.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock20 : rows20.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootBlock21 : rows21.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  apply checkBothParts 5 <;> apply checkBothParts 2 <;> decide +kernel

theorem rootLinks : allRows.all (fun w => (cellAt w.rootIx).any (fun d => decide (d.state = startRow w))) = true := by
  unfold allRows
  exact (appendChecks (xs:=rows0) (ys:=(rows1 ++ (rows2 ++ (rows3 ++ (rows4 ++ (rows5 ++ (rows6 ++ (rows7 ++ (rows8 ++ (rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21))))))))))))))))))))) rootBlock0 (appendChecks (xs:=rows1) (ys:=(rows2 ++ (rows3 ++ (rows4 ++ (rows5 ++ (rows6 ++ (rows7 ++ (rows8 ++ (rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21)))))))))))))))))))) rootBlock1 (appendChecks (xs:=rows2) (ys:=(rows3 ++ (rows4 ++ (rows5 ++ (rows6 ++ (rows7 ++ (rows8 ++ (rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21))))))))))))))))))) rootBlock2 (appendChecks (xs:=rows3) (ys:=(rows4 ++ (rows5 ++ (rows6 ++ (rows7 ++ (rows8 ++ (rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21)))))))))))))))))) rootBlock3 (appendChecks (xs:=rows4) (ys:=(rows5 ++ (rows6 ++ (rows7 ++ (rows8 ++ (rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21))))))))))))))))) rootBlock4 (appendChecks (xs:=rows5) (ys:=(rows6 ++ (rows7 ++ (rows8 ++ (rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21)))))))))))))))) rootBlock5 (appendChecks (xs:=rows6) (ys:=(rows7 ++ (rows8 ++ (rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21))))))))))))))) rootBlock6 (appendChecks (xs:=rows7) (ys:=(rows8 ++ (rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21)))))))))))))) rootBlock7 (appendChecks (xs:=rows8) (ys:=(rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21))))))))))))) rootBlock8 (appendChecks (xs:=rows9) (ys:=(rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21)))))))))))) rootBlock9 (appendChecks (xs:=rows10) (ys:=(rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21))))))))))) rootBlock10 (appendChecks (xs:=rows11) (ys:=(rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21)))))))))) rootBlock11 (appendChecks (xs:=rows12) (ys:=(rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21))))))))) rootBlock12 (appendChecks (xs:=rows13) (ys:=(rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21)))))))) rootBlock13 (appendChecks (xs:=rows14) (ys:=(rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21))))))) rootBlock14 (appendChecks (xs:=rows15) (ys:=(rows16 ++ (rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21)))))) rootBlock15 (appendChecks (xs:=rows16) (ys:=(rows17 ++ (rows18 ++ (rows19 ++ (rows20 ++ rows21))))) rootBlock16 (appendChecks (xs:=rows17) (ys:=(rows18 ++ (rows19 ++ (rows20 ++ rows21)))) rootBlock17 (appendChecks (xs:=rows18) (ys:=(rows19 ++ (rows20 ++ rows21))) rootBlock18 (appendChecks (xs:=rows19) (ys:=(rows20 ++ rows21)) rootBlock19 (appendChecks (xs:=rows20) (ys:=rows21) rootBlock20 rootBlock21)))))))))))))))))))))


theorem cellAt_mem {i : ℕ} {c : WorkCell} (h : cellAt i = some c) : ∃ g ∈ groups, c ∈ g := by
  unfold cellAt at h
  cases hg : groups[i/8]? with
  | none => simp [hg] at h
  | some g =>
    have he : g[i%8]? = some c := by simpa [hg] using h
    exact ⟨g,List.mem_of_getElem? hg,List.mem_of_getElem? he⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem allDead (c : WorkCell) (mem : ∃ g ∈ groups, c ∈ g) : DeadState c.state := by
  have go : ∀ n : ℕ, ∀ c : WorkCell, c.rank = n → (∃ g ∈ groups, c ∈ g) → DeadState c.state := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a rank ha
      obtain ⟨g,hg,hag⟩ := ha
      have ok := List.all_eq_true.mp (List.all_eq_true.mp allWorkOK g hg) a hag
      obtain ⟨small,cert⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hn,checked⟩ := Bool.and_eq_true_iff.mp cert
      intro m K D P C
      apply guided_sound C ((a.children.filterMap cellAt).map WorkCell.state) ?_ 90 a.code a.state.1 a.state.2.1 a.state.2.2
        _ _ _ _ rfl rfl rfl (of_decide_eq_true hn) (fun _ hv _ => hv) (fun _ hv => hv) checked
      intro X Y N hx
      obtain ⟨d,hd,e⟩ := List.mem_map.mp hx
      obtain ⟨i,hi,entry⟩ := List.mem_filterMap.mp hd
      have lo := List.all_eq_true.mp small i hi
      have prior : d.rank < n := by simpa [entry,rank] using lo
      have already : DeadState d.state := ih d.rank prior d rfl (cellAt_mem entry)
      have exactState : DeadState (X,Y,N) := e ▸ already
      exact exactState C
  intro m K D P C hs
  exact go c.rank c rfl mem C hs

theorem rows_checked : ∀ w ∈ allRows, DeadState (startRow w) := by
  intro w hw
  have link := List.all_eq_true.mp rootLinks w hw
  cases he : cellAt w.rootIx with
  | none => simp [he] at link
  | some c =>
    have e : c.state = startRow w := by simpa [he] using link
    rw [← e]
    intro m K D P C hs
    exact allDead c (cellAt_mem he) C hs


set_option maxHeartbeats 0 in
theorem screenPair0_0 : rOptions.all (screening 240283 58321) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_1 : rOptions.all (screening 240283 82903) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_2 : rOptions.all (screening 240283 429943) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_3 : rOptions.all (screening 240283 493567) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_4 : rOptions.all (screening 240283 933151) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_5 : rOptions.all (screening 240283 979423) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_6 : rOptions.all (screening 240283 1283083) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_7 : rOptions.all (screening 240283 1326463) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_8 : rOptions.all (screening 240283 3726823) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_9 : rOptions.all (screening 240283 7295551) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_10 : rOptions.all (screening 240283 7457503) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair0_11 : rOptions.all (screening 240283 9458767) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

theorem screenFirst0 : qOptions.all (fun q => rOptions.all (screening 240283 q)) = true := by
  unfold qOptions
  exact (consChecks (x:=58321) (xs:=[82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair0_0 (consChecks (x:=82903) (xs:=[429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair0_1 (consChecks (x:=429943) (xs:=[493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair0_2 (consChecks (x:=493567) (xs:=[933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair0_3 (consChecks (x:=933151) (xs:=[979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair0_4 (consChecks (x:=979423) (xs:=[1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair0_5 (consChecks (x:=1283083) (xs:=[1326463, 3726823, 7295551, 7457503, 9458767]) screenPair0_6 (consChecks (x:=1326463) (xs:=[3726823, 7295551, 7457503, 9458767]) screenPair0_7 (consChecks (x:=3726823) (xs:=[7295551, 7457503, 9458767]) screenPair0_8 (consChecks (x:=7295551) (xs:=[7457503, 9458767]) screenPair0_9 (consChecks (x:=7457503) (xs:=[9458767]) screenPair0_10 (consChecks (x:=9458767) (xs:=[]) screenPair0_11 (by rfl)))))))))))))

set_option maxHeartbeats 0 in
theorem screenPair1_0 : rOptions.all (screening 676147 58321) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_1 : rOptions.all (screening 676147 82903) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_2 : rOptions.all (screening 676147 429943) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_3 : rOptions.all (screening 676147 493567) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_4 : rOptions.all (screening 676147 933151) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_5 : rOptions.all (screening 676147 979423) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_6 : rOptions.all (screening 676147 1283083) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_7 : rOptions.all (screening 676147 1326463) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_8 : rOptions.all (screening 676147 3726823) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_9 : rOptions.all (screening 676147 7295551) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_10 : rOptions.all (screening 676147 7457503) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair1_11 : rOptions.all (screening 676147 9458767) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

theorem screenFirst1 : qOptions.all (fun q => rOptions.all (screening 676147 q)) = true := by
  unfold qOptions
  exact (consChecks (x:=58321) (xs:=[82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair1_0 (consChecks (x:=82903) (xs:=[429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair1_1 (consChecks (x:=429943) (xs:=[493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair1_2 (consChecks (x:=493567) (xs:=[933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair1_3 (consChecks (x:=933151) (xs:=[979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair1_4 (consChecks (x:=979423) (xs:=[1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair1_5 (consChecks (x:=1283083) (xs:=[1326463, 3726823, 7295551, 7457503, 9458767]) screenPair1_6 (consChecks (x:=1326463) (xs:=[3726823, 7295551, 7457503, 9458767]) screenPair1_7 (consChecks (x:=3726823) (xs:=[7295551, 7457503, 9458767]) screenPair1_8 (consChecks (x:=7295551) (xs:=[7457503, 9458767]) screenPair1_9 (consChecks (x:=7457503) (xs:=[9458767]) screenPair1_10 (consChecks (x:=9458767) (xs:=[]) screenPair1_11 (by rfl)))))))))))))

set_option maxHeartbeats 0 in
theorem screenPair2_0 : rOptions.all (screening 699007 58321) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_1 : rOptions.all (screening 699007 82903) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_2 : rOptions.all (screening 699007 429943) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_3 : rOptions.all (screening 699007 493567) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_4 : rOptions.all (screening 699007 933151) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_5 : rOptions.all (screening 699007 979423) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_6 : rOptions.all (screening 699007 1283083) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_7 : rOptions.all (screening 699007 1326463) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_8 : rOptions.all (screening 699007 3726823) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_9 : rOptions.all (screening 699007 7295551) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_10 : rOptions.all (screening 699007 7457503) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair2_11 : rOptions.all (screening 699007 9458767) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

theorem screenFirst2 : qOptions.all (fun q => rOptions.all (screening 699007 q)) = true := by
  unfold qOptions
  exact (consChecks (x:=58321) (xs:=[82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair2_0 (consChecks (x:=82903) (xs:=[429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair2_1 (consChecks (x:=429943) (xs:=[493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair2_2 (consChecks (x:=493567) (xs:=[933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair2_3 (consChecks (x:=933151) (xs:=[979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair2_4 (consChecks (x:=979423) (xs:=[1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair2_5 (consChecks (x:=1283083) (xs:=[1326463, 3726823, 7295551, 7457503, 9458767]) screenPair2_6 (consChecks (x:=1326463) (xs:=[3726823, 7295551, 7457503, 9458767]) screenPair2_7 (consChecks (x:=3726823) (xs:=[7295551, 7457503, 9458767]) screenPair2_8 (consChecks (x:=7295551) (xs:=[7457503, 9458767]) screenPair2_9 (consChecks (x:=7457503) (xs:=[9458767]) screenPair2_10 (consChecks (x:=9458767) (xs:=[]) screenPair2_11 (by rfl)))))))))))))

set_option maxHeartbeats 0 in
theorem screenPair3_0 : rOptions.all (screening 979423 58321) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_1 : rOptions.all (screening 979423 82903) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_2 : rOptions.all (screening 979423 429943) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_3 : rOptions.all (screening 979423 493567) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_4 : rOptions.all (screening 979423 933151) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_5 : rOptions.all (screening 979423 979423) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_6 : rOptions.all (screening 979423 1283083) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_7 : rOptions.all (screening 979423 1326463) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_8 : rOptions.all (screening 979423 3726823) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_9 : rOptions.all (screening 979423 7295551) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_10 : rOptions.all (screening 979423 7457503) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair3_11 : rOptions.all (screening 979423 9458767) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

theorem screenFirst3 : qOptions.all (fun q => rOptions.all (screening 979423 q)) = true := by
  unfold qOptions
  exact (consChecks (x:=58321) (xs:=[82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair3_0 (consChecks (x:=82903) (xs:=[429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair3_1 (consChecks (x:=429943) (xs:=[493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair3_2 (consChecks (x:=493567) (xs:=[933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair3_3 (consChecks (x:=933151) (xs:=[979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair3_4 (consChecks (x:=979423) (xs:=[1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair3_5 (consChecks (x:=1283083) (xs:=[1326463, 3726823, 7295551, 7457503, 9458767]) screenPair3_6 (consChecks (x:=1326463) (xs:=[3726823, 7295551, 7457503, 9458767]) screenPair3_7 (consChecks (x:=3726823) (xs:=[7295551, 7457503, 9458767]) screenPair3_8 (consChecks (x:=7295551) (xs:=[7457503, 9458767]) screenPair3_9 (consChecks (x:=7457503) (xs:=[9458767]) screenPair3_10 (consChecks (x:=9458767) (xs:=[]) screenPair3_11 (by rfl)))))))))))))

set_option maxHeartbeats 0 in
theorem screenPair4_0 : rOptions.all (screening 1397761 58321) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_1 : rOptions.all (screening 1397761 82903) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_2 : rOptions.all (screening 1397761 429943) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_3 : rOptions.all (screening 1397761 493567) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_4 : rOptions.all (screening 1397761 933151) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_5 : rOptions.all (screening 1397761 979423) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_6 : rOptions.all (screening 1397761 1283083) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_7 : rOptions.all (screening 1397761 1326463) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_8 : rOptions.all (screening 1397761 3726823) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_9 : rOptions.all (screening 1397761 7295551) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_10 : rOptions.all (screening 1397761 7457503) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair4_11 : rOptions.all (screening 1397761 9458767) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

theorem screenFirst4 : qOptions.all (fun q => rOptions.all (screening 1397761 q)) = true := by
  unfold qOptions
  exact (consChecks (x:=58321) (xs:=[82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair4_0 (consChecks (x:=82903) (xs:=[429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair4_1 (consChecks (x:=429943) (xs:=[493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair4_2 (consChecks (x:=493567) (xs:=[933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair4_3 (consChecks (x:=933151) (xs:=[979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair4_4 (consChecks (x:=979423) (xs:=[1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair4_5 (consChecks (x:=1283083) (xs:=[1326463, 3726823, 7295551, 7457503, 9458767]) screenPair4_6 (consChecks (x:=1326463) (xs:=[3726823, 7295551, 7457503, 9458767]) screenPair4_7 (consChecks (x:=3726823) (xs:=[7295551, 7457503, 9458767]) screenPair4_8 (consChecks (x:=7295551) (xs:=[7457503, 9458767]) screenPair4_9 (consChecks (x:=7457503) (xs:=[9458767]) screenPair4_10 (consChecks (x:=9458767) (xs:=[]) screenPair4_11 (by rfl)))))))))))))

set_option maxHeartbeats 0 in
theorem screenPair5_0 : rOptions.all (screening 1811527 58321) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_1 : rOptions.all (screening 1811527 82903) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_2 : rOptions.all (screening 1811527 429943) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_3 : rOptions.all (screening 1811527 493567) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_4 : rOptions.all (screening 1811527 933151) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_5 : rOptions.all (screening 1811527 979423) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_6 : rOptions.all (screening 1811527 1283083) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_7 : rOptions.all (screening 1811527 1326463) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_8 : rOptions.all (screening 1811527 3726823) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_9 : rOptions.all (screening 1811527 7295551) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_10 : rOptions.all (screening 1811527 7457503) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair5_11 : rOptions.all (screening 1811527 9458767) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

theorem screenFirst5 : qOptions.all (fun q => rOptions.all (screening 1811527 q)) = true := by
  unfold qOptions
  exact (consChecks (x:=58321) (xs:=[82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair5_0 (consChecks (x:=82903) (xs:=[429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair5_1 (consChecks (x:=429943) (xs:=[493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair5_2 (consChecks (x:=493567) (xs:=[933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair5_3 (consChecks (x:=933151) (xs:=[979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair5_4 (consChecks (x:=979423) (xs:=[1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair5_5 (consChecks (x:=1283083) (xs:=[1326463, 3726823, 7295551, 7457503, 9458767]) screenPair5_6 (consChecks (x:=1326463) (xs:=[3726823, 7295551, 7457503, 9458767]) screenPair5_7 (consChecks (x:=3726823) (xs:=[7295551, 7457503, 9458767]) screenPair5_8 (consChecks (x:=7295551) (xs:=[7457503, 9458767]) screenPair5_9 (consChecks (x:=7457503) (xs:=[9458767]) screenPair5_10 (consChecks (x:=9458767) (xs:=[]) screenPair5_11 (by rfl)))))))))))))

set_option maxHeartbeats 0 in
theorem screenPair6_0 : rOptions.all (screening 2704591 58321) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_1 : rOptions.all (screening 2704591 82903) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_2 : rOptions.all (screening 2704591 429943) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_3 : rOptions.all (screening 2704591 493567) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_4 : rOptions.all (screening 2704591 933151) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_5 : rOptions.all (screening 2704591 979423) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_6 : rOptions.all (screening 2704591 1283083) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_7 : rOptions.all (screening 2704591 1326463) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_8 : rOptions.all (screening 2704591 3726823) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_9 : rOptions.all (screening 2704591 7295551) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_10 : rOptions.all (screening 2704591 7457503) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair6_11 : rOptions.all (screening 2704591 9458767) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

theorem screenFirst6 : qOptions.all (fun q => rOptions.all (screening 2704591 q)) = true := by
  unfold qOptions
  exact (consChecks (x:=58321) (xs:=[82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair6_0 (consChecks (x:=82903) (xs:=[429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair6_1 (consChecks (x:=429943) (xs:=[493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair6_2 (consChecks (x:=493567) (xs:=[933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair6_3 (consChecks (x:=933151) (xs:=[979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair6_4 (consChecks (x:=979423) (xs:=[1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair6_5 (consChecks (x:=1283083) (xs:=[1326463, 3726823, 7295551, 7457503, 9458767]) screenPair6_6 (consChecks (x:=1326463) (xs:=[3726823, 7295551, 7457503, 9458767]) screenPair6_7 (consChecks (x:=3726823) (xs:=[7295551, 7457503, 9458767]) screenPair6_8 (consChecks (x:=7295551) (xs:=[7457503, 9458767]) screenPair6_9 (consChecks (x:=7457503) (xs:=[9458767]) screenPair6_10 (consChecks (x:=9458767) (xs:=[]) screenPair6_11 (by rfl)))))))))))))

set_option maxHeartbeats 0 in
theorem screenPair7_0 : rOptions.all (screening 5286247 58321) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_1 : rOptions.all (screening 5286247 82903) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_2 : rOptions.all (screening 5286247 429943) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_3 : rOptions.all (screening 5286247 493567) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_4 : rOptions.all (screening 5286247 933151) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_5 : rOptions.all (screening 5286247 979423) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_6 : rOptions.all (screening 5286247 1283083) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_7 : rOptions.all (screening 5286247 1326463) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_8 : rOptions.all (screening 5286247 3726823) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_9 : rOptions.all (screening 5286247 7295551) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_10 : rOptions.all (screening 5286247 7457503) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

set_option maxHeartbeats 0 in
theorem screenPair7_11 : rOptions.all (screening 5286247 9458767) = true := by
  apply checkBothParts 4 <;> apply checkBothParts 2 <;> decide +kernel

theorem screenFirst7 : qOptions.all (fun q => rOptions.all (screening 5286247 q)) = true := by
  unfold qOptions
  exact (consChecks (x:=58321) (xs:=[82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair7_0 (consChecks (x:=82903) (xs:=[429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair7_1 (consChecks (x:=429943) (xs:=[493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair7_2 (consChecks (x:=493567) (xs:=[933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair7_3 (consChecks (x:=933151) (xs:=[979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair7_4 (consChecks (x:=979423) (xs:=[1283083, 1326463, 3726823, 7295551, 7457503, 9458767]) screenPair7_5 (consChecks (x:=1283083) (xs:=[1326463, 3726823, 7295551, 7457503, 9458767]) screenPair7_6 (consChecks (x:=1326463) (xs:=[3726823, 7295551, 7457503, 9458767]) screenPair7_7 (consChecks (x:=3726823) (xs:=[7295551, 7457503, 9458767]) screenPair7_8 (consChecks (x:=7295551) (xs:=[7457503, 9458767]) screenPair7_9 (consChecks (x:=7457503) (xs:=[9458767]) screenPair7_10 (consChecks (x:=9458767) (xs:=[]) screenPair7_11 (by rfl)))))))))))))

theorem all_screened :
    pOptions.all (fun p => qOptions.all (fun q => rOptions.all (screening p q))) = true := by
  unfold pOptions
  exact (consChecks (x:=240283) (xs:=[676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247]) screenFirst0 (consChecks (x:=676147) (xs:=[699007, 979423, 1397761, 1811527, 2704591, 5286247]) screenFirst1 (consChecks (x:=699007) (xs:=[979423, 1397761, 1811527, 2704591, 5286247]) screenFirst2 (consChecks (x:=979423) (xs:=[1397761, 1811527, 2704591, 5286247]) screenFirst3 (consChecks (x:=1397761) (xs:=[1811527, 2704591, 5286247]) screenFirst4 (consChecks (x:=1811527) (xs:=[2704591, 5286247]) screenFirst5 (consChecks (x:=2704591) (xs:=[5286247]) screenFirst6 (consChecks (x:=5286247) (xs:=[]) screenFirst7 (by rfl)))))))))


end OMA.P_Erdos1052_suppliers11

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1.H1 := OMA.P_Erdos1052_suppliers11.step_proof OMA.P_Erdos1052_suppliers11.rows_checked OMA.P_Erdos1052_suppliers11.all_screened
