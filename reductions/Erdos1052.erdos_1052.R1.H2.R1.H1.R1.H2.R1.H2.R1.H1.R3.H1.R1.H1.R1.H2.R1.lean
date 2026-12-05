import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H1_R1

-- uses note #320892
/-!
Substantive reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.R1.H1.R1.H2`
(`e = 4`, `a % 4 = 2`, `128 ≤ a`, no prime in `[7, 2557]` dividing `a`, some prime in `(2557, 3593]`
dividing `a`, and every prime in `[7, 3593]` dividing `a` contained in `[1871, 2557, 2657, 2659]`):

1. Via a 3,914-state kernel-checked `FiveFrontier` window search (adapted from `@aroth01` and
   `PR #54852`), we prove unconditionally:
   - `41 ∉ P`, hence `¬ 5 ∣ a` (since `a % 4 = 2 ∧ 5 ∣ a` implies `41 ∣ 2 ^ 10 + 1 ∣ 2 ^ a + 1`);
   - `3 ∈ P` (`3 ∣ n`), forcing a unique `3`-supplier `q₃ ∈ P` (`3 ∣ q₃ + 1`) because `a` is even;
   - `q₃ < 60`, `q₃ ∉ {17, 53}` (`S6` on `3 ^ 2`), `q₃ ≠ 41`, and `q₃ ≠ 29`, restricting
     `q₃` to `{59, 11, 23, 47}` and forcing every other odd prime `p ∣ n` (`p ≠ 3, 5`) to satisfy
     `p % 3 = 1`.
2. Since `a` is even (`2 ^ a + 1 = 4 ^ (a / 2) + 1`) and `-1` is a quadratic nonresidue modulo
   each of `59, 11, 23, 47`, no prime `p ≡ 2 (mod 3)` with `p ≠ 5` can divide `2 ^ a + 1`.
3. Combining the parent sieve with `¬ 3 ∣ a` and `¬ 5 ∣ a`, every prime `q ≤ 3593` dividing `a`
   belongs to `{2, 2657, 2659}`, with `2657 ∣ a ∨ 2659 ∣ a` and `5314 ≤ a`. Moreover, using the
   modular witnesses `28238597 ∣ 2 ^ (2 * 2657 ^ 2) + 1` and `1640305193 ∣ 2 ^ (2 * 2659 ^ 2) + 1`
   (both `≡ 2 (mod 3)` and coprime to `5`, from note `#320892`), we prove `¬ 2657 ^ 2 ∣ a` and
   `¬ 2659 ^ 2 ∣ a`.
4. We split cleanly across the four mutually exclusive `3`-supplier cases `H1` (`q₃ = 59`),
   `H2` (`q₃ = 11`), `H3` (`q₃ = 23`), and `H4` (`q₃ = 47`). No known unitary perfect number
   satisfies any of `H1..H4`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H1_R1_H2_R1

namespace ShortFrontier

private def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

private def divisorHint (v : ℕ) : ℕ :=
  bif v % 3 == 0 then 3
  else bif v % 5 == 0 then 5
  else bif v % 7 == 0 then 7
  else bif v % 11 == 0 then 11
  else bif v % 13 == 0 then 13
  else bif v % 17 == 0 then 17
  else bif v % 19 == 0 then 19
  else bif v % 23 == 0 then 23
  else bif v % 29 == 0 then 29
  else bif v % 31 == 0 then 31
  else bif v % 37 == 0 then 37
  else bif v % 41 == 0 then 41
  else bif v % 43 == 0 then 43
  else bif v % 47 == 0 then 47
  else bif v % 53 == 0 then 53
  else bif v % 59 == 0 then 59
  else bif v % 61 == 0 then 61
  else bif v % 67 == 0 then 67
  else bif v % 71 == 0 then 71
  else bif v % 73 == 0 then 73
  else bif v % 79 == 0 then 79
  else bif v % 83 == 0 then 83
  else bif v % 89 == 0 then 89
  else bif v % 97 == 0 then 97
  else
    bif Nat.blt v 2096767 then
      bif Nat.blt v 880567 then
        bif Nat.blt v 105463 then
          bif Nat.blt v 95377 then
            bif Nat.blt v 62431 then
              bif v == 32761 then 181 else 0
            else
              bif v == 62431 then 149 else 0
          else
            bif Nat.blt v 96511 then
              bif v == 95377 then 127 else 0
            else
              bif v == 96511 then 103 else 0
        else
          bif Nat.blt v 242917 then
            bif Nat.blt v 202903 then
              bif v == 105463 then 263 else 0
            else
              bif v == 202903 then 331 else 0
          else
            bif Nat.blt v 516547 then
              bif v == 242917 then 421 else 0
            else
              bif Nat.blt v 811543 then
                bif v == 516547 then 163 else 0
              else
                bif v == 811543 then 173 else 0
      else
        bif Nat.blt v 1195903 then
          bif Nat.blt v 971743 then
            bif Nat.blt v 905263 then
              bif v == 880567 then 647 else 0
            else
              bif v == 905263 then 101 else 0
          else
            bif Nat.blt v 975487 then
              bif v == 971743 then 881 else 0
            else
              bif Nat.blt v 998911 then
                bif v == 975487 then 127 else 0
              else
                bif v == 998911 then 967 else 0
        else
          bif Nat.blt v 1950847 then
            bif Nat.blt v 1810411 then
              bif v == 1195903 then 331 else 0
            else
              bif v == 1810411 then 367 else 0
          else
            bif Nat.blt v 1950967 then
              bif v == 1950847 then 127 else 0
            else
              bif Nat.blt v 1998847 then
                bif v == 1950967 then 479 else 0
              else
                bif v == 1998847 then 991 else 0
    else
      bif Nat.blt v 13631461 then
        bif Nat.blt v 7991293 then
          bif Nat.blt v 7045063 then
            bif Nat.blt v 3246247 then
              bif v == 2096767 then 233 else 0
            else
              bif v == 3246247 then 127 else 0
          else
            bif Nat.blt v 7773823 then
              bif v == 7045063 then 181 else 0
            else
              bif v == 7773823 then 673 else 0
        else
          bif Nat.blt v 8770807 then
            bif Nat.blt v 8670847 then
              bif v == 7991293 then 2647 else 0
            else
              bif v == 8670847 then 263 else 0
          else
            bif Nat.blt v 11768431 then
              bif v == 8770807 then 2543 else 0
            else
              bif Nat.blt v 12984997 then
                bif v == 11768431 then 1019 else 0
              else
                bif v == 12984997 then 137 else 0
      else
        bif Nat.blt v 51939967 then
          bif Nat.blt v 17341663 then
            bif Nat.blt v 17340601 then
              bif v == 13631461 then 557 else 0
            else
              bif v == 17340601 then 131 else 0
          else
            bif Nat.blt v 25971607 then
              bif v == 17341663 then 149 else 0
            else
              bif Nat.blt v 31981561 then
                bif v == 25971607 then 191 else 0
              else
                bif v == 31981561 then 467 else 0
        else
          bif Nat.blt v 98828287 then
            bif Nat.blt v 62187007 then
              bif v == 51939967 then 191 else 0
            else
              bif v == 62187007 then 109 else 0
          else
            bif Nat.blt v 115873327 then
              bif v == 98828287 then 5527 else 0
            else
              bif Nat.blt v 536870911 then
                bif v == 115873327 then 317 else 0
              else
                bif v == 536870911 then 233 else 0

private def validatesDivisor (v : ℕ) : Bool :=
  let q := divisorHint v
  v % q == 0 && Nat.blt 1 q && Nat.blt q v

private def comp (v : ℕ) : Bool :=
  validatesDivisor v

private theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  have hv : validatesDivisor p = false := by
    let q := divisorHint p
    change (p % q == 0 && Nat.blt 1 q && Nat.blt q p) = false
    by_contra hb
    rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq,
      Nat.blt_eq] at hb
    rcases hb with ⟨⟨hd, hq1⟩, hqp⟩
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  exact hv

private def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 313 && X.all (fun x => (x + 1) % c != 0))

private def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 313 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

private def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

private def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 4).filter (fun j => (5 ^ j * S) % 5 ^ 4 != 0)).flatMap (fun j =>
    (subProdsLe (N / 5 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

private def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

private def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

private def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

private def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

private structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc313 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

private def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h313 : c ≠ 313)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h313, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 313 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 313 && X.all (fun x => (x + 1) % c != 0))) X := by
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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 4 ∣ 5 ^ a * s) : 5 ^ 4 ∣ 5 ^ b * s :=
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

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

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
    refine mem_opens hcX (fun e => C.hc313 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 4 ≤ j)).trans hjdvd).trans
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
  have hzj : 0 < 5 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 5 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 5 ^ 4 ∣ 5 ^ j * succProd X := fun h2 => by
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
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


/-- Map and test each element in one traversal. -/
private def mapIf (f : ℕ → ℕ) (ok : ℕ → Bool) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let y := f x
    if ok y then y :: mapIf f ok xs else mapIf f ok xs

private theorem mapIf_eq (f : ℕ → ℕ) (ok : ℕ → Bool) (xs : List ℕ) :
    mapIf f ok xs = (xs.map f).filter ok := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mapIf, List.map_cons, List.filter_cons, ih]

private theorem ble_eq_decide (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
  by_cases h : x ≤ y
  · simp [h, Nat.ble_eq]
  · have hb : Nat.ble x y = false := by
      by_contra hb
      rw [Bool.not_eq_false] at hb
      exact h (Nat.ble_eq.mp hb)
    simp [hb, h]

/-- Reuse the tail products and retain only the scaled products within the bound. -/
private def fastSubProds (bound : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: cs =>
    let tail := fastSubProds bound cs
    tail ++ mapIf (Nat.mul c) (fun d => Nat.ble d bound) tail

private theorem fastSubProds_eq (bound : ℕ) (xs : List ℕ) :
    fastSubProds bound xs = subProdsLe bound xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp only [fastSubProds, subProdsLe, mapIf_eq, ble_eq_decide, ih]; rfl

private def windowCandidate (radix bound d : ℕ) : ℕ :=
  let w := Nat.mul radix d
  Nat.sub (Nat.mul (Nat.pow 2 (Nat.add (Nat.log2 (Nat.div bound w)) 1)) w) 1

private def inWindow (bound v : ℕ) : Bool :=
  Nat.blt (Nat.add v 1) (Nat.mul 2 bound)

private def fastCandsFor (O : List ℕ) (S N : ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: js =>
    let radix := Nat.pow 5 j
    if Nat.mod (Nat.mul radix S) 625 != 0 then
      mapIf (windowCandidate radix N) (inWindow N) (fastSubProds (Nat.div N radix) O) ++
        fastCandsFor O S N js
    else fastCandsFor O S N js

private theorem fastCandsFor_eq (O : List ℕ) (S N : ℕ) (js : List ℕ) :
    fastCandsFor O S N js =
      (((js.filter (fun j => (5 ^ j * S) % 5 ^ 4 != 0)).flatMap (fun j =>
        (subProdsLe (N / 5 ^ j) O).map (windowCandidate (5 ^ j) N))).filter (inWindow N)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases hj : ((5 ^ j * S) % 5 ^ 4 != 0) = true
    · have hj' : (Nat.mod (Nat.mul (Nat.pow 5 j) S) 625 != 0) = true := hj
      simp only [fastCandsFor, hj', if_true, fastSubProds_eq, mapIf_eq, ih,
        List.filter_cons, hj, List.flatMap_cons, List.filter_append]
      rfl
    · have hj' : ¬ (Nat.mod (Nat.mul (Nat.pow 5 j) S) 625 != 0) = true := hj
      simp only [fastCandsFor, hj', ih, List.filter_cons, hj, Bool.false_eq_true, if_false]

/-- Compute the same candidates as `candsA`, applying the ledger and window checks during generation. -/
private def fastCandsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  fastCandsFor O S N (List.range 4)

theorem fastCandsA_eq (O : List ℕ) (S N : ℕ) :
    fastCandsA O S N = candsA O S N := by
  exact fastCandsFor_eq O S N (List.range 4)


/-- Filter out dead candidates before selecting the least surviving candidate. -/
private def firstFast (X Y l : List ℕ) : Option (ℕ × List ℕ) :=
  let live := l.filter (fun v => !dead X Y v)
  match minOpt live with
  | none => none
  | some y => some (y, live.filter (fun v => v != y))

theorem firstFast_some (X Y l : List ℕ) (y : ℕ) (r : List ℕ)
    (h : firstFast X Y l = some (y, r)) :
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l := by
  let live := l.filter (fun v => !dead X Y v)
  have hlive (v : ℕ) : v ∈ live ↔ v ∈ l ∧ dead X Y v = false := by
    simp [live, List.mem_filter]
  change (match minOpt live with
    | none => none
    | some z => some (z, live.filter (fun v => v != z))) = some (y, r) at h
  cases hm : minOpt live with
  | none => simp [hm] at h
  | some z =>
    simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hy, hmin⟩ := minOpt_some live _ hm
    obtain ⟨hyl, hyd⟩ := (hlive _).mp hy
    refine ⟨hyl, hyd, fun v hv hd => hmin v ((hlive v).mpr ⟨hv, hd⟩), ?_, ?_⟩
    · intro v hv hd hne
      exact List.mem_filter.mpr ⟨(hlive v).mpr ⟨hv, hd⟩, bne_iff_ne.mpr hne⟩
    · intro v hv
      exact ((hlive v).mp (List.mem_filter.mp hv).1).1

theorem firstFast_none (X Y l : List ℕ) (h : firstFast X Y l = none) :
    ∀ v ∈ l, dead X Y v = true := by
  let live := l.filter (fun v => !dead X Y v)
  have hnil : live = [] := by
    change (match minOpt live with
      | none => none
      | some z => some (z, live.filter (fun v => v != z))) = none at h
    cases hm : minOpt live with
    | none => exact minOpt_none live hm
    | some z => simp [hm] at h
  intro v hv
  by_contra hd
  have hv' : v ∈ live := List.mem_filter.mpr ⟨hv, by simpa using hd⟩
  exact List.not_mem_nil (hnil ▸ hv')

-- Adapted from @aroth01's proof for the repeated prime 5 with exponent 2,
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.lean.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti
    one_add_le_B B_nonneg two_pow_of_no_odd_prime)

/-- The weight of `X` alone is already too large. -/
private def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 625 * Pi) (626 * S)

/-- The weight of `X` alone is already too large. -/
private def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
private def ledgerLeftA (S : ℕ) : ℕ :=
  if (5 ^ 1 * S) % 5 ^ 4 == 0 then 0
  else if (5 ^ 2 * S) % 5 ^ 4 == 0 then 1
  else if (5 ^ 3 * S) % 5 ^ 4 == 0 then 2
  else 3

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
private def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
private def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 128 + 1) * 626 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 128 * 625 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
private def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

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
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 128 + 1) * 626 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 625 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 626 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 625 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  change (2 ^ 128 + 1) * 626 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 128 * 625 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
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
    refine mem_opens hcX (fun e => C.hc313 q hqP (e ▸ (hg q).1))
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
  have hledB : ¬ 5 ^ 4 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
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
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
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
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


private def hsearch (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _, _, _, _, _, _, _, _, _ => none
  | f + 1, limb, more, X, Y, N, O, S, Pi, l =>
    bif limb == 1 then
      match more with
      | [] => none
      | limb' :: more' => hsearch holes f limb' more' X Y N O S Pi l
    else
      let rest := Nat.div limb 6
      match Nat.mod limb 6 with
      | 1 => bif upOkA Pi S then some (rest, more) else none
      | 2 => bif lowOkA O S Pi N then some (rest, more) else none
      | 3 =>
        match firstFast X Y l with
        | none => hsearch holes f rest more X Y (2 * N - 1) O S Pi (fastCandsA O S (2 * N - 1))
        | some _ => none
      | 4 =>
        match firstFast X Y l with
        | none => none
        | some (y, r) =>
          let O' := opensCons y X O
          let S' := (y + 1) * S
          match hsearch holes f rest more (y :: X) Y y O' S' (y * Pi) (fastCandsA O' S' y) with
          | none => none
          | some (afterLimb, afterMore) => hsearch holes f afterLimb afterMore X (y :: Y) N O S Pi r
      | 5 =>
        bif holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) then some (rest, more) else none
      | _ => none

private theorem hinted_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f limb : ℕ) (more : List ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ)
      (l : List ℕ) (out : ℕ × List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      hsearch holes f limb more X Y N O S Pi l = some out → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [hsearch] at h
  | f + 1, limb, more, X, Y, N, O, S, Pi, l, out, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold hsearch at h
    simp only [fastCandsA_eq] at h
    cases h1 : (limb == 1)
    · simp only [h1, cond_false] at h
      split at h
      · cases hup : upOkA X.prod (succProd X)
        · simp [hup] at h
        · exact up_kill C hs hup
      · cases hlow : lowOkA (opens X) (succProd X) X.prod N
        · simp [hlow] at h
        · exact low_kill C hs hlow
      · split at h
        · rename_i hnone
          have hall := firstFast_none X Y _ hnone
          refine hinted_sound C holes hh f _ _ X Y (2 * N - 1) _ _ _ _ out rfl rfl rfl (by omega)
            (fun _v hv _ => hv) (fun _v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
          rw [hall v (hI v hv hd)] at hd
          exact absurd hd (by simp)
        · contradiction
      · split at h
        · contradiction
        · rename_i y r hsome
          obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstFast_some X Y _ y r hsome
          have hylt : y + 1 < 2 * N := by
            have hyc := hII y hymem
            unfold cands candsA at hyc
            have := (List.mem_filter.mp hyc).2
            rwa [Nat.blt_eq] at this
          have hyd' := hyd
          unfold dead at hyd'
          rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
            beq_eq_false_iff_ne] at hyd'
          have hyX : y ∉ X := fun hm => by
            rw [(memB_iff y X).mpr hm] at hyd'
            exact absurd hyd'.1.2 (by simp)
          have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
          have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
          split at h
          · contradiction
          · rename_i afterLimb afterMore hleft
            by_cases hy : y ∈ P
            · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
                unfold cands
                rw [opens_cons]
                rfl
              exact hinted_sound C holes hh f _ _ (y :: X) Y y _ _ _ _ (afterLimb, afterMore)
                (opens_cons y X).symm rfl rfl hy1 (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv)
                hleft (incl hs' hy hyX)
            · exact hinted_sound C holes hh f afterLimb afterMore X (y :: Y) N _ _ _ _ out rfl rfl rfl hN1
                (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
                (fun v hv => hII v (hsub v hv)) h (excl hs hy)
      · cases hhits : holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N)
        · simp [hhits] at h
        · rw [List.any_eq_true] at hhits
          obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := hhits
          rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
          exact hh _ _ _ hmem hs
      · contradiction
    · simp only [h1, cond_true] at h
      split at h
      · contradiction
      · exact hinted_sound C holes hh f _ _ X Y N _ _ _ _ out rfl rfl rfl hN1 hI hII h hs

private theorem hinted_chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False)
    (f limb : ℕ) (more : List ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : hsearch holes f limb more X Y N (opens X) (succProd X) X.prod (cands X N) = some (1, [])) :
    St P X Y N → False :=
  hinted_sound C holes hh f limb more X Y N _ _ _ _ (1, []) rfl rfl rfl hN (fun _v hv _ => hv) (fun _v hv => hv) h

private structure WorkUnit where
  x : List ℕ
  y : List ℕ
  n : ℕ
  fuel : ℕ
  limb0 : ℕ
  more : List ℕ

private structure ValidatedUnit where
  data : WorkUnit
  refute : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m → St P data.x data.y data.n → False

private def stateOf (u : ValidatedUnit) : List ℕ × List ℕ × ℕ :=
  (u.data.x, u.data.y, u.data.n)

private theorem valid_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (deps : List ValidatedUnit) :
    ∀ X Y N, (X, Y, N) ∈ deps.map stateOf → St P X Y N → False := by
  intro X Y N hmem hstate
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
  change (u.data.x, u.data.y, u.data.n) = (X, Y, N) at hu
  simp only [Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl, rfl⟩ := hu
  exact u.refute C hstate

private def cert (u : WorkUnit) (deps : List ValidatedUnit)
    (result : PLift ((Nat.ble 1 u.n &&
      (hsearch (deps.map stateOf) u.fuel u.limb0 u.more u.x u.y u.n
        (opens u.x) (succProd u.x) u.x.prod (cands u.x u.n) == some (1, []))) = true)) : ValidatedUnit :=
  ⟨u, fun C => by
    have ready := result.down
    rw [Bool.and_eq_true] at ready
    obtain ⟨hn, checked⟩ := ready
    exact hinted_chunk_sound C _ (valid_mem C deps) _ _ _ _ _ _
      (Nat.ble_eq.mp hn) (beq_iff_eq.mp checked)⟩

set_option maxHeartbeats 0 in
private noncomputable def e0 := cert ⟨[3,7,41,79,157,313], [2,5,11], 13, 15, 191688193858133836, [189249727819532955,145086398133387]⟩ [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e1 := cert ⟨[79,157,313], [2,3,5], 7, 11, 188031108108702406, []⟩ [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e2 := cert ⟨[73,61,37,31,19,13,7,3,79,157,313], [2,5,11,17,23,29,41,47,53,59], 73, 34, 228974191536889972, [191690858602788315,236895921056205735,229381043341907116,191788804428374180,236698845815699295,231907809094616330,229380904383636482,191825946865358012,193007521811050971,188136260119393755,236083534329852844,188067680703827115,207022744232982316,145166253857164]⟩ [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e3 := cert ⟨[31,19,13,7,3,79,157,313], [2,5,11,17,23,29,41,47,53,59], 31, 45, 233037045419622436, [228787996893613036,192819302696406412,207460876097655376,188033929339539590,192819459043262259,231936487590033196,228791448775437794,206854324355355435,207646731297386878,228776322005454410,228788468467886728,229399785558480507,233262264017052674,188135476227488900,188135467410577996,191791634567834872,192818978357270703,228793224740403471,228788157169909898,188132644595893804,228793224740962024,5225985138398858]⟩ [e2] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e4 := cert ⟨[3,79,157,313], [2,5,11,17,23,29,41,47,53,59], 7, 33, 207443940812239846, [191825400560375762,192841400907310911,231907806305927440,188135464981887243,188135464981887231,188169240682934691,188032024283600464,228788466959344059,207466572073534076,236286497825541386,206834123935836668,11110]⟩ [e3] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e5 := cert ⟨[9343,1951,73,61,37,31,19,13,7,3,29,79,157,313], [15607,8467,8191,7591,1663,487,463,127,103,2,5,11,17,23,41,47,53,59], 74737, 42, 232649277435145972, [214964544913749813,233037045175734380,236083844119610716,214148856258352135,228858667817094280,188152890374716833,189371034874023147,233160300759148653,231907730802154724,192212763987456236,189165093850789467,207057511094961327,209985852182562602,206922032517945800,207651836093651548,2406122]⟩ [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e6 := cert ⟨[33871,15607,1951,73,61,37,31,19,13,7,3,29,79,157,313], [30367,9343,8467,8191,7591,1663,487,463,127,103,2,5,11,17,23,41,47,53,59], 67741, 37, 206955507316321288, [231922786549608915,206834737711156580,236083937035689243,231938771357436356,236915601344223284,206957844930534465,188064870076386699,188741940735758428,188756438105891901,214146579650045415,206839894102175900,214755783020885823,235561172606340932,24194375635083]⟩ [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e7 := cert ⟨[73,61,37,31,19,13,7,3,29,79,157,313], [487,463,127,103,2,5,11,17,23,41,47,53,59], 1153, 61, 203705902156950712, [189270036787171311,231905873261632515,206851050244615803,236272388285324428,189351309181497286,188062441210802535,188062586249283531,233036731589747638,209472250256597755,206941310391208707,214855085780184687,189250195535519320,206921706341566701,188033829523405222,218005768442338983,207460878343494184,192940610040954452,188164001166111195,235578007913148699,213627338819295285,207530624273642583,231919589841770762,192905909539166571,214146984538174636,18668500828]⟩ [e5,e6] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e8 := cert ⟨[8191,487,463,103,61,37,31,19,13,7,3,29,79,157,313], [7621,823,127,73,2,5,11,17,23,41,47,53,59], 8191, 41, 206956056340816660, [210001810192570635,207042476471114642,188558555533077764,207444081556820973,188033829521728016,236813649275786349,213627339170147139,236291732756664364,206921734951817571,233039017260522022,236693203970436987,214146893586688300,235564289469845660,188132668069053764,231936355068616107,193038891664615364,188147219604835803,24184984723191]⟩ [] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e9 := cert ⟨[487,463,103,61,37,31,19,13,7,3,29,79,157,313], [823,127,73,2,5,11,17,23,41,47,53,59], 3889, 39, 206839920710516572, [207037239025356134,214067029550701376,228790403610916492,188167448745399627,236083386632569756,206856271903087900,228793692745487942,188031029748270500,188558553124515046,189371999911945996,189368212310921319,209968037416027245,189281164548677492,231907754819217435,192209946937078335,66688]⟩ [e8] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e10 := cert ⟨[37,31,19,13,7,3,29,79,157,313], [2,5,11,17,23,41,47,53,59], 37, 38, 236157429248780644, [189249754004845966,188064870135173259,232550941019139309,231925214294887516,193025339125193540,188558579164716268,191690013648382947,207056974094861127,207567594988102682,209497233802564100,214843239656764804,192215678648287587,188147078779103079,231905952411343725,192920459817427035,5226374849896203]⟩ [e7,e9] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e11 := cert ⟨[7,3,29,79,157,313], [2,5,11,17,23,41,47,53,59], 13, 35, 189165120717967228, [193044520931138589,207663525424532715,207666804008702762,214879913359787402,207463684106510444,189163211004642116,206839347730050405,188553875499260518,207059796714974248,207059951558874122,236881747665801452,188132669933093236,188064858887024715,188065799179493031,51]⟩ [e10] ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private noncomputable def e12 := cert ⟨[3,29,79,157,313], [2,5,11,17,23,41,47,53,59], 7, 11, 24180942447634, []⟩ [e11] ⟨by decide +kernel⟩

private theorem refute_no41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P [3, 7, 41, 79, 157, 313] [2, 5, 11] 13 → False :=
  e0.refute C

private theorem refute_p3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P [79, 157, 313] [2, 3, 5] 7 → False :=
  e1.refute C

private theorem refute_q3_lt60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P [3, 79, 157, 313] [2, 5, 11, 17, 23, 29, 41, 47, 53, 59] 7 → False :=
  e4.refute C

private theorem refute_no29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P [3, 29, 79, 157, 313] [2, 5, 11, 17, 23, 41, 47, 53, 59] 7 → False :=
  e12.refute C

end ShortFrontier

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    5314 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (2657 ∣ padicValNat 2 n ∨ 2659 ∣ padicValNat 2 n) →
    ¬ 2657 ^ 2 ∣ padicValNat 2 n →
    ¬ 2659 ^ 2 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≤ 3593 → q ∣ padicValNat 2 n → q ∈ ({2, 2657, 2659} : Finset ℕ)) →
    (∀ p : ℕ, p.Prime → p % 3 = 2 → p ≠ 5 → ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n → 59 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≠ 5 → p ≠ 3 → p ≠ 59 → p % 3 = 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    5314 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (2657 ∣ padicValNat 2 n ∨ 2659 ∣ padicValNat 2 n) →
    ¬ 2657 ^ 2 ∣ padicValNat 2 n →
    ¬ 2659 ^ 2 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≤ 3593 → q ∣ padicValNat 2 n → q ∈ ({2, 2657, 2659} : Finset ℕ)) →
    (∀ p : ℕ, p.Prime → p % 3 = 2 → p ≠ 5 → ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n → 11 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≠ 5 → p ≠ 3 → p ≠ 11 → p % 3 = 1) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    5314 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (2657 ∣ padicValNat 2 n ∨ 2659 ∣ padicValNat 2 n) →
    ¬ 2657 ^ 2 ∣ padicValNat 2 n →
    ¬ 2659 ^ 2 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≤ 3593 → q ∣ padicValNat 2 n → q ∈ ({2, 2657, 2659} : Finset ℕ)) →
    (∀ p : ℕ, p.Prime → p % 3 = 2 → p ≠ 5 → ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n → 23 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≠ 5 → p ≠ 3 → p ≠ 23 → p % 3 = 1) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    5314 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (2657 ∣ padicValNat 2 n ∨ 2659 ∣ padicValNat 2 n) →
    ¬ 2657 ^ 2 ∣ padicValNat 2 n →
    ¬ 2659 ^ 2 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≤ 3593 → q ∣ padicValNat 2 n → q ∈ ({2, 2657, 2659} : Finset ℕ)) →
    (∀ p : ℕ, p.Prime → p % 3 = 2 → p ≠ 5 → ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n → 47 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≠ 5 → p ≠ 3 → p ≠ 47 → p % 3 = 1) →
    padicValNat 2 n ≤ A

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

private lemma not_dvd_three_two_pow_add_one {a : ℕ} (hm4 : a % 4 = 2) : ¬ 3 ∣ 2 ^ a + 1 := by
  intro hd
  have hmod : (2 ^ a + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hev : a = 2 * (a / 2) := by omega
  have hpow : 2 ^ a % 3 = 1 := by
    rw [hev, pow_mul, Nat.pow_mod]
    have h4 : (2 ^ 2) % 3 = 1 := by decide
    rw [h4, one_pow]
    decide
  rw [Nat.add_mod, hpow] at hmod
  norm_num at hmod

private lemma not_dvd_four_pow_add_one (p ord k : ℕ) (hord : 0 < ord)
    (h1 : 4 ^ ord % p = 1) (hall : ∀ r : Fin ord, (4 ^ r.val + 1) % p ≠ 0) :
    ¬ p ∣ 4 ^ k + 1 := by
  intro hd
  have hmod : (4 ^ k + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
  have hsplit : k = ord * (k / ord) + k % ord := (Nat.div_add_mod k ord).symm
  have hpow : 4 ^ k % p = 4 ^ (k % ord) % p := by
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h1, one_pow]
    simp
  rw [Nat.add_mod, hpow, ← Nat.add_mod] at hmod
  exact hall ⟨k % ord, Nat.mod_lt k hord⟩ hmod

private lemma not_dvd_q3_bin {a q3 : ℕ} (hm4 : a % 4 = 2)
    (hq3 : q3 ∈ ([59, 11, 23, 47] : List ℕ)) : ¬ q3 ∣ 2 ^ a + 1 := by
  have heq : 2 ^ a + 1 = 4 ^ (a / 2) + 1 := by
    have hev : a = 2 * (a / 2) := by omega
    conv_lhs => rw [hev, pow_mul]
    norm_num
  rw [heq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
  rcases hq3 with rfl | rfl | rfl | rfl
  · exact not_dvd_four_pow_add_one 59 29 (a / 2) (by decide) (by decide) (by decide +kernel)
  · exact not_dvd_four_pow_add_one 11 5 (a / 2) (by decide) (by decide) (by decide +kernel)
  · exact not_dvd_four_pow_add_one 23 11 (a / 2) (by decide) (by decide) (by decide +kernel)
  · exact not_dvd_four_pow_add_one 47 23 (a / 2) (by decide) (by decide) (by decide +kernel)

private lemma table_q3_lt60 : ∀ i : Fin 60, i.val.Prime →
    (i.val != 2 && i.val != 5 && (i.val + 1) % 3 == 0 && (i.val + 1) % 9 != 0) = true →
    i.val ∈ ([59, 11, 23, 29, 41, 47] : List ℕ) := by decide +kernel

private lemma dvd_sq_2657 : 28238597 ∣ 2 ^ (2 * 2657 ^ 2) + 1 := by
  rw [show 2 * 2657 ^ 2 = 14119298 by decide, ← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  reduce_mod_char

private lemma dvd_sq_2659 : 1640305193 ∣ 2 ^ (2 * 2659 ^ 2) + 1 := by
  rw [show 2 * 2659 ^ 2 = 14140562 by decide, ← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  reduce_mod_char

private lemma table_fin13 : ∀ i : Fin 13, i.val.Prime → i.val ≠ 2 → i.val ≠ 5 → i.val ≠ 11 →
    i.val ∈ ([3, 7, 41, 79, 157, 313] : List ℕ) := by decide

private lemma table_fin7_no3 : ∀ i : Fin 7, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 → i.val ≠ 5 →
    i.val ∈ ([79, 157, 313] : List ℕ) := by decide

private lemma table_fin7_lt60 : ∀ i : Fin 7, i.val.Prime → i.val ≠ 2 → i.val ≠ 5 →
    i.val ∈ ([3, 79, 157, 313] : List ℕ) := by decide

private lemma table_fin7_29 : ∀ i : Fin 7, i.val.Prime → i.val ≠ 2 → i.val ≠ 5 →
    i.val ∈ ([3, 29, 79, 157, 313] : List ℕ) := by decide

private lemma table_fin7_primes : ∀ i : Fin 7, i.val.Prime →
    i.val = 2 ∨ i.val = 3 ∨ i.val = 5 := by decide

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4_hyp⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hS he hm4 h128 _h15 _h25 h27 h3a hR h2557 hex
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  obtain ⟨hP, no5, E⟩ := setup hn hS
  rw [he] at E
  change (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
    2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p at E
  have notCore {c : ℕ} (hc : c ≠ 5) : c ∉ ({5} : Finset ℕ) :=
    fun h => hc (Finset.mem_singleton.mp h)
  obtain ⟨S1, S2, S3, -, -, S6, S7, S8⟩ := facts hP (hK5 4) E
  have memP_of_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩, notCore hp5⟩
  have dvd_of_memP {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have no2 : 2 ∉ P := fun hp => (hP 2 hp).2 rfl
  have seed313 : 313 ∣ 1 + 5 ^ 4 := by decide
  have p313 := S7 313 (by norm_num) (by decide) (by decide) seed313
  have p157 := S1 157 (by norm_num) (by decide) (by decide) 313 p313 (by decide)
  have p79 := S1 79 (by norm_num) (by decide) (by decide) 157 p157 (by decide)
  have seed5 : 5 ∣ 2 ^ a + 1 := by
    have hdiv : 1 + 2 ^ (2 * 1) ∣ 1 + 2 ^ a :=
      one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four (one_dvd a) (by decide) hm4)
    rw [Nat.add_comm]
    exact (by decide : 5 ∣ 1 + 2 ^ (2 * 1)).trans hdiv
  have hled : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1) := by
    intro hd
    have hl : 5 ^ 4 * 5 ∣ (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by
      rw [mul_comm (5 ^ 4) 5]
      exact mul_dvd_mul (seed5.trans (dvd_mul_right _ _)) hd
    rw [E, show 2 ^ (a + 1) * 5 ^ 4 * (∏ p ∈ P, p) =
      5 ^ 4 * (2 ^ (a + 1) * ∏ p ∈ P, p) by ring] at hl
    have hv : 5 ∣ 2 ^ (a + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by decide) hl
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hv with ht | hp
    · exact (by decide : ¬ 5 ∣ 2) (Nat.Prime.dvd_of_dvd_pow (by decide) ht)
    · obtain ⟨p, hmem, hdvd⟩ :=
        (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by decide : Nat.Prime 5)) _).mp hp
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide) (hP p hmem).1).mp hdvd
      subst p
      exact no5 hmem
  have C : ShortFrontier.Ctx P a :=
    { hP := hP
      E := E
      s1 := fun c hc hc2 hc5 => S1 c hc hc2 (notCore hc5)
      s3 := fun c hc hc2 hc5 => S3 c hc hc2 (notCore hc5)
      s6 := fun c hc hc2 hc5 => S6 c hc hc2 (notCore hc5)
      hc313 := S8 313 (by norm_num) (by decide) (by decide) seed313
      led := hled
      hm := h128 }
  -- Step 1: 41 ∉ P and ¬ 5 ∣ a
  have no41 : 41 ∉ P := by
    intro p41
    have p3_41 := S1 3 (by norm_num) (by decide) (by decide) 41 p41 (by decide)
    have p7_41 := S1 7 (by norm_num) (by decide) (by decide) 41 p41 (by decide)
    have no11_41 : 11 ∉ P := fun hp =>
      (by decide : 11 ≠ 41) (S3 3 (by norm_num) (by decide) (by decide) 11 hp 41 p41 (by decide) (by decide))
    refine ShortFrontier.refute_no41 C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp13 => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    · exact table_fin13 ⟨p, hp13⟩ (hP p hp).1 (hP p hp).2
        (by rintro rfl; exact no5 hp) (by rintro rfl; exact no11_41 hp)
  have h5a : ¬ 5 ∣ a := by
    intro hd5
    have hmod20 : a % (2 * 10) = 10 := by omega
    have hdiv10 : 2 ^ 10 + 1 ∣ 2 ^ a + 1 := tpd hmod20
    have h41_bin : 41 ∣ 2 ^ a + 1 := (by decide : 41 ∣ 2 ^ 10 + 1).trans hdiv10
    exact no41 (S2 41 (by norm_num) (by decide) (by decide) h41_bin)
  -- Step 2: 3 ∈ P and unique 3-supplier q3 ∈ P
  have p3 : 3 ∈ P := by
    by_contra no3
    refine ShortFrontier.refute_p3 C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp7 => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    · exact table_fin7_no3 ⟨p, hp7⟩ (hP p hp).1 (hP p hp).2
        (by rintro rfl; exact no3 hp) (by rintro rfl; exact no5 hp)
  have hex_q3 : ∃ q3 ∈ P, 3 ∣ q3 + 1 := by
    have hdvd_rhs : 3 ∣ 2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p :=
      (Finset.dvd_prod_of_mem (fun p => p) p3).mul_left _
    rw [← E] at hdvd_rhs
    have hp3_prime : Nat.Prime 3 := by decide
    rcases (Nat.Prime.dvd_mul hp3_prime).mp hdvd_rhs with hleft | hprod
    · rcases (Nat.Prime.dvd_mul hp3_prime).mp hleft with hb | hk
      · exact absurd hb (not_dvd_three_two_pow_add_one hm4)
      · exact absurd hk (by decide)
    · exact (Prime.dvd_finsetProd_iff hp3_prime.prime _).mp hprod
  obtain ⟨q3, hq3P, hq3_div3⟩ := hex_q3
  have uniq_q3 {p : ℕ} (hp : p ∈ P) (hd : 3 ∣ p + 1) : p = q3 :=
    S3 3 (by norm_num) (by decide) (by decide) p hp q3 hq3P hd hq3_div3
  -- Step 3: q3 < 60 and q3 ∈ [59, 11, 23, 47]
  have hq3_lt60 : q3 < 60 := by
    by_contra hge
    have not_in_lt60 {r : ℕ} (hr3 : 3 ∣ r + 1) (hrlt : r < 60) : r ∉ P := fun hrP => by
      have eq := uniq_q3 hrP hr3
      omega
    have no11 := not_in_lt60 (r := 11) (by decide) (by decide)
    have no17 := not_in_lt60 (r := 17) (by decide) (by decide)
    have no23 := not_in_lt60 (r := 23) (by decide) (by decide)
    have no29 := not_in_lt60 (r := 29) (by decide) (by decide)
    have no47 := not_in_lt60 (r := 47) (by decide) (by decide)
    have no53 := not_in_lt60 (r := 53) (by decide) (by decide)
    have no59 := not_in_lt60 (r := 59) (by decide) (by decide)
    refine ShortFrontier.refute_q3_lt60 C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp7 => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact table_fin7_lt60 ⟨p, hp7⟩ (hP p hp).1 (hP p hp).2 (by rintro rfl; exact no5 hp)
  have no29 : 29 ∉ P := by
    intro p29
    have ne29 {r : ℕ} (hr3 : 3 ∣ r + 1) (hne : r ≠ 29) : r ∉ P := fun hrP =>
      hne (S3 3 (by norm_num) (by decide) (by decide) r hrP 29 p29 hr3 (by decide))
    have no11 := ne29 (r := 11) (by decide) (by decide)
    have no17 := ne29 (r := 17) (by decide) (by decide)
    have no23 := ne29 (r := 23) (by decide) (by decide)
    have no47 := ne29 (r := 47) (by decide) (by decide)
    have no53 := ne29 (r := 53) (by decide) (by decide)
    have no59 := ne29 (r := 59) (by decide) (by decide)
    refine ShortFrontier.refute_no29 C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp7 => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact table_fin7_29 ⟨p, hp7⟩ (hP p hp).1 (hP p hp).2 (by rintro rfl; exact no5 hp)
  have hq3_cand : q3 ∈ ([59, 11, 23, 29, 41, 47] : List ℕ) := by
    have hno9 : ¬ 9 ∣ q3 + 1 := S6 3 (by norm_num) (by decide) (by decide) q3 hq3P
    have hb : (q3 != 2 && q3 != 5 && (q3 + 1) % 3 == 0 && (q3 + 1) % 9 != 0) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨⟨⟨(hP q3 hq3P).2, by rintro rfl; exact no5 hq3P⟩, Nat.mod_eq_zero_of_dvd hq3_div3⟩,
        fun h9 => hno9 (Nat.dvd_of_mod_eq_zero h9)⟩
    exact table_q3_lt60 ⟨q3, hq3_lt60⟩ (hP q3 hq3P).1 hb
  have hq3_four : q3 ∈ ([59, 11, 23, 47] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3_cand ⊢
    rcases hq3_cand with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hq3P no29
    · exact absurd hq3P no41
    · exact Or.inr (Or.inr (Or.inr rfl))
  -- Step 4: Binary source obstruction for primes p ≡ 2 (mod 3), p ≠ 5
  have hno_bin_mod3 (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2) (hp5 : p ≠ 5) :
      ¬ p ∣ 2 ^ a + 1 := by
    intro hpb
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : (2 ^ a + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hpb
      have : 2 ^ a % 2 = 0 := Nat.pow_dvd_pow 2 (by omega : 1 ≤ a) |> Nat.mod_eq_zero_of_dvd
      omega
    have hpP : p ∈ P := S2 p hp hp2 (notCore hp5) hpb
    have hp_div3 : 3 ∣ p + 1 := by omega
    have heq := uniq_q3 hpP hp_div3
    subst p
    exact not_dvd_q3_bin hm4 hq3_four hpb
  -- Step 5: Sieve consequences on a (2657 ∣ a ∨ 2659 ∣ a, 5314 ≤ a, square-freeness)
  have hsieve3593 (q : ℕ) (hq : q.Prime) (hqle : q ≤ 3593) (hqa : q ∣ a) :
      q ∈ ({2, 2657, 2659} : Finset ℕ) := by
    by_cases hlt7 : q < 7
    · rcases table_fin7_primes ⟨q, hlt7⟩ hq with rfl | rfl | rfl
      · simp
      · exact absurd hqa h3a
      · exact absurd hqa h5a
    by_cases hle2557 : q ≤ 2557
    · exact absurd hqa (h2557 q hq (by omega) hle2557)
    by_cases hmem : q ∈ ([2657, 2659] : List ℕ)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> simp
    have hnotR : q ∉ ([1871, 2557, 2657, 2659] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      omega
    exact absurd hqa (hR q hq (by omega) hqle hnotR)
  have h2657_or_2659 : 2657 ∣ a ∨ 2659 ∣ a := by
    obtain ⟨q, hq, hgt, hle, hqa⟩ := hex
    have hm := hsieve3593 q hq hle hqa
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · omega
    · exact Or.inl hqa
    · exact Or.inr hqa
  have h5314 : 5314 ≤ a := by
    have h2a : 2 ∣ a := by omega
    rcases h2657_or_2659 with hd | hd
    · have hmul : 2 * 2657 ∣ a := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2a hd
      exact le_trans (by decide : 5314 ≤ 2 * 2657) (Nat.le_of_dvd (by omega) hmul)
    · have hmul : 2 * 2659 ∣ a := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2a hd
      exact le_trans (by decide : 5314 ≤ 2 * 2659) (Nat.le_of_dvd (by omega) hmul)
  have hno_sq_2657 : ¬ 2657 ^ 2 ∣ a := by
    intro hsq
    have hdiv : 2 ^ (2 * 2657 ^ 2) + 1 ∣ 2 ^ a + 1 :=
      tpd (mod_of_dvd_two_mod_four hsq (by decide) hm4)
    have hC : 28238597 ∣ 2 ^ a + 1 := dvd_sq_2657.trans hdiv
    obtain ⟨p, hp, hpC, hp3⟩ := exists_prime_mod3 28238597 (by decide)
    have hp5 : p ≠ 5 := by
      rintro rfl
      exact (by decide : ¬ 5 ∣ 28238597) hpC
    exact hno_bin_mod3 p hp hp3 hp5 (hpC.trans hC)
  have hno_sq_2659 : ¬ 2659 ^ 2 ∣ a := by
    intro hsq
    have hdiv : 2 ^ (2 * 2659 ^ 2) + 1 ∣ 2 ^ a + 1 :=
      tpd (mod_of_dvd_two_mod_four hsq (by decide) hm4)
    have hC : 1640305193 ∣ 2 ^ a + 1 := dvd_sq_2659.trans hdiv
    obtain ⟨p, hp, hpC, hp3⟩ := exists_prime_mod3 1640305193 (by decide)
    have hp5 : p ≠ 5 := by
      rintro rfl
      exact (by decide : ¬ 5 ∣ 1640305193) hpC
    exact hno_bin_mod3 p hp hp3 hp5 (hpC.trans hC)
  have hmod3_other (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
      (hp3 : p ≠ 3) (hpq3 : p ≠ q3) : p % 3 = 1 := by
    have hpP : p ∈ P := memP_of_dvd hp hp2 hp5 hpn
    have hnd3 : ¬ 3 ∣ p := fun hd => hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd).symm
    have hnd_succ : ¬ 3 ∣ p + 1 := fun hd => hpq3 (uniq_q3 hpP hd)
    omega
  have h3n : 3 ∣ n := dvd_of_memP p3
  have h79n : 79 ∣ n := dvd_of_memP p79
  have h157n : 157 ∣ n := dvd_of_memP p157
  have h313n : 313 ∣ n := dvd_of_memP p313
  have hq3n : q3 ∣ n := dvd_of_memP hq3P
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3_four
  rcases hq3_four with rfl | rfl | rfl | rfl
  · exact le_trans (h1 n hn hS he h5314 hm4 h3a h5a h27 h2657_or_2659 hno_sq_2657 hno_sq_2659 hsieve3593 hno_bin_mod3 h3n h79n h157n h313n hq3n hmod3_other) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (h2 n hn hS he h5314 hm4 h3a h5a h27 h2657_or_2659 hno_sq_2657 hno_sq_2659 hsieve3593 hno_bin_mod3 h3n h79n h157n h313n hq3n hmod3_other) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (h3 n hn hS he h5314 hm4 h3a h5a h27 h2657_or_2659 hno_sq_2657 hno_sq_2659 hsieve3593 hno_bin_mod3 h3n h79n h157n h313n hq3n hmod3_other) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (h4_hyp n hn hS he h5314 hm4 h3a h5a h27 h2657_or_2659 hno_sq_2657 hno_sq_2659 hsieve3593 hno_bin_mod3 h3n h79n h157n h313n hq3n hmod3_other) (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H1_R1_H2_R1
