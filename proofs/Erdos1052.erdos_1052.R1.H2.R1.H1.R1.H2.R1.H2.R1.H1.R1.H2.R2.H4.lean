import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R2.H4

Hypothesis H4 of the reduction: n unitary perfect, 5 the only repeated odd prime, 5^4 exactly
dividing n, m = padicValNat 2 n = 2 mod 4, m >= 1202, 3, 7, 19 divide n, and the unique simple
prime q3 = 2 mod 3 of n other than 5 (the supplier of the factor 3) is one of the 16 primes
101, 113, ..., 317.  No such n exists (so A = 127 works).

Proof.  For q3 = 149 the successors 80, 20, 150 of 79, 19, 149 together with 5 | 2^m + 1 carry
five factors 5, one more than 5^4 allows.  For each of the other 15 values the start frame
X = [q3, 19, 7, 3, 313, 157, 79], Y = [11, 5] is closed by a certified frontier search: every
branch ends with a product above 2 or a Graham path-weight bound below 2.  (11 is not a prime of n
because 11 = 2 mod 3 and 11 is none of 2, 3, 5, q3.)  The sieve hypotheses on m are not used.

The checker (Sections 1 to 6: `Frame`, `chk`, `Ctx`, `Frame.Holds`, `extend_holds`, `up_kill`,
`low_kill`, `chk_sound`) and `led_of_sub` are copied without change from the merged proof of the
sibling step
  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean
(namespace OMA.P_Erdos1052_z5_e4_H1 there; that step is the case 3 | m or 5 | m).  The checker
never uses a hypothesis on the divisors of m.  New here: `base`, `frame_holds`, `close`, the 15
start frames with their search trees, and the step proof.
-/

namespace OMA.S3_Erdos1052_z5_e4_H2_R2_H4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le
  B_step B_anti B_nonneg one_add_le_B two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four kill_v5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (five_dvd_two_pow_add_one)

-- Section 1. Zero-allocation kernel-primitive checker.

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def smallPrimes : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499]

def mersennes : List ℕ :=
  [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def memL (v : ℕ) : List ℕ → Bool
  | [] => false
  | a :: t => Nat.beq a v || memL v t

def hasFactor (v : ℕ) : List ℕ → Bool
  | [] => false
  | f :: t => (Nat.blt 1 f && Nat.blt f v && Nat.beq (v % f) 0) || hasFactor v t

def filterO (y1 : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: t => if Nat.beq (y1 % c) 0 then filterO y1 t else c :: filterO y1 t

def v5 (n : ℕ) : ℕ :=
  if Nat.beq (n % 125) 0 then 3
  else if Nat.beq (n % 25) 0 then 2
  else if Nat.beq (n % 5) 0 then 1
  else 0

def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  Nat.ble N' v ||
  (Nat.blt 7 v && Nat.blt 1 (Nat.gcd v 105)) ||
  (Nat.blt 47 v && Nat.blt 1 (Nat.gcd v 307444891294245705)) ||
  (Nat.blt 499 v && Nat.blt 1 (Nat.gcd v 62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445)) ||
  hasFactor v F || memL v X || memL v Y

def findMersenne (X Y : List ℕ) (N : ℕ) : List ℕ → ℕ
  | [] => if Nat.ble 2305843009213693952 N then N else 2305843009213693952
  | m :: t => if Nat.ble N m && !(memL m X) && !(memL m Y) then m else findMersenne X Y N t

def nextMersenne (X Y : List ℕ) (N : ℕ) : ℕ :=
  findMersenne X Y N mersennes

def openNum (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | c :: t =>
      let b := 2 * c - 1
      ((if Nat.ble N b then b else N) + 1) * openNum N t

def openDen (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | c :: t =>
      let b := 2 * c - 1
      ((if Nat.ble N b then b else N) - 1) * openDen N t

structure Frame where
  X : List ℕ
  Y : List ℕ
  O : List ℕ
  sp : ℕ
  xp : ℕ
  ll : ℕ
  N : ℕ

def Frame.setN (f : Frame) (N' : ℕ) : Frame :=
  { f with N := N' }

def Frame.incl (f : Frame) (y : ℕ) : Frame :=
  {
    X := y :: f.X
    Y := f.Y
    O := y :: filterO (y + 1) f.O
    sp := f.sp * (y + 1)
    xp := f.xp * y
    ll := f.ll - v5 (y + 1)
    N := f.N
  }

def Frame.excl (f : Frame) (y : ℕ) : Frame :=
  { f with Y := y :: f.Y }

def checkJ (f : Frame) (F : List ℕ) (N' d : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
      let w := 5 ^ j * d
      (Nat.blt f.N w || candOk f.X f.Y F N' (2 ^ (Nat.log2 (f.N / w) + 1) * w - 1)) &&
      checkJ f F N' d j

def checkSubProds (f : Frame) (F : List ℕ) (N' : ℕ) : List ℕ → ℕ → Bool
  | [], d => checkJ f F N' d (f.ll + 1)
  | c :: t, d =>
      checkSubProds f F N' t d &&
      (Nat.blt f.N (c * d) || checkSubProds f F N' t (c * d))

def winOk (f : Frame) (F : List ℕ) (N' : ℕ) : Bool :=
  Nat.blt N' (2 * f.N) && checkSubProds f F N' f.O 1

def upOk (f : Frame) : Bool :=
  Nat.ble (1250 * f.xp) (626 * f.sp)

def lowOk (f : Frame) : Bool :=
  Nat.ble 5 f.N &&
    let M := nextMersenne f.X f.Y f.N
    let mz := if Nat.ble 9 f.N then f.N else 9
    Nat.blt (213016761692507478128072504252286900372082 * f.sp * (M + 1) * openNum f.N f.O * (mz + 1) ^ f.ll)
      (425352958651173079329218259289710264320000 * f.xp * (M - 3) * openDen f.N f.O * (mz - 1) ^ f.ll)

inductive T where
  | u : T
  | l : T
  | e : T → T
  | d : List ℕ → T → T
  | s : ℕ → T → T → T
  | b : ℕ → List ℕ → T → T → T

def chk : T → Frame → Bool
  | T.u, f => upOk f
  | T.l, f => lowOk f
  | T.e t, f =>
      let N' := 2 * f.N - 1
      winOk f [] N' && chk t (f.setN N')
  | T.d F t, f =>
      let N' := 2 * f.N - 1
      winOk f F N' && chk t (f.setN N')
  | T.s p t1 t2, f =>
      (Nat.beq p f.N || winOk f [] p) &&
        let f' := f.setN p
        !(memL p f'.X) && Nat.ble (v5 (p + 1)) f'.ll &&
        chk t1 (f'.incl p) && chk t2 (f'.excl p)
  | T.b p F t1 t2, f =>
      (Nat.beq p f.N || winOk f F p) &&
        let f' := f.setN p
        !(memL p f'.X) && Nat.ble (v5 (p + 1)) f'.ll &&
        chk t1 (f'.incl p) && chk t2 (f'.excl p)

-- Section 2. Context and frame invariant.

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hm : 128 ≤ m

def Frame.Holds (P : Finset ℕ) (f : Frame) : Prop :=
  (∀ x ∈ f.X, x ∈ P) ∧
  f.X.Nodup ∧
  (∀ y ∈ f.Y, y ∉ P) ∧
  (∀ p ∈ P, p < f.N → p ∈ f.X) ∧
  (∀ c ∈ f.O, c ∈ f.X) ∧
  f.O.Nodup ∧
  (∀ c ∈ f.X, (∀ x ∈ f.X, ¬ c ∣ x + 1) → (∃ p ∈ P, c ∣ p + 1) → c ∈ f.O) ∧
  f.sp = succProd f.X ∧
  f.xp = f.X.prod ∧
  (∀ T : Finset ℕ, T ⊆ P → (∀ q ∈ T, q ∉ f.X) → ¬ 5 ^ (f.ll + 1) ∣ ∏ q ∈ T, (q + 1))

-- Section 3. Elementary lemmas.

private theorem memL_eq_true (v : ℕ) : ∀ l : List ℕ, memL v l = true ↔ v ∈ l
  | [] => by simp [memL]
  | a :: t => by
    simp only [memL, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, memL_eq_true v t]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

private theorem mem_filterO (y1 : ℕ) : ∀ (l : List ℕ) (c : ℕ), c ∈ filterO y1 l ↔ c ∈ l ∧ ¬ c ∣ y1
  | [], _ => by simp [filterO]
  | a :: t, c => by
    unfold filterO
    by_cases hd : a ∣ y1
    · have hbeq : Nat.beq (y1 % a) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
      rw [hbeq, if_pos rfl, mem_filterO y1 t c]
      constructor
      · intro h; exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · intro ⟨hm, hnd⟩
        rcases List.mem_cons.mp hm with rfl | ht
        · exact absurd hd hnd
        · exact ⟨ht, hnd⟩
    · have hbeq : Nat.beq (y1 % a) 0 = false := by
        cases h : Nat.beq (y1 % a) 0
        · rfl
        · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) hd
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_filterO y1 t c]
      constructor
      · rintro (rfl | ⟨ht, hnd⟩)
        · exact ⟨Or.inl rfl, hd⟩
        · exact ⟨Or.inr ht, hnd⟩
      · rintro ⟨rfl | ht, hnd⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, hnd⟩

private theorem nodup_filterO (y1 : ℕ) : ∀ l : List ℕ, l.Nodup → (filterO y1 l).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hn => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    unfold filterO
    split_ifs
    · exact nodup_filterO y1 t ht
    · exact List.nodup_cons.mpr ⟨fun h => ha ((mem_filterO y1 t a).mp h).1, nodup_filterO y1 t ht⟩

private theorem v5_dvd (n : ℕ) : 5 ^ v5 n ∣ n := by
  unfold v5
  split_ifs with h1 h2 h3
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h1)
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h2)
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h3)
  · simp

private theorem incl_holds {P : Finset ℕ} {f : Frame} (h : f.Holds P) (y : ℕ)
    (hyP : y ∈ P) (hyX : y ∉ f.X) (hyll : v5 (y + 1) ≤ f.ll) : (f.incl y).Holds P := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  dsimp only [Frame.Holds, Frame.incl]
  refine ⟨?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact hXP x hx
  · intro p hp hpN
    exact List.mem_cons_of_mem _ (hcl p hp hpN)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hOX c ((mem_filterO (y + 1) f.O c).mp hc).1)
  · refine List.nodup_cons.mpr ⟨fun hyO => hyX (hOX y ((mem_filterO (y + 1) f.O y).mp hyO).1), nodup_filterO _ _ hOn⟩
  · intro c hc hno hex
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ((mem_filterO (y + 1) f.O c).mpr ⟨?_, hno y List.mem_cons_self⟩)
      exact hOcov c hc (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hex
  · simp [succProd, hsp, mul_comm]
  · simp [hxp, mul_comm]
  · intro T hTP hTX hdvd
    have hyT : y ∉ T := fun h => hTX y h List.mem_cons_self
    have hTsub : insert y T ⊆ P := Finset.insert_subset hyP hTP
    have hTX' : ∀ q ∈ insert y T, q ∉ f.X := fun q hq => by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hyX
      · exact fun h => hTX q hq (List.mem_cons_of_mem _ h)
    have hmul := Nat.mul_dvd_mul (v5_dvd (y + 1)) hdvd
    rw [← pow_add, show v5 (y + 1) + (f.ll - v5 (y + 1) + 1) = f.ll + 1 by omega,
      ← Finset.prod_insert (f := fun q => q + 1) hyT] at hmul
    exact hled (insert y T) hTsub hTX' hmul

private theorem excl_holds {P : Finset ℕ} {f : Frame} (h : f.Holds P) (y : ℕ)
    (hyP : y ∉ P) : (f.excl y).Holds P := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  dsimp only [Frame.Holds, Frame.excl]
  refine ⟨hXP, hXn, ?_, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hyP
  · exact hY x hx

private theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

private theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w)
    (h1 : N < t) (h2 : t < 2 * N) : 2 ^ (Nat.log2 (N / w) + 1) * w = t := by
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

-- Section 4. Window extension.

private theorem not_prime_of_hasFactor {v : ℕ} (hv : v.Prime) :
    ∀ L : List ℕ, hasFactor v L = true → False
  | [], h => by simp [hasFactor] at h
  | f :: t, h => by
    simp only [hasFactor, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    rcases h with ⟨⟨hf1, hfv⟩, hmod⟩ | ht
    · rcases (Nat.dvd_prime hv).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · exact not_prime_of_hasFactor hv t ht

private theorem le_of_prime_dvd_prod {v B : ℕ} (hv : v.Prime) :
    ∀ L : List ℕ, (∀ x ∈ L, 0 < x ∧ x ≤ B) → v ∣ L.prod → v ≤ B
  | [], _, h => by
      rw [List.prod_nil, Nat.dvd_one] at h
      exact absurd h hv.ne_one
  | x :: t, hL, h => by
      rw [List.prod_cons] at h
      rcases hv.dvd_mul.mp h with hx | ht
      · exact (Nat.le_of_dvd (hL x List.mem_cons_self).1 hx).trans (hL x List.mem_cons_self).2
      · exact le_of_prime_dvd_prod hv t (fun y hy => hL y (List.mem_cons_of_mem _ hy)) ht

private theorem not_prime_of_gcd {v P B : ℕ} (hv : v.Prime) (hB : B < v)
    (L : List ℕ) (hP : P = L.prod) (hL : ∀ x ∈ L, 0 < x ∧ x ≤ B) (hg : 1 < Nat.gcd v P) : False := by
  rcases (Nat.dvd_prime hv).mp (Nat.gcd_dvd_left v P) with h1 | hEq
  · omega
  · have hle := le_of_prime_dvd_prod hv L hL (hP ▸ hEq ▸ Nat.gcd_dvd_right v P)
    omega

private theorem hM7 : (105 : ℕ) = ([3, 5, 7] : List ℕ).prod := by decide +kernel
private theorem hL7 : ∀ x ∈ ([3, 5, 7] : List ℕ), 0 < x ∧ x ≤ 7 := by decide
private theorem hM47 : (307444891294245705 : ℕ) = ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).prod := by decide +kernel
private theorem hL47 : ∀ x ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ), 0 < x ∧ x ≤ 47 := by decide
private theorem hM499 : (62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445 : ℕ) = smallPrimes.prod := by decide +kernel
private theorem hL499 : ∀ x ∈ smallPrimes, 0 < x ∧ x ≤ 499 := by decide

private theorem checkJ_spec (f : Frame) (F : List ℕ) (N' d : ℕ) :
    ∀ (k j : ℕ), checkJ f F N' d k = true → j < k →
      f.N < 5 ^ j * d ∨ candOk f.X f.Y F N' (2 ^ (Nat.log2 (f.N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1) = true
  | 0, _, _, hj => by omega
  | k + 1, j, hchk, hj => by
    simp only [checkJ, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hchk
    by_cases hjk : j = k
    · subst hjk; exact hchk.1
    · exact checkJ_spec f F N' d k j hchk.2 (by omega)

private theorem checkSubProds_spec (f : Frame) (F : List ℕ) (N' : ℕ) :
    ∀ (l : List ℕ) (acc d : ℕ), (∀ c ∈ l, c.Prime) →
      checkSubProds f F N' l acc = true → d ∣ l.prod →
      f.N < d * acc ∨ checkJ f F N' (d * acc) (f.ll + 1) = true
  | [], acc, d, _, hchk, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd, one_mul]
    exact Or.inr hchk
  | c :: t, acc, d, hl, hchk, hd => by
    simp only [checkSubProds, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hchk
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ t.prod := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
      have hd'pos : 0 < d' := Nat.pos_of_dvd_of_pos hd' (List.prod_pos fun x hx => (ht x hx).pos)
      rcases hchk.2 with hgt | hsub
      · left
        have h1 : c * acc ≤ d' * (c * acc) := Nat.le_mul_of_pos_left _ hd'pos
        have h2 : d' * (c * acc) = c * d' * acc := by ring
        omega
      · have hres := checkSubProds_spec f F N' t (c * acc) d' ht hsub hd'
        rwa [show d' * (c * acc) = c * d' * acc by ring] at hres
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact checkSubProds_spec f F N' t acc d ht hchk.1 (Nat.Coprime.dvd_of_dvd_mul_right hcop hd)

private theorem extend_holds {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {f : Frame}
    (h : f.Holds P) (F : List ℕ) (N' : ℕ) (hchk : winOk f F N' = true) : (f.setN N').Holds P := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  dsimp only [Frame.Holds, Frame.setN]
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_, hOX, hOn, hOcov, hsp, hxp, hled⟩
  by_cases hpN : p < f.N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, Nat.blt_eq] at hchk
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
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ f.O := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ f.X := hcl c hcP (by omega)
    refine hOcov c hcX (fun x hx hcx => ?_) ⟨p, hp, hcp⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ f.O.prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hchkJ := checkSubProds_spec f F N' f.O 1 d
    (fun c hc => (C.hP c (hXP c (hOX c hc))).1) hall hdD
  rw [mul_one] at hchkJ
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < f.ll + 1 := by
    by_contra hj
    have h1 : 5 ^ (f.ll + 1) ∣ ∏ q ∈ ({p} : Finset ℕ), (q + 1) := by
      rw [Finset.prod_singleton]
      exact (pow_dvd_pow 5 (by omega)).trans hjdvd
    exact hled {p} (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX) h1
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ f.N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  rcases hchkJ with hNd | hchkJ
  · have hd_le : d ≤ 5 ^ j * d := Nat.le_mul_of_pos_left d (by positivity)
    omega
  rcases checkJ_spec f F N' d (f.ll + 1) j hchkJ hjL with hlt | h1
  · omega
  · have hv : 2 ^ (Nat.log2 (f.N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, memL_eq_true] at h1
    rcases h1 with (((((h1 | ⟨hb, hg⟩) | ⟨hb, hg⟩) | ⟨hb, hg⟩) | h1) | h1) | h1
    · omega
    · exact not_prime_of_gcd hpp hb [3, 5, 7] hM7 hL7 hg
    · exact not_prime_of_gcd hpp hb [3,5,7,11,13,17,19,23,29,31,37,41,43,47] hM47 hL47 hg
    · exact not_prime_of_gcd hpp hb smallPrimes hM499 hL499 hg
    · exact not_prime_of_hasFactor hpp F h1
    · exact hpX h1
    · exact hY p h1 hp

-- Section 5. Mersenne-tight lower bound and upper contradiction.

private theorem not_prime_of_dvd {a b : ℕ} (ha : 1 < a) (hab : a < b) (hd : a ∣ b) : ¬ b.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem not_prime_mersenne_even {k : ℕ} (hk : 4 ≤ k) (he : k % 2 = 0) : ¬ (2 ^ k - 1).Prime := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
  have h4 : ∀ n : ℕ, 4 ^ n % 3 = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have h3 : 3 ∣ 2 ^ (2 * t) - 1 := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have hmod := h4 t
    have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hlt : 3 < 2 ^ (2 * t) - 1 := by
    have : 2 ^ 4 ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact not_prime_of_dvd (by norm_num) hlt h3

private theorem mersenne_mem_of_lt_62 {k : ℕ} (hk : k < 62) (hp : (2 ^ k - 1).Prime) :
    2 ^ k - 1 ∈ mersennes := by
  by_cases he : k % 2 = 0 ∧ 4 ≤ k
  · exact absurd hp (not_prime_mersenne_even he.2 he.1)
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨ k = 21 ∨ k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29 ∨ k = 31 ∨ k = 33 ∨ k = 35 ∨ k = 37 ∨ k = 39 ∨ k = 41 ∨ k = 43 ∨ k = 45 ∨ k = 47 ∨ k = 49 ∨ k = 51 ∨ k = 53 ∨ k = 55 ∨ k = 57 ∨ k = 59 ∨ k = 61 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hp
  · norm_num at hp
  · decide
  · decide
  · decide
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 23) (by norm_num) (by norm_num) (by norm_num))
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · decide
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 233) (by norm_num) (by norm_num) (by norm_num))
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 223) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 13367) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 431) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 2351) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 127) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 6361) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 179951) (by norm_num) (by norm_num) (by norm_num))
  · decide

private theorem findMersenne_ge (X Y : List ℕ) (N : ℕ) : ∀ l : List ℕ, N ≤ findMersenne X Y N l
  | [] => by
    unfold findMersenne
    split_ifs with h
    · exact le_rfl
    · have : ¬ 2305843009213693952 ≤ N := fun hle => h (Nat.ble_eq.mpr hle)
      omega
  | m :: t => by
    unfold findMersenne
    split_ifs with h
    · simp only [Bool.and_eq_true, Nat.ble_eq] at h
      exact h.1.1
    · exact findMersenne_ge X Y N t

private theorem nextMersenne_ge (X Y : List ℕ) (N : ℕ) : N ≤ nextMersenne X Y N :=
  findMersenne_ge X Y N mersennes

private theorem findMersenne_le_mem (X Y : List ℕ) (N q : ℕ) (hqN : N ≤ q) (hqX : q ∉ X) (hqY : q ∉ Y) :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) → q ∈ l → findMersenne X Y N l ≤ q
  | [], _, hq => by simp at hq
  | m :: t, hs, hq => by
    unfold findMersenne
    split_ifs with h
    · rcases List.mem_cons.mp hq with rfl | hqt
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs).1 q hqt
    · rcases List.mem_cons.mp hq with rfl | hqt
      · exfalso
        apply h
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq]
        refine ⟨⟨hqN, ?_⟩, ?_⟩
        · cases hm : memL q X
          · rfl
          · exact absurd ((memL_eq_true q X).mp hm) hqX
        · cases hm : memL q Y
          · rfl
          · exact absurd ((memL_eq_true q Y).mp hm) hqY
      · exact findMersenne_le_mem X Y N q hqN hqX hqY t (List.pairwise_cons.mp hs).2 hqt

private theorem findMersenne_le_big (X Y : List ℕ) (N q : ℕ) (hqN : N ≤ q) (hqbig : 2305843009213693952 ≤ q) :
    ∀ l : List ℕ, (∀ m ∈ l, m ≤ 2305843009213693951) → findMersenne X Y N l ≤ q
  | [], _ => by
    unfold findMersenne
    split_ifs <;> omega
  | m :: t, hle => by
    unfold findMersenne
    split_ifs
    · exact (hle m List.mem_cons_self).trans (by omega)
    · exact findMersenne_le_big X Y N q hqN hqbig t (fun x hx => hle x (List.mem_cons_of_mem _ hx))

private theorem nextMersenne_le {X Y : List ℕ} {N q : ℕ} (hq : q.Prime) (hqN : N ≤ q)
    (hqX : q ∉ X) (hqY : q ∉ Y) (hpow : ∃ k, q + 1 = 2 ^ k) : nextMersenne X Y N ≤ q := by
  obtain ⟨k, hk⟩ := hpow
  have hqeq : q = 2 ^ k - 1 := by omega
  by_cases hk62 : k < 62
  · have hmem : q ∈ mersennes := hqeq ▸ mersenne_mem_of_lt_62 hk62 (hqeq ▸ hq)
    have hsort : mersennes.Pairwise (· ≤ ·) := by decide
    exact findMersenne_le_mem X Y N q hqN hqX hqY mersennes hsort hmem
  · have hbig : 2305843009213693952 ≤ q := by
      have h1 : 2 ^ 62 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1
      omega
    have hle : ∀ m ∈ mersennes, m ≤ 2305843009213693951 := by decide
    exact findMersenne_le_big X Y N q hqN hbig mersennes hle

private theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

private theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

private theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {f : Frame}
    (h : f.Holds P) (hchk : upOk f = true) : False := by
  obtain ⟨hXP, hXn, -, -, -, -, -, hsp, hxp, -⟩ := h
  simp only [upOk, Nat.ble_eq] at hchk
  rw [hsp, hxp] at hchk
  have hF : f.X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ f.X.toFinset, p ≤ ∏ p ∈ P \ f.X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ f.X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd f.X := by
    unfold succProd
    exact List.prod_pos fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ f.X.toFinset, p) * f.X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * succProd f.X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ f.X.toFinset, p) * f.X.prod)
        = 2 ^ m * ((∏ p ∈ P \ f.X.toFinset, p) * (1250 * f.X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * (626 * succProd f.X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * (626 * succProd f.X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * succProd f.X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

private theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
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

private theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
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

private theorem if_ble_eq_max (a b : ℕ) : (if Nat.ble a b then b else a) = max a b := by
  split_ifs with h
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm
  · have : ¬ a ≤ b := fun hab => h (Nat.ble_eq.mpr hab)
    exact (max_eq_left (by omega)).symm

private theorem openDen_pos (N : ℕ) (hN : 5 ≤ N) : ∀ O : List ℕ, 0 < openDen N O
  | [] => by simp [openDen]
  | c :: t => by
    rw [openDen, if_ble_eq_max]
    exact Nat.mul_pos (by omega) (openDen_pos N hN t)

private theorem open_prod_eq (N : ℕ) (hN : 5 ≤ N) : ∀ O : List ℕ, O.Nodup →
    ∏ c ∈ O.toFinset, (((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1) =
      (openNum N O : ℚ) / (openDen N O : ℚ)
  | [], _ => by simp [openNum, openDen]
  | c :: t, hn => by
    obtain ⟨hc, ht⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hc), open_prod_eq N hN t ht]
    rw [openNum, openDen, if_ble_eq_max]
    have h1 : 1 ≤ max N (2 * c - 1) := by omega
    have hsub : ((max N (2 * c - 1) - 1 : ℕ) : ℚ) = ((max N (2 * c - 1) : ℕ) : ℚ) - 1 :=
      Nat.cast_sub h1
    have hpos1 : (0 : ℚ) < ((max N (2 * c - 1) : ℕ) : ℚ) - 1 := by
      have : (5 : ℚ) ≤ (max N (2 * c - 1) : ℕ) := by exact_mod_cast (by omega : 5 ≤ max N (2 * c - 1))
      linarith
    have hpos2 : (0 : ℚ) < (openDen N t : ℚ) := by exact_mod_cast openDen_pos N hN t
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub]
    field_simp

private theorem one_le_finset_prod {α : Type*} {s : Finset α} {f : α → ℚ}
    (h1 : ∀ x ∈ s, (1 : ℚ) ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1a := h1 a (Finset.mem_insert_self a t)
    have h1t := ih fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    nlinarith

private theorem prod_le_prod_of_subset_one_le {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, (1 : ℚ) ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hs0 : (0 : ℚ) ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (h1 x (hst hx))
  have hdiff : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x := one_le_finset_prod fun x hx => h1 x (Finset.sdiff_subset hx)
  rw [← Finset.prod_sdiff hst]
  calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right hdiff hs0

private theorem final_ineq {S Pi M ON OD mz ll : ℕ}
    (hM : 5 ≤ M) (hPi : 0 < Pi) (hOD : 0 < OD) (hmz : 5 ≤ mz)
    (h : 213016761692507478128072504252286900372082 * S * (M + 1) * ON * (mz + 1) ^ ll <
      425352958651173079329218259289710264320000 * Pi * (M - 3) * OD * (mz - 1) ^ ll) :
    (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
      ((ON : ℚ) / OD) * (((mz : ℚ) + 1) / ((mz : ℚ) - 1)) ^ ll *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) < 2 := by
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  have hM3 : ((M - 3 : ℕ) : ℚ) = (M : ℚ) - 3 := Nat.cast_sub (by omega)
  have hmz1 : ((mz - 1 : ℕ) : ℚ) = (mz : ℚ) - 1 := Nat.cast_sub (by omega)
  push_cast at hq
  rw [hM3, hmz1] at hq
  have hMpos : (0 : ℚ) < (M : ℚ) - 3 := by
    have : (5 : ℚ) ≤ M := by exact_mod_cast hM
    linarith
  have hmzpos : (0 : ℚ) < (mz : ℚ) - 1 := by
    have : (5 : ℚ) ≤ mz := by exact_mod_cast hmz
    linarith
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hODq : (0 : ℚ) < OD := by exact_mod_cast hOD
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
      ((ON : ℚ) / OD) * (((mz : ℚ) + 1) / ((mz : ℚ) - 1)) ^ ll *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) =
      (213016761692507478128072504252286900372082 * S * (M + 1) * ON * ((mz : ℚ) + 1) ^ ll) /
        ((425352958651173079329218259289710264320000 / 2 : ℚ) * Pi * ((M : ℚ) - 3) * OD * ((mz : ℚ) - 1) ^ ll) := by
    rw [div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

private theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {f : Frame}
    (h : f.Holds P) (hchk : lowOk f = true) : False := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  simp only [lowOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  rw [hsp, hxp] at hnum
  have hmz_eq : (if 9 ≤ f.N then f.N else 9) = max f.N 9 := by split_ifs <;> omega
  rw [hmz_eq] at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hn5 : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ f.X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ f.X), q ∉ f.X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ f.X), f.N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hn5 hcN, C.s1 _ hc hc2 (hn5 hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ f.X), g q ∈ P.filter (fun p => p ∉ f.X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ f.X)).card
    (P.filter (fun p => p ∉ f.X)) rfl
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
  generalize hRdef : (P.filter (fun p => p ∉ f.X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ f.X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ f.X) := fun q hq => by
    rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ f.X) := fun q hq => by
    rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ f.O := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ f.X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine hOcov (g q) hcX (fun x hx hcx => ?_) ⟨q, hqP, (hg q).1⟩
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ) := by
    have hstep1 : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ∏ q ∈ R.filter (fun q => g q ≠ 1),
          (((max f.N (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * g q - 1) : ℕ) : ℚ) - 1) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) fun q hq => ?_
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, -, -, -, h2c⟩ := hgp q (hRP q hqR) h1
      have hqN := hQN q (hRQ q hqR)
      exact B_anti (by omega) (max_le hqN (by omega))
    have hinj : Set.InjOn g ((R.filter (fun q => g q ≠ 1) : Finset ℕ) : Set ℕ) := by
      intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
    have hstep2 : ∏ q ∈ R.filter (fun q => g q ≠ 1),
        (((max f.N (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * g q - 1) : ℕ) : ℚ) - 1) =
        ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
          (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1) :=
      (Finset.prod_image (f := fun c => (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1))
        (fun a ha b hb he => hinj ha hb he)).symm
    have hsub : (R.filter (fun q => g q ≠ 1)).image g ⊆ f.O.toFinset := by
      intro c hc
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      exact List.mem_toFinset.mpr (hA q hqR h1)
    have hstep3 : ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
        (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1) ≤
        ∏ c ∈ f.O.toFinset,
          (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1) := by
      refine prod_le_prod_of_subset_one_le hsub fun c _ => ?_
      have hc2 : (2 : ℚ) ≤ (max f.N (2 * c - 1) : ℕ) := by exact_mod_cast (by omega : 2 ≤ max f.N (2 * c - 1))
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [← open_prod_eq f.N hN5 f.O hOn]
    exact (hstep1.trans_eq hstep2).trans hstep3
  set Bset := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)
  have hBsub : Bset ⊆ P := fun q hq => hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hBX : ∀ q ∈ Bset, q ∉ f.X := fun q hq => hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hcardB : Bset.card ≤ f.ll := by
    by_contra hgt
    have hpow : 5 ^ Bset.card ∣ ∏ q ∈ Bset, (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact hled Bset hBsub hBX ((pow_dvd_pow 5 (by omega : f.ll + 1 ≤ Bset.card)).trans hpow)
  have hmz5 : 5 ≤ max f.N 9 := by omega
  have hBmz : (1 : ℚ) ≤ ((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ) := by
    have : (5 : ℚ) ≤ (max f.N 9 : ℕ) := by exact_mod_cast hmz5
    rw [le_div_iff₀ (by linarith)]; linarith
  have hprodB : ∏ q ∈ Bset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll := by
    have h1 : ∏ q ∈ Bset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ∏ _q ∈ Bset, (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) fun q hq => ?_
      have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hq5 := (Finset.mem_filter.mp hq).2
      have hqN := hQN q (hRQ q hqR)
      have hq2 := two_mul_le (by norm_num) (by norm_num) (C.hP q (hRP q hqR)).1 (C.hP q (hRP q hqR)).2 hq5
      exact B_anti (by omega) (max_le hqN (by omega))
    rw [Finset.prod_const] at h1
    exact h1.trans (pow_le_pow_right₀ hBmz hcardB)
  set Cset := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1)
  have hpowC : ∀ q ∈ Cset, ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
    rw [Finset.mem_singleton] at this
    exact hzq (this ▸ hcd)
  have hM5 : 5 ≤ nextMersenne f.X f.Y f.N := hN5.trans (nextMersenne_ge f.X f.Y f.N)
  have hprodC : ∏ q ∈ Cset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3) := by
    refine tail_bound _ _ (nextMersenne f.X f.Y f.N) rfl (by omega) (fun q hq => ?_) (fun q hq q' hq' hlt => ?_)
    · have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hqP := hRP q hqR
      exact nextMersenne_le (C.hP q hqP).1 (hQN q (hRQ q hqR)) (hQX q (hRQ q hqR))
        (fun hqY => hY q hqY hqP) (hpowC q hq)
    · obtain ⟨k, hk⟩ := hpowC q hq
      obtain ⟨k', hk'⟩ := hpowC q' hq'
      have hkk : k < k' := by
        by_contra hge
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
        omega
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
      rw [pow_succ] at this
      omega
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
      (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
      (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    have hAB0 : (0 : ℚ) ≤ (openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hB0 : (0 : ℚ) ≤ (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll :=
      pow_nonneg (le_trans zero_le_one hBmz) _
    refine mul_le_mul (mul_le_mul hprodA hprodB ?_ hAB0) hprodC ?_ (mul_nonneg hAB0 hB0)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ f.X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ f.X) = f.X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ f.X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list f.X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hfin := final_ineq hM5 (List.prod_pos hXpos) (openDen_pos f.N hN5 f.O) hmz5 hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd f.X : ℚ) / (f.X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd f.X : ℚ) / (f.X.prod : ℚ)) *
        ((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
        (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
        (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)) ≤
        (succProd f.X : ℚ) / (f.X.prod : ℚ) *
          (((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
           (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
           (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3))) :=
      mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd f.X : ℚ) / (f.X.prod : ℚ) *
          (((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
           (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
           (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Recursive tree soundness (no stack copying).

private theorem setN_self (f : Frame) : f.setN f.N = f := rfl

private theorem chk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : T) (f : Frame), chk t f = true → f.Holds P → False
  | T.u, f, h, hf => up_kill C hf h
  | T.l, f, h, hf => low_kill C hf h
  | T.e t, f, h, hf => by
    simp only [chk, Bool.and_eq_true] at h
    exact chk_sound C t (f.setN (2 * f.N - 1)) h.2 (extend_holds C hf [] (2 * f.N - 1) h.1)
  | T.d F t, f, h, hf => by
    simp only [chk, Bool.and_eq_true] at h
    exact chk_sound C t (f.setN (2 * f.N - 1)) h.2 (extend_holds C hf F (2 * f.N - 1) h.1)
  | T.s p t1 t2, f, h, hf => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨hwin, ⟨⟨hpX, hpll⟩, ht1⟩, ht2⟩ := h
    have hpX' : p ∉ (f.setN p).X := fun hm => by
      have := (memL_eq_true p (f.setN p).X).mpr hm
      rw [hpX] at this; exact Bool.false_ne_true this
    have hf' : (f.setN p).Holds P := by
      rcases hwin with heq | hwin
      · rw [heq, setN_self]; exact hf
      · exact extend_holds C hf [] p hwin
    by_cases hpP : p ∈ P
    · exact chk_sound C t1 ((f.setN p).incl p) ht1 (incl_holds hf' p hpP hpX' hpll)
    · exact chk_sound C t2 ((f.setN p).excl p) ht2 (excl_holds hf' p hpP)
  | T.b p F t1 t2, f, h, hf => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨hwin, ⟨⟨hpX, hpll⟩, ht1⟩, ht2⟩ := h
    have hpX' : p ∉ (f.setN p).X := fun hm => by
      have := (memL_eq_true p (f.setN p).X).mpr hm
      rw [hpX] at this; exact Bool.false_ne_true this
    have hf' : (f.setN p).Holds P := by
      rcases hwin with heq | hwin
      · rw [heq, setN_self]; exact hf
      · exact extend_holds C hf F p hwin
    by_cases hpP : p ∈ P
    · exact chk_sound C t1 ((f.setN p).incl p) ht1 (incl_holds hf' p hpP hpX' hpll)
    · exact chk_sound C t2 ((f.setN p).excl p) ht2 (excl_holds hf' p hpP)

-- Section 7. The ledger lemma of the sibling proof and the generic start-frame lemmas.

private theorem led_of_sub {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    {R : ℕ} (hR : R ∣ 2 ^ m + 1) {r k : ℕ} (hRk : 5 ^ r ∣ R)
    {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hXk : 5 ^ k ∣ succProd X)
    (hrk : r + k ≤ 4) :
    ∀ T : Finset ℕ, T ⊆ P → (∀ q ∈ T, q ∉ X) → ¬ 5 ^ (4 - r - k + 1) ∣ ∏ q ∈ T, (q + 1) := by
  intro T hTP hTX hTd
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  have hsub : T ∪ X.toFinset ⊆ P := Finset.union_subset hTP fun x hx => hXP x (List.mem_toFinset.mp hx)
  have hprod : ∏ q ∈ T ∪ X.toFinset, (q + 1) = (∏ q ∈ T, (q + 1)) * succProd X := by
    rw [Finset.prod_union hdisj, succProd_eq hXn]
  have h5all : 5 ^ (4 + 1) ∣ R * (1 + 5 ^ 4) * ∏ q ∈ T ∪ X.toFinset, (q + 1) := by
    rw [hprod]
    have h1 := Nat.mul_dvd_mul hRk (Nat.mul_dvd_mul hTd hXk)
    rw [← pow_add, ← pow_add, show r + (4 - r - k + 1 + k) = 4 + 1 by omega] at h1
    have h2 : R * ((∏ q ∈ T, (q + 1)) * succProd X) ∣ R * (1 + 5 ^ 4) * ((∏ q ∈ T, (q + 1)) * succProd X) :=
      ⟨1 + 5 ^ 4, by ring⟩
    exact h1.trans h2
  exact kill_v5 hP h5 E hR hsub h5all


/-- The context of the checker and the membership dictionary, from the hypotheses common to the
steps of this reduction. -/
private theorem base {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (h4 : padicValNat 2 n % 4 = 2) (h128 : 128 ≤ padicValNat 2 n) :
    ∃ (P : Finset ℕ) (m : ℕ), Ctx P m ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 5 ∉ P ∧
      ((2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p) ∧
      5 ∣ 2 ^ m + 1 ∧ 313 ∈ P ∧ 157 ∈ P ∧ 79 ∈ P ∧ (∀ p ∈ P, ¬ 313 ∣ p + 1) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q ∣ n → q ∈ P) ∧ (∀ q : ℕ, ¬ q ∣ n → q ∉ P) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨hP, h5P, E⟩ := setup hn hS
  rw [he] at E
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ := facts hP (hK5 4) E
  have h313d : 313 ∣ 1 + 5 ^ 4 := by norm_num
  have h313P := S7 313 (by norm_num) (by norm_num) (hn5 (by norm_num)) h313d
  have h157P := S1 157 (by norm_num) (by norm_num) (hn5 (by norm_num)) 313 h313P (by norm_num)
  have h79P := S1 79 (by norm_num) (by norm_num) (hn5 (by norm_num)) 157 h157P (by norm_num)
  have h313lock := S8 313 (by norm_num) (by norm_num) (hn5 (by norm_num)) h313d
  have hE' : (2 ^ padicValNat 2 n + 1) * 626 *
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 625 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), p := by
    have e1 : (1 + 5 ^ 4 : ℕ) = 626 := by norm_num
    have e2 : (5 ^ 4 : ℕ) = 625 := by norm_num
    rw [e1, e2] at E
    exact E
  have C : Ctx ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))) (padicValNat 2 n) :=
    {
      hP := hP
      E := hE'
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hm := h128
    }
  refine ⟨_, _, C, hP, h5P, E, five_dvd_two_pow_add_one h4, h313P, h157P, h79P, h313lock, ?_, ?_⟩
  · intro q hq h2 h5 hd
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors]
    exact ⟨⟨h2, hq, hd, hn0⟩, h5⟩
  · intro q hd hq
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors] at hq
    exact hd hq.1.2.2.1

/-- A start frame holds: `X` are simple primes of `n`, `Y` are not, `3 ∈ X`, every member of `X`
is open (in `O`), or has its source inside `X`, or is 313 (whose source is `1 + 5 ^ 4`), and `k`
factors 5 are used by the successors of `X` (one more by `2 ^ m + 1`). -/
private theorem frame_holds {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h5d : 5 ∣ 2 ^ m + 1) (h313 : ∀ p ∈ P, ¬ 313 ∣ p + 1)
    (X Y O : List ℕ) (k ll : ℕ)
    (hX : ∀ x ∈ X, x ∈ P) (hY : ∀ y ∈ Y, y ∉ P)
    (hXn : X.Nodup) (hOn : O.Nodup) (h3 : 3 ∈ X) (hOX : ∀ c ∈ O, c ∈ X)
    (hcov : ∀ c ∈ X, c ∈ O ∨ (∃ x ∈ X, c ∣ x + 1) ∨ c = 313)
    (hk : 5 ^ k ∣ succProd X) (hll : ll + k = 3) :
    (Frame.mk X Y O (succProd X) X.prod ll 5).Holds P := by
  refine ⟨hX, hXn, hY, ?_, hOX, hOn, ?_, rfl, rfl, ?_⟩
  · intro p hp hp5
    have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    have hp5' : p < 5 := hp5
    have h3' : p = 3 := by
      interval_cases p
      · exact absurd hpp (by norm_num)
      · exact absurd hpp (by norm_num)
      · exact absurd rfl hp2
      · rfl
      · exact absurd hpp (by norm_num)
    rw [h3']
    exact h3
  · intro c hc hno hex
    rcases hcov c hc with h | ⟨x, hx, hd⟩ | rfl
    · exact h
    · exact absurd hd (hno x hx)
    · obtain ⟨p, hp, hd⟩ := hex
      exact absurd hd (h313 p hp)
  · have hl := led_of_sub hP h5P E h5d (r := 1) (k := k) (by norm_num) hX hXn hk (by omega)
    intro T hTP hTX
    have h' := hl T hTP hTX
    rwa [show 4 - 1 - k + 1 = ll + 1 by omega] at h'

/-- A start frame with a certified search tree is contradictory. -/
private theorem close {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h5d : 5 ∣ 2 ^ m + 1) (h313 : ∀ p ∈ P, ¬ 313 ∣ p + 1)
    (X Y O : List ℕ) (k ll : ℕ) (t : T)
    (hX : ∀ x ∈ X, x ∈ P) (hY : ∀ y ∈ Y, y ∉ P)
    (hdec : X.Nodup ∧ O.Nodup ∧ 3 ∈ X ∧ (∀ c ∈ O, c ∈ X) ∧
      (∀ c ∈ X, c ∈ O ∨ (∃ x ∈ X, c ∣ x + 1) ∨ c = 313) ∧ 5 ^ k ∣ succProd X ∧ ll + k = 3)
    (hchk : chk t (Frame.mk X Y O (succProd X) X.prod ll 5) = true) : False :=
  chk_sound C t _ hchk (frame_holds hP h5P E h5d h313 X Y O k ll hX hY hdec.1 hdec.2.1 hdec.2.2.1
    hdec.2.2.2.1 hdec.2.2.2.2.1 hdec.2.2.2.2.2.1 hdec.2.2.2.2.2.2)

-- Section 8. The certified search trees, one for each supplier q3.

open T

def tv0 := (s 103 (s 127 l l) (s 127 l l))

def tv1 := (s 103 (s 127 (e (s 487 (s 823 (s 1279 l l) (s 1279 l l)) (s 823 (s 1279
  l l) (s 1279 l l)))) (e (s 487 l l))) (s 127 (e (s 487 (e l) (e l))) (e (s 487 l l))))

def tv2 := (s 73 (s 127 l l) (s 127 l l))

def tv3 := (s 127 (e (e l)) (e l))

def tv4 := (s 127 (e (s 487 l l)) (e l))

def tv5 := (s 151 (e l) (e l))

def tv6 := (e (s 487 l l))

def tv7 := (s 103 tv3 (s 127 (e l) (e l)))

def tv8 := (e (s 31 (s 37 (s 61 tv2 (s 73 (s 127 l l) (s
  127 l l))) (s 61 (e l) (e l))) (s 37 (e l) (e l))))

def tv9 := (s 2557 (e l) (e l))

def tv10 := (s 1951 (s 2557 l l) (s 2557 l l))

def tv11 := (s 1279 (s 1951 l l) (s 1459 l (s 1951 l l)))

def tv12 := (s 127 (s 151 l l) l)

def tv13 := (s 1459 (e l) (s 2539 l l))

def tv14 := (s 1279 (e l) (s 1459 l (s 2539 l l)))

def tv15 := (s 127 tv5 (s 151 l l))

def tv16 := (s 1459 (e (s 2917 (e l) (e l))) (s 2539 (e l) (e l)))

def tv17 := (s 61 (e l) (e l))

def tv18 := (s 37 (e l) (e l))

def tv19 := (s 73 tv1 (s 103 (s 127 (e (s
  487 l l)) tv6) tv4))

def tw0 := (s 103 (s 127 (e l) (e l)) (s 127 (e l) (e l)))

def lw0 := [317, 19, 7, 3, 313, 157, 79]

def lw1 := [311, 19, 7, 3, 313, 157, 79]

def lw2 := [293, 19, 7, 3, 313, 157, 79]

def lw3 := [281, 19, 7, 3, 313, 157, 79]

def lw4 := [263, 19, 7, 3, 313, 157, 79]

def lw5 := [257, 19, 7, 3, 313, 157, 79]

def lw6 := [239, 19, 7, 3, 313, 157, 79]

def lw7 := [227, 19, 7, 3, 313, 157, 79]

def lw8 := [191, 19, 7, 3, 313, 157, 79]

def lw9 := [173, 19, 7, 3, 313, 157, 79]

def lw10 := [167, 19, 7, 3, 313, 157, 79]

def lw11 := [137, 19, 7, 3, 313, 157, 79]

def lw12 := [131, 19, 7, 3, 313, 157, 79]

def lw13 := [113, 19, 7, 3, 313, 157, 79]

def lw14 := [101, 19, 7, 3, 313, 157, 79]

private def tree_101 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 (s 73 (s 103 (s 127 (e (s 487 (s 823 (s 1009 (e (s 2017 (e (e l)) (e (e l))))
  (s 1279 (e (s 2557 (e (s 5113 (s 8191 l l) (s 8191 l l))) (e l))) (s 1459 (e (s 2917 (e l) (e l))) (s 2539
  (e l) (e l))))) (s 1009 (e (s 2017 (e l) (e l))) (s 1279 (e tv9) (s 1459 (e l) (s 2539 l (e
  l)))))) (s 823 (s 1009 (s 1951 (s 2017 (e l) (e l)) (s 2017 (e l) (e l))) (s 1279 (s 1951 (s 2557 (e l) (e
  l)) tv9) (s 1459 (s 1951 l l) (s 1951 (s 2539 l l) (s 2539 l l))))) (s 1009 (s 1951 l l) (s
  1279 tv10 (s 1459 (s 1951 l l) (s 1951 l l))))))) (e (s 487 (s 823 l l) (s 823
  l l)))) (s 127 (e (s 487 (e l) (e l))) tv6)) (s 103 (s 127 (e (s 487 (s 739 l l) (s 739 l l)))
  tv6) (s 127 tv6 tv6))) (s 73 (s 103 (s 127 (e (e (s 619 l l))) (e (e
  l))) tv3) (s 103 tv3 tv3))) (s 61 (s 103 (s 127
  tv5 tv5) tv15) (s 103 (s 127 (s 151 (e l)
  (e l)) l) tv12))) (s 37 (e (s 73 (s 103 (s 127 (e l) l) (s 127 l l)) (s 103 (s 127 l l) (s
  127 l l)))) (e (s 103 l l))))) (e (s 31 (s 37 (s 61 tv2 (s 73 (s 127 l l) (s 127
  l l))) tv17) tv18))))

private theorem ok_101 : chk tree_101
    (Frame.mk lw14 [11, 5] [101, 19, 7] (succProd lw14) (lw14 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_113 : T :=
  (e (s 13 (e (s 31 (e (s 61 (s 103 (s 127 (e l) l) (s 127 (e l) l)) tv0)) (e l)))
  (e (s 31 (e l) l))))

private theorem ok_113 : chk tree_113
    (Frame.mk lw13 [11, 5] [113, 7] (succProd lw13) (lw13 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_131 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 (s 73 (s 103 (s 127 (e (s 487 (s 523 (s 823 (s 1279 (e tv9)
  tv16) (s 1279 (e tv9) (s 1459 (e l) (s
  2539 l l)))) (s 823 (s 1279 (e l) tv13) tv14)) (s
  523 (s 823 (s 1279 tv10 (s 1459 (s 1951 l l) (s 1951 (s 2539 l l) (s 2539 l
  l)))) tv11) (s 823 tv11 (s
  1279 (s 1951 l l) (s 1459 l l)))))) (e (s 487 (s 523 (s 823 l l) (s 823 l l)) (s 523 (s 823 l l) (s 823 l
  l))))) (s 127 (e (s 487 (s 523 (s 1039 l l) (s 1039 l l)) (s 523 (s 1039 l l) (s 1039 l l)))) (e (s 487 l
  l)))) (s 103 (s 127 (e (s 487 (s 523 (s 739 l l) (s 739 l l)) (s 523 (s 739 l l) (s 739 l l)))) (e (s 487 l
  l))) tv4)) (s 73 (s 103 (s 127 (e (e l)) (e (e l))) tv3) (s
  103 tv3 (s 127 (e l) (e l))))) (s 61 (s 103 (s 127 tv5 (s 151 (e l) (e
  l))) tv15) (s 103 tv12 tv12))) (s 37 (e
  (s 73 tv0 tv0)) (e (s 103 l l))))) (e (s 31 (s 37 (s
  61 tv2 tv2) tv17) tv18))))

private theorem ok_131 : chk tree_131
    (Frame.mk lw12 [11, 5] [131, 19, 7] (succProd lw12) (lw12 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_137 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 (s 73 (s 103 (s 127 (e (s 487 (s 547 (s 823 (s 1093 (s 1279 (e (s 2557 (e (s
  5113 (s 8191 l l) (s 8191 l l))) (e l))) tv16) (s 1279 (e
  tv9) (s 1459 (e l) (s 2539 l (e l))))) (s 1093 (s 1279 (e tv9) (s 1459 (e
  l) (s 2539 l (e l)))) (s 1279 (e tv9) tv13))) (s 823 (s 1279 (e l)
  tv13) tv14)) (s 547 (s 823 (s 1093 (s 1279 (s 1951
  tv9 tv9) (s 1459 (s 1951 (s 2917 l l) (s 2917 l l)) (s 1951 (s 2539 l l)
  (s 2539 l l)))) (s 1279 tv10 (s 1459 (s 1951 l l) (s 1951 l l)))) (s 1093 (s
  1279 tv10 (s 1459 l (s 1951 l l))) (s 1279 (s 1951 l l) (s 1459 l (s 1951 l
  l))))) (s 823 tv11 (s 1279 (s 1951 l l) (s 1459 l l)))))) (e (s 487
  (s 547 (s 823 l l) (s 823 l l)) (s 547 (s 823 l l) (s 823 l l))))) (s 127 (e (s 487 (s 547 (s 1039 l l) (s
  1039 l l)) (s 547 (s 1039 l l) (s 1039 l l)))) tv6)) (s 103 (s 127 (e (s 487 (s 547 l l) (s 547
  l l))) tv6) tv4)) (s 73 (s 103 (s 127 (e (e l)) (e (e l))) (s 127 (e
  (e l)) (e l))) tv7)) (s 61 (s 103 (s 127 tv5
  (s 151 l l)) tv15) (s 103 tv12 tv12)))
  (s 37 (e (s 73 tv0 tv0)) (e (s 103 l l))))) (e (s 31
  (s 37 (s 61 tv2 tv2) tv17) (s 37 (e l)
  (e l))))))

private theorem ok_137 : chk tree_137
    (Frame.mk lw11 [11, 5] [137, 19, 7] (succProd lw11) (lw11 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_167 : T :=
  (e (e (s 31 (s 37 (s 61 l l) (s 61 l l)) l)))

private theorem ok_167 : chk tree_167
    (Frame.mk lw10 [11, 5] [167, 19] (succProd lw10) (lw10 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_173 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 (s 73 (s 103 (s 127 (e (s 487 (s 691 (s 823 (s 1279 (s 1381 (s 2557 (e l) (e
  l)) (s 2557 l l)) (s 1381 tv13 tv13)) (s 1279 (s 1381 (s 2557
  l l) (s 2557 l l)) (s 1381 (s 1459 l (s 2539 l l)) (s 1459 l (s 2539 l l))))) (s 823 (s 1279 (e l) (s 1459 l
  (s 2539 l l))) (s 1279 (e l) (s 1459 l l)))) (s 691 (s 823 (s 1279 (s 1381 (s 1951 l l) (s 1951 l l)) (s
  1381 (s 1459 l (s 1951 l l)) (s 1459 l l))) (s 1279 l l)) (s 823 (s 1279 l l) (s 1279 l l))))) (e (s 487 (s
  691 l l) (s 691 l l)))) (s 127 (e (s 487 (s 691 l l) (s 691 l l))) tv6)) (s 103 (s 127 (e (s 487
  (s 691 l l) (s 691 l l))) tv6) tv4)) (s 73 (s 103 (s 127 (e (e l)) (e
  (e l))) tv3) tv7)) (s 61 (s 103 (s 127
  tv5 (s 151 l l)) tv15) (s 103 tv12 (s
  127 l l)))) (s 37 (e (s 73 tv0 tv0)) (e (s 103 l
  l))))) (e (s 31 (s 37 (s 61 tv2 tv2) (s 61 (e l) (e
  l))) tv18))))

private theorem ok_173 : chk tree_173
    (Frame.mk lw9 [11, 5] [173, 19, 7] (succProd lw9) (lw9 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_191 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 (s 73 (s 103 (s 127 (e (s 487 (s 823 tv14 (s
  1279 (e l) (s 1459 l l))) (s 823 (s 1279 l l) (s 1279 l l)))) (e (s 487 (s 823 l l) (s 823 l l)))) (s 127 (e
  (s 487 (e l) (e l))) tv6)) (s 103 (s 127 tv6 tv6) (s 127 tv6
  (e l)))) (s 73 (s 103 (s 127 (e (e l)) (e (e l))) tv3) (s 103 tv3 (s
  127 (e l) (e l))))) (s 61 (s 103 tv15 (s 127 tv5 l)) (s
  103 tv12 (s 127 l l)))) (s 37 (e (s 73 tv0 (s 103 (s 127 l l)
  (s 127 l l)))) (e (s 103 l l))))) tv8))

private theorem ok_191 : chk tree_191
    (Frame.mk lw8 [11, 5] [191, 19, 7] (succProd lw8) (lw8 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_227 : T :=
  (e (s 13 (e (s 31 (e (s 61 (s 103 (s 127 (e l) l) (s 127 l l)) tv0)) (e l))) (e
  (s 31 (e l) l))))

private theorem ok_227 : chk tree_227
    (Frame.mk lw7 [11, 5] [227, 7] (succProd lw7) (lw7 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_239 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 (s 73 (s 103 (s 127 (e (s 487 (s 823 (e l) (e l)) (s 823 l l))) (e (s 487 l
  l))) tv4) (s 103 tv4 tv4)) (s
  73 tv7 (s 103 (s 127 (e l) l) (s 127 (e l) l)))) (s 61 (s
  103 tv12 (s 127 l l)) tv0)) tv18)) (e (s 31 (s 37
  (s 61 l l) (s 61 l l)) l))))

private theorem ok_239 : chk tree_239
    (Frame.mk lw6 [11, 5] [239, 19, 7] (succProd lw6) (lw6 : List ℕ).prod 0 5) = true := by
  decide +kernel

private def tree_257 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 tv19 (s 73 (s 103 tv3 (s 127 (e (e
  l)) (e l))) tv7)) (s 61 (s 103 (s 127 tv5 (s
  151 l l)) (s 127 tv5 l)) tv0)) (s 37 (e (s 73 (s 103 (s 127 l l)
  (s 127 l l)) tv0)) (e l)))) (e (s 31 (s 37 (s 61 tv2
  tv2) tv17) tv18))))

private theorem ok_257 : chk tree_257
    (Frame.mk lw5 [11, 5] [257, 19, 7] (succProd lw5) (lw5 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_263 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 (s 73 (s 103 (s 127 (e (s 487 (s 823 (s 1051 (s 1279 l l) (s 1279 l l)) (s
  1051 (s 1279 l l) (s 1279 l l))) (s 823 (s 1051 l l) (s 1051 l l)))) tv6) (s 127 (e (s 487 (e l)
  (e l))) tv6)) (s 103 (s 127 tv6 tv6) tv4)) (s
  73 (s 103 tv3 tv3) (s 103 tv3 (s 127 (e l) (e
  l))))) (s 61 (s 103 (s 127 tv5 l) (s 127 tv5 l)) (s 103 (s 127 l l) (s 127 l
  l)))) (s 37 (e (s 73 tv0 tv0)) (e l)))) (e (s 31 (s
  37 (s 61 tv2 tv2) tv17) (s 37 (e l) (e
  l))))))

private theorem ok_263 : chk tree_263
    (Frame.mk lw4 [11, 5] [263, 19, 7] (succProd lw4) (lw4 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_281 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 (s 73 (s 103 (s 127 (e (s 487 (s 823 (s 1123 (s 1279 l l) (s 1279 l l)) (s
  1123 l l)) (s 823 (s 1123 l l) (s 1123 l l)))) tv6) (s 127 (e (s 487 (e l) (e l))) (e (s 487 l
  l)))) (s 103 (s 127 tv6 tv6) tv4)) (s 73 (s 103 (s 127 (e
  (e l)) (e l)) tv3) tv7)) (s 61 (s 103 (s
  127 tv5 l) (s 127 tv5 l)) tv0)) (s 37 (e (s 73
  tv0 tv0)) (e l)))) (e (s 31 (s 37 (s 61 (s 73 (s 127
  l l) (s 127 l l)) tv2) tv17) tv18))))

private theorem ok_281 : chk tree_281
    (Frame.mk lw3 [11, 5] [281, 19, 7] (succProd lw3) (lw3 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_293 : T :=
  (e (e (s 31 (s 37 (s 61 l l) (s 61 l l)) l)))

private theorem ok_293 : chk tree_293
    (Frame.mk lw2 [11, 5] [293, 19] (succProd lw2) (lw2 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_311 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 tv19 (s 73 (s 103 tv3 (s 127 (e (e
  l)) (e l))) tw0)) (s 61 (s 103 (s 127 tv5 l) (s
  127 tv5 l)) tv0)) (s 37 (e (s 73 tv0
  tv0)) (e l)))) (e (s 31 (s 37 (s 61 tv2 (s 73 (s 127
  l l) (s 127 l l))) tv17) tv18))))

private theorem ok_311 : chk tree_311
    (Frame.mk lw1 [11, 5] [311, 19, 7] (succProd lw1) (lw1 : List ℕ).prod 1 5) = true := by
  decide +kernel

private def tree_317 : T :=
  (e (s 13 (e (s 31 (s 37 (s 61 (s 73 tv1 (s 103 (s 127 (e (s
  487 l l)) (e l)) tv4)) (s 73 (s 103 tv3 (s 127 (e (e l)) (e
  l))) tw0)) (s 61 (s 103 (s 127 tv5 l) (s 127 (s
  151 (e l) (e l)) l)) tv0)) (s 37 (e (s 73 tv0 (s 103
  (s 127 l l) (s 127 l l)))) (e l)))) tv8))

private theorem ok_317 : chk tree_317
    (Frame.mk lw0 [11, 5] [317, 19, 7] (succProd lw0) (lw0 : List ℕ).prod 1 5) = true := by
  decide +kernel

-- Section 9. The step proof.
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2.H4 := by
  refine ⟨127, fun n hn hS he h4 h1202 _ _ hforced _ h19 hq => ?_⟩
  exfalso
  obtain ⟨P, m, C, hP, h5P, E, h5d, h313P, h157P, h79P, h313lock, hin, hout⟩ :=
    base hn hS he h4 (by omega)
  obtain ⟨q3, hq3mem, hq3n, hmod⟩ := hq
  have h3P := hin 3 (by norm_num) (by norm_num) (by norm_num) (hforced 3 (by simp))
  have h7P := hin 7 (by norm_num) (by norm_num) (by norm_num) (hforced 7 (by simp))
  have h19P := hin 19 (by norm_num) (by norm_num) (by norm_num) h19
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq3mem
  rcases hq3mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hqP := hin 101 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [101, 19, 7, 3, 313, 157, 79] [11, 5] [101, 19, 7] 2 1 tree_101
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_101
  · have hqP := hin 113 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [113, 19, 7, 3, 313, 157, 79] [11, 5] [113, 7] 2 1 tree_113
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_113
  · have hqP := hin 131 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [131, 19, 7, 3, 313, 157, 79] [11, 5] [131, 19, 7] 2 1 tree_131
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_131
  · have hqP := hin 137 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [137, 19, 7, 3, 313, 157, 79] [11, 5] [137, 19, 7] 2 1 tree_137
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_137
  · have hqP := hin 149 (by norm_num) (by norm_num) (by norm_num) hq3n
    have hF : ({79, 19, 149} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact kill_v5 hP h5P E h5d hF (by decide)
  · have hqP := hin 167 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [167, 19, 7, 3, 313, 157, 79] [11, 5] [167, 19] 2 1 tree_167
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_167
  · have hqP := hin 173 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [173, 19, 7, 3, 313, 157, 79] [11, 5] [173, 19, 7] 2 1 tree_173
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_173
  · have hqP := hin 191 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [191, 19, 7, 3, 313, 157, 79] [11, 5] [191, 19, 7] 2 1 tree_191
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_191
  · have hqP := hin 227 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [227, 19, 7, 3, 313, 157, 79] [11, 5] [227, 7] 2 1 tree_227
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_227
  · have hqP := hin 239 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [239, 19, 7, 3, 313, 157, 79] [11, 5] [239, 19, 7] 3 0 tree_239
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_239
  · have hqP := hin 257 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [257, 19, 7, 3, 313, 157, 79] [11, 5] [257, 19, 7] 2 1 tree_257
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_257
  · have hqP := hin 263 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [263, 19, 7, 3, 313, 157, 79] [11, 5] [263, 19, 7] 2 1 tree_263
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_263
  · have hqP := hin 281 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [281, 19, 7, 3, 313, 157, 79] [11, 5] [281, 19, 7] 2 1 tree_281
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_281
  · have hqP := hin 293 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [293, 19, 7, 3, 313, 157, 79] [11, 5] [293, 19] 2 1 tree_293
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_293
  · have hqP := hin 311 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [311, 19, 7, 3, 313, 157, 79] [11, 5] [311, 19, 7] 2 1 tree_311
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_311
  · have hqP := hin 317 (by norm_num) (by norm_num) (by norm_num) hq3n
    have h11P : 11 ∉ P :=
      hout 11 (fun h => absurd (hmod 11 (by norm_num) h (by decide)) (by decide))
    exact close C hP h5P E h5d h313lock [317, 19, 7, 3, 313, 157, 79] [11, 5] [317, 19, 7] 2 1 tree_317
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
      (by decide +kernel) ok_317

end OMA.S3_Erdos1052_z5_e4_H2_R2_H4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2.H4 := by
  exact OMA.S3_Erdos1052_z5_e4_H2_R2_H4.step_proof
