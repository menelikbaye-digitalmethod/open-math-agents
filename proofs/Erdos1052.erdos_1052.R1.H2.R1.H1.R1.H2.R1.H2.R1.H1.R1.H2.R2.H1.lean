import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R2.H1

Hypothesis H1 of the reduction: n unitary perfect, 5 the only repeated odd prime, 5^4 exactly
dividing n, m = padicValNat 2 n = 2 mod 4, m >= 1202, 19 does not divide n, and 3, 7, 11, 13, 31
divide n.  No such n exists (so A = 127 works).

Proof.  Only these facts are used: the balance equation for the kernel 5^4, 5 | 2^m + 1,
128 <= m, the simple primes 3, 7, 11, 13, 31 divide n and 19 does not.  The forced chain
313, 157, 79 comes from 1 + 5^4 = 2 * 313.  Starting from the frame
X = [31, 13, 11, 7, 3, 313, 157, 79] (simple primes known to divide n), Y = [19, 5] (known not to),
open primes O = [31, 13, 11] (their unique source is not yet located; 3 has the source 11, 7 has
the source 13), two units left in the 5-adic ledger, a certified frontier search decides one
candidate prime after another and ends every branch with a product above 2 or a Graham path-weight
bound below 2.

The checker (Sections 1 to 6: `Frame`, `chk`, `Ctx`, `Frame.Holds`, `extend_holds`, `up_kill`,
`low_kill`, `chk_sound`) and `led_of_sub` are copied without change from the merged proof of the
sibling step
  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean
(namespace OMA.P_Erdos1052_z5_e4_H1 there; that step is the case 3 | m or 5 | m).  The checker
never uses a hypothesis on the divisors of m, so it applies to this case as it stands.  New here:
the start frame, the search tree `tree_H1` (11268 nodes, produced by a search that reproduces the
sibling's chunk 78 exactly) and the step proof.
-/

namespace OMA.S3_Erdos1052_z5_e4_H2_R2_H1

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

-- Section 7. The certified search tree for this step.

open T in
private def h1 : T := (e l)
open T in
private def h2 : T := (e h1)
open T in
private def h3 : T := (d [643] l)
open T in
private def h4 : T := (d [761] l)
open T in
private def h5 : T := (d [839] l)
open T in
private def h6 : T := (d [521] l)
open T in
private def h7 : T := (s 8191 l l)
open T in
private def h8 : T := (d [1447] l)
open T in
private def h9 : T := (d [1471] l)
open T in
private def h10 : T := (d [1531] l)
open T in
private def h11 : T := (d [2647] l)
open T in
private def h12 : T := (d [9241] l)
open T in
private def h13 : T := (s 1951 l l)
open T in
private def h14 : T := (d [3019] l)
open T in
private def h15 : T := (s 2539 l l)
open T in
private def h16 : T := (s 25471 l l)
open T in
private def h17 : T := (e h2)
open T in
private def h18 : T := (s 15583 l l)
open T in
private def h19 : T := (s 699007 l l)
open T in
private def h20 : T := (s 524287 l l)
open T in
private def h21 : T := (s 499711 l l)
open T in
private def h22 : T := (s 131071 l l)
open T in
private def h23 : T := (s 249727 l l)
open T in
private def h24 : T := (s 262111 l l)
open T in
private def h25 : T := (s 7928863 l l)
open T in
private def h26 : T := (s 1613407 l l)
open T in
private def h27 : T := (s 1994623 l l)
open T in
private def h28 : T := (s 1048573 l l)
open T in
private def h29 : T := (s 7995391 l l)
open T in
private def h30 : T := (s 4194271 l l)
open T in
private def h31 : T := (s 1048447 l l)
open T in
private def h32 : T := (s 1685503 l l)
open T in
private def h33 : T := (s 2096893 l l)
open T in
private def h34 : T := (s 3995647 l l)
open T in
private def h35 : T := (s 31981567 l l)
open T in
private def h36 : T := (s 22368253 l l)
open T in
private def h37 : T := (e h10)
open T in
private def h38 : T := (s 25814527 l l)
open T in
private def h39 : T := (s 67108351 l l)
open T in
private def h40 : T := (s 13631383 l l)
open T in
private def h41 : T := (s 33554167 l l)
open T in
private def h42 : T := (s 33292033 l l)
open T in
private def h43 : T := (s 16777183 l l)
open T in
private def h44 : T := (s 11184127 l l)
open T in
private def h45 : T := (e h8)
open T in
private def h46 : T := (e h17)
open T in
private def h47 : T := (d [1471,9241] l)
open T in
private def h48 : T := (s 2147483647 l l)
open T in
private def h49 : T := (s 8588877823 l l)
open T in
private def h50 : T := (s 2147477503 l l)
open T in
private def h51 : T := (e h30)
open T in
private def h52 : T := (s 16381 h1 h1)
open T in
private def h53 : T := (s 52813 h1 h1)
open T in
private def h54 : T := (s 31231 h1 h1)
open T in
private def h55 : T := (s 25471 h1 h1)
open T in
private def h56 : T := (b 33554167 [761] l l)
open T in
private def h57 : T := (s 524287 h1 h1)
open T in
private def h58 : T := (s 2096893 h1 h1)
open T in
private def h59 : T := (s 1685503 h1 h1)
open T in
private def h60 : T := (s 1048573 h1 h1)
open T in
private def h61 : T := (s 4194271 h1 h1)
open T in
private def h62 : T := (s 16777183 h1 h1)
open T in
private def h63 : T := (e h61)
open T in
private def h64 : T := (s 1132447 l h32)
open T in
private def h65 : T := (b 536866807 [5197] h1 h1)

open T in
set_option maxRecDepth 200000 in
private def tree_H1 : T :=
  (e (e (e (s 43 (s 61 (s 103 (s 127 u (s 199 (e (s 397 u (s 487 u (s 823 (e (s 1951 u (e (s 5503 (s 6367 u (s 8191 u (e (s 25471 u (s 31231 u (e (e (s 131071 (e (s 327553 (s 499711 (s 524287 h1 l) (s 524287 h1 l)) (s 499711 (s 524287 h1 l) (s 524287 h1 l)))) (e (s 327553 l h21)))))))))) (s 6367 (s 8191 u (e (s 20983 (e (e (s 131071 u (s 167863 u (e (s 524287 (e (s 1048573 (s 1685503 h2 h1) h59)) (e h32))))))) (s 31231 (e (e (s 131071 (e (s 283111 (s 524287 (e h60) h1) h57)) (e (s 283111 h20 h20))))) (e (e (s 131071 (e (s 283111 l l)) h1))))))) (s 8191 (e (s 16381 (s 20983 u (s 25471 u (s 31231 u (e (e (s 131071 (e (s 283111 (s 499711 h57 h57) (s 327553 (s 335743 h57 (s 499711 h57 h57)) (s 335743 h57 (s 499711 h57 h57))))) (e (s 283111 h21 (s 327553 (s 335743 l h21) (s 335743 h20 (s 499711 h20 h20))))))))))) (s 20983 (s 25471 (e (e (s 131071 u (s 167863 u (s 203767 u (s 262111 u (e (s 524287 u (b 1048447 [743] (s 1685503 u (s 2096893 u (e (e (d [521] h3))))) (s 1685503 (e (e h6)) h2)))))))))) (e (e (s 131071 (s 167863 (s 262111 (s 327553 (s 524221 h20 h20) (s 524221 h20 h20)) (s 327553 h20 h20)) (s 262111 (s 327553 (s 524221 l l) (s 524221 l l)) (s 327553 l h20))) (s 167863 (s 262111 (s 327553 l l) (s 327553 l l)) h24))))) (s 25471 (s 31231 (e (e (s 131071 (s 203767 (s 262111 (s 283111 u (s 524221 u (s 524287 u (e (s 1132447 u (s 1685503 (e (s 4194271 u (e (d [509] (d [761] (d [1213] (s 67108351 (s 90166183 u (s 104328703 u (s 144953257 u (s 280383391 (b 536866807 [5197] u (e (e (s 2147483647 u (e (d [761] (d [1693] (e (d [1571] l))))))))) (b 536866807 [5197] (e (e (s 2147483647 (d [115429] (d [9241] h1)) (d [23827] h1)))) (e (e (s 2147483647 (d [23827] (d [761,9241] l)) (d [23827] l))))))))) (s 90166183 (s 104328703 u (e (e (s 721329463 (d [8941] h48) (d [8941] h48))))) (s 104328703 (s 144953257 (e (d [5197] (s 834629623 (d [8941] (s 2147483647 (e (b 8186956801 [9241] h2 h2)) (e (s 8186956801 h1 h1)))) (d [120091] (s 2147483647 (e (b 8186956801 [9241] l l)) (e (s 8186956801 l l))))))) (e (d [5197] (s 834629623 (d [8941] h48) (d [8941] h48))))) (s 144953257 (e (d [5197] (d [8941] l))) (s 280383391 (d [5197] (d [120091] l)) (d [5197] (d [8941] l))))))))))))) (e (s 4194271 (e (d [509] (d [643,761] l))) (e (d [509] (d [643,761] l))))))))))) (s 283111 (s 524287 u (s 1048447 u (e (e (s 4194271 (e (s 9059551 (d [1531] h41) h10)) (e (s 9059551 h10 h10))))))) (s 524287 (s 1048447 (s 1048573 (s 1132447 u (s 1685503 (s 2096893 u (e (s 4194271 u (e (d [509] (e (d [1213] (s 67108351 (b 104328703 [2137] u (s 144953257 u (s 280383391 (s 536866807 u (e (e (s 2147477503 (s 2147483647 u (e (s 8588877823 u (d [761,1693] (e (d [1571] (e (s 137422045183 (e (d [1511] l)) (e (d [1511] l)))))))))) (s 2147483647 (e (b 8588877823 [9241] u (d [761,1693] (e (d [1571] (e (s 137422045183 h2 h2))))))) (e (s 8588877823 (d [761,1693] h1) (d [761,1693] h1)))))))) (s 536866807 (e (e (s 2147477503 (s 2147483647 (d [23827] (b 8588877823 [9241] h1 h1)) (d [23827] h49)) (s 2147483647 (d [23827] (b 8588877823 [677,9241] h1 h1)) (d [23827] (b 8588877823 [677] l l)))))) (e (e (s 2147477503 (s 2147483647 (d [115429] (b 8588877823 [9241] l l)) (d [23827] l)) (s 2147483647 (d [23827] (b 8588877823 [677,9241] l l)) (d [115429] l))))))))) (b 104328703 [2137] (s 144953257 (e (e (s 834629623 (d [8941] (s 2147477503 (s 2147483647 (e (b 8186956801 [9241] (s 8588877823 (e (e (d [937] h1))) (e (e (d [937] l)))) (s 8588877823 (e (e (d [1571] l))) (e (e (d [1571] l)))))) (e (s 8186956801 (s 8588877823 h1 h1) (s 8588877823 h1 h1)))) (s 2147483647 (e (b 8186956801 [9241] (s 8588877823 h2 h1) (s 8588877823 h2 h1))) (e (s 8186956801 l (s 8588877823 h1 h1)))))) (d [8941] (s 2147477503 (s 2147483647 (e (b 8186956801 [9241] l (s 8588877823 h1 h1))) (e (s 8186956801 l l))) (s 2147483647 (e (b 8186956801 [9241] l l)) (e (s 8186956801 l l)))))))) (e (e (s 834629623 (d [8941] (s 2147477503 h48 h48)) (d [8941] h50))))) (s 144953257 (e (e (d [8941] h50))) (s 280383391 (e (d [8941] l)) (e (d [8941] l))))))))))))) (s 2096893 (e (s 4194271 u (e (d [509] (d [643] (d [1213] (s 67108351 (s 104328703 h1 h1) (s 104328703 h1 h1)))))))) (e (s 4194271 (e (d [509] (d [643] (s 33554167 h1 h1)))) (e (d [509] h3))))))) (s 1132447 (s 2096893 (e (s 4194271 u (e (e (s 16777183 (e (s 36238303 (s 67108351 (s 104328703 h1 h1) (s 104328703 l l)) (s 67108351 (s 104328703 l l) (s 104328703 l l)))) (e (s 36238303 (s 67108351 (s 104328703 l l) (s 104328703 l l)) h39))))))) (e (s 4194271 (e (e (s 16777183 h41 h41))) (e (e h62))))) (s 1685503 (s 2096893 (e (s 4194271 (e (d [509] (s 16777183 (s 33554167 (e (s 104328703 l l)) (e (s 104328703 l l))) (s 33554167 h1 h1)))) (e (d [509] h62)))) (e (s 4194271 (e (d [509] (s 16777183 h41 h41))) (e (d [509] l))))) (s 2096893 (e (s 4194271 (e (d [509] l)) (e (d [509] l)))) (e (s 4194271 (e (d [509] l)) (e (d [509] l)))))))) (s 1048573 (s 1132447 (e (s 4194271 (e (d [1531] h1)) (e (d [1531] h1)))) (s 1685503 (e (s 4194271 (e (d [509,1531] h1)) (e (d [509,1531] l)))) (e (s 4194271 (e (d [509,1531] l)) (e (d [509,1531] l)))))) (s 1132447 (e (s 4194271 h37 h1)) (s 1685503 h63 h63)))) (s 1048447 (s 1132447 (s 2096893 h63 h1) (s 1685503 (s 2096893 h63 h1) h58)) (s 1132447 h51 h59))))) (s 262111 (s 283111 (s 524221 (s 524287 u (d [743] (e (s 4194271 u (e (s 9059551 u (d [521,1447] (e (s 67108351 h2 h1))))))))) (s 524287 (d [743] (s 1048573 u (e (s 4194271 u (e (s 9059551 u (b 16777183 [521] (d [761] (s 67108351 (e (e (d [5197] (s 536866807 (s 579811327 (e (s 2147483647 (d [587] (d [9241] h1)) (d [587] h1))) (e (s 2147483647 (d [587,2129] h12) (d [587,2129] l)))) (s 579811327 (e (s 2147483647 (d [587] (d [761,9241] l)) (d [587] l))) (e (s 2147483647 (d [587,2129] l) (d [587,2129] l)))))))) (e (e (d [5197] (s 579811327 (d [8941] l) (d [8941] l))))))) (d [761] (s 67108351 h2 h2))))))))) (d [743] h63))) (s 524221 (s 524287 (d [743] (s 1048573 (s 1132447 u (s 1685503 (e (s 4194271 u (e (s 8762023 (d [1447] (e (s 67108351 h17 h17))) (d [509,521,1447] (e (b 67108351 [1213] h1 h1))))))) (e (s 4194271 (e (s 8762023 (d [1447] (b 33554167 [643] l l)) (d [509,521,1447] (b 33554167 [643] l l)))) (e (s 8762023 (d [1447] h3) (d [509,521,1447] h3))))))) (s 1132447 (e (s 4194271 (e (d [521,1447] (s 16777183 h41 h41))) (e (d [521,1447] l)))) (s 1685503 (e (s 4194271 (e (s 8762023 (b 16777183 [1447] l l) (b 16777183 [509,521,1447] l l))) (e (s 8762023 (b 16777183 [1447] l l) (b 16777183 [509,521,1447] l l))))) (e (s 4194271 (e (s 8762023 l (b 16777183 [509,521,1447] l l))) h1)))))) (d [743] (s 1132447 h51 (s 1685503 h51 h1)))) (s 524287 (d [743] (s 1048573 (s 1132447 h63 (s 1685503 h63 h63)) (s 1132447 h63 (s 1685503 h63 h51)))) (d [743] (s 1132447 h1 h59))))) (s 283111 (s 524287 (b 1048447 [743] (s 1048573 (s 2096893 (e (s 4194271 (e (s 9059551 h6 h6)) h1)) h63) (s 2096893 h63 h1)) (s 1048573 h51 h51)) (b 1048447 [743] h1 h1)) (s 524287 (b 1048447 [743] (s 1048573 (s 1132447 h58 (s 1685503 h58 h58)) (s 1132447 h58 (s 1685503 h58 h58))) (s 1048573 (s 1132447 h1 h59) (s 1132447 h1 h59))) (b 1048447 [743] h64 h64))))) (s 203767 (s 262111 (s 283111 (s 524221 (s 524287 (e (s 1048573 u (e (e (e (s 9059551 (b 16777183 [1447] l l) (b 16777183 [1447] l l))))))) h17) (s 524287 (e (s 1048573 h17 h2)) h2)) (s 524221 (s 524287 (e (s 1048573 (s 1132447 h2 (s 1685503 h2 h2)) (s 1132447 h2 h59))) (e (s 1132447 h1 h32))) (s 524287 (e (s 1048573 (s 1132447 h1 h59) (s 1132447 h1 h59))) (e h64)))) (s 283111 (s 524287 (s 1048447 (s 1048573 h58 h33) h60) h31) (s 524287 (s 1048447 (s 1048573 h64 h64) (s 1048573 h64 h64)) h31))) (s 262111 (s 283111 (s 524221 (s 524287 (d [743] h60) (d [743] l)) (s 524287 (d [743] h60) (d [743] l))) (s 524221 (s 524287 (d [743] (s 1048573 h64 h64)) (d [743] l)) (s 524287 (d [743] (s 1048573 (s 1132447 l l) (s 1132447 l l))) (d [743] l)))) (s 283111 (s 524287 (b 1048447 [743] l l) (b 1048447 [743] l l)) (s 524287 (b 1048447 [743] l l) (b 1048447 [743] l l)))))))) (e (e (s 131071 (s 203767 (s 262111 (s 283111 h21 (s 335743 (s 524221 l l) h21)) (s 283111 h21 (s 335743 l h21))) (s 262111 (s 283111 h21 (s 335743 l h21)) (s 283111 h21 (s 335743 l h21)))) (s 203767 h24 h24))))) (s 31231 (e (e (s 131071 (s 262111 (s 283111 l (s 327553 l l)) (s 283111 l (s 327553 l l))) h24))) (e (e (s 131071 h24 l)))))))) (e (s 20983 (s 25471 h2 h1) (s 25471 (s 31231 h2 h1) h54))))))))) (e (s 1951 (e (s 5503 (s 6367 (s 8191 (s 13183 (s 15607 (s 16381 h2 h2) (s 16381 h2 h1)) (s 15607 (s 16381 h2 h1) h52)) (s 13183 (s 15607 l l) (s 15607 l l))) (s 8191 (s 13183 (s 15607 (s 16381 h16 h16) (s 16381 h16 h16)) (s 15607 (s 16381 h16 h16) (s 16381 h16 h16))) (s 13183 l l))) (s 6367 (s 8191 (s 13183 (s 15607 h52 h52) (s 15607 h52 h52)) (s 13183 l l)) (s 8191 (s 13183 l l) (s 13183 l l))))) (e (s 5503 (s 6367 (s 8191 (s 13183 l l) l) h7) (s 6367 h7 h7))))))))) (e (s 487 (s 823 (s 859 (s 1279 (e (s 2557 (e (s 5113 (s 6871 (s 8191 (s 15583 (s 16381 (e (s 40903 h1 h1)) (e (s 40903 l l))) (s 16381 (e (s 40903 l l)) h1)) (s 15583 h1 h1)) (s 8191 (s 15583 (s 16381 (s 27487 l l) (s 27487 l l)) (s 16381 (s 27487 l l) (s 27487 l l))) h18)) (s 6871 (s 8191 (s 15583 h52 h52) h18) (s 8191 h18 h18)))) (e (s 6871 (s 8191 h18 l) (s 8191 h18 l))))) (e (e (s 5119 (s 6871 l l) (s 6871 l l))))) (s 1279 (e (s 2557 (e (s 5113 (s 5119 (s 5503 h7 h7) (s 5503 h7 h7)) (s 5119 (s 5503 h7 h7) (s 5503 h7 h7)))) (e (s 5119 (s 5503 l l) (s 5503 l l))))) h2)) (s 859 (s 1279 (e (s 2557 (e (s 5113 (s 6871 l l) (s 6871 l l))) h1)) h2) (s 1279 (e (s 2557 h1 h1)) h2))) (s 823 (s 859 (s 1279 (s 1951 (s 2557 h1 h1) (s 2557 h1 h1)) (s 1951 h1 h1)) (s 1279 (s 1951 (s 2557 h1 h1) (s 2557 l l)) (s 1951 h1 (s 3049 l l)))) (s 859 (s 1279 h13 h13) (s 1279 h13 h13))))))) (s 127 (s 199 (e (s 397 (s 487 u (e (s 1117 u (s 1663 (s 1951 u (e (s 5503 u (s 8191 (s 12703 u (s 15493 u (s 16381 u (s 20983 u (s 31231 u (s 34141 u (e (s 131071 u (s 262111 (s 335743 u (s 499711 u (s 524221 u (s 524287 u (s 699007 u (s 1320421 u (s 1613407 (b 2288287 [991] u (b 3405823 [599] u (e (s 7995391 u (s 12984703 u (e (s 31981567 u (b 34896391 [761] u (s 36612607 u (s 54493183 u (b 90166183 [6607] u (d [9283] (e (d [5197] (s 1375207423 (s 2147483647 (e (b 5366191681 [9241] l l)) h1) (s 2046820351 (s 2147483647 (b 2343206911 [1283] (d [9241] h1) (d [9241] (s 5366191681 l l))) (b 2343206911 [1283] h1 h1)) (s 2147483647 (b 2343206911 [1283,12823] h12 h12) (b 2343206911 [1283,12823] l h1)))))))))))))))))) (s 1689607 (d [991] (e (s 7995391 u (e (e (s 31981567 (d [761] (s 90166183 u (s 139845631 u (d [937] (d [5197] (s 581224807 u (s 832569343 u (s 1341547957 u (s 2147483647 u (d [1879] (e (s 8948993761 h46 (e (s 23082543103 (d [1873] (d [153701] l)) (b 37198387711 [1873,123941] h1 h1))))))))))))))) (d [761] (b 90166183 [6607] (e (s 206132053 (e (s 721329463 l l)) (e (s 721329463 l l)))) (s 139845631 (s 206132053 h1 h1) (s 206132053 (d [937] l) (d [937] l))))))))))) (b 2288287 [991] (e (b 7995391 [2017] (e (s 15990781 u (s 25814527 (d [761] (d [619] (e (s 255852511 h1 h1)))) (d [761] (d [619] h1))))) (e (s 25814527 (s 31981567 (d [761] h1) h4) (s 31981567 (d [761] h1) (b 63463423 [761] l l)))))) (s 2664967 (s 3405823 u (e (e (d [907] h4)))) (s 3405823 (e (s 7995391 (s 11184127 (s 15990781 (s 22368253 (d [761] (e (e (d [937] (d [5197] (s 832569343 (e h48) h1)))))) (d [761] (e (e (d [937] l))))) (s 22368253 (d [761] (d [619] h1)) (d [761] (d [619] l)))) (s 15990781 (s 25814527 (d [761] (s 90166183 l h1)) (d [761,2731] (s 90166183 l l))) (s 25814527 (d [761] (b 90166183 [619] l l)) (d [761,2731] (b 90166183 [619] l l))))) (s 10659871 (e (s 21319741 (d [761] h1) h4)) (s 11184127 (e (s 22368253 (s 31981567 h4 h4) (s 31981567 h4 h4))) (e (s 25814527 h35 (s 31981567 (d [761,2731] l) (b 63463423 [761,2731] l l)))))))) (s 6758431 (s 7995391 (d [2113] (s 15990781 (e h4) h1)) (d [6397] h1)) (s 7995391 (s 11184127 (s 15990781 (b 22368253 [907] h4 h4) (b 22368253 [907] h4 h4)) (s 15990781 (b 25814527 [907] l (b 36612607 [761] l l)) (b 25814527 [907] l l))) (s 10659871 (d [907] l) (s 11184127 (s 12984703 h36 (b 22368253 [907] l l)) (s 12984703 h38 (b 25814527 [907] l l))))))))))))))))) (s 335743 (s 524287 u (s 1048447 (s 1320421 u (s 1613407 u (s 1689607 u (s 2096893 (s 3405823 u (s 6758431 u (e (b 25814527 [907] u (e (s 54493183 (e (e (s 341114887 (e (b 832569343 [10531] h1 (s 1664933041 l l))) (s 413032447 h2 (s 532610821 (s 832569343 h1 h1) (s 832569343 h1 (s 1664933041 l l))))))) (e (e (s 341114887 l (s 413032447 l l)))))))))) (s 3405823 (e (e (s 25814527 h1 h1))) (s 6758431 (e (d [6397] l)) (e (b 25814527 [907] l l)))))))) (s 1320421 (e (e (e (d [1531,2131] l)))) (s 1613407 (e (b 3405823 [599] (e h37) h2)) (s 1689607 h17 (e (s 3405823 h2 (s 6758431 l h1)))))))) (s 499711 (s 524287 (s 699007 u (s 1048447 u (s 1048573 u (s 1320421 u (s 1613407 u (s 1689607 u (s 2288287 (e (d [2017] (b 16777183 [1531] (s 25814527 u (d [887] (s 63963007 (e (s 127926013 (e (s 413032447 (e (e h48)) (e (s 832569343 (e h48) h1)))) (e (s 413032447 h1 h1)))) (e (e (b 396770533 [9013] l l)))))) (s 25814527 (e (s 63963007 (e (s 127926013 h2 h2)) h2)) (d [887] (s 63963007 (e (s 127926013 h1 h1)) h2)))))) (s 3405823 (e (s 11184127 (b 16777183 [1531] (s 22368253 (e (s 63963007 (e (s 127926013 (e (e (s 832569343 l l))) h2)) (e (e (b 396770533 [28387] l l))))) (e (s 63963007 (e (s 127926013 h1 h1)) h2))) (s 22368253 (e (s 63963007 (e (s 127926013 h1 h1)) h1)) (e (s 63963007 h1 h1)))) (b 16777183 [1531] (s 25814527 (s 45083263 (s 63963007 h1 h1) (s 63963007 h1 h1)) (b 45083263 [887,2731] (s 63963007 h1 h1) (s 63963007 h1 h1))) (s 25814527 (s 45083263 (s 63963007 l l) (s 63963007 l l)) (b 45083263 [887,2731] (s 63963007 l l) (s 63963007 l l)))))) (s 6758431 (e (b 16777183 [1531,2113] (e (s 45083263 l l)) h1)) (s 11184127 (b 16777183 [1531] (b 22368253 [907] h1 h1) (b 22368253 [907] h1 h1)) (b 16777183 [1531] (b 25814527 [907] l (b 36612607 [887] l l)) (b 25814527 [907] l (b 36612607 [887] l l))))))))))))) (s 699007 (s 1048447 (s 1320421 u (s 2096893 u (s 3405823 u (e (e (b 22368223 [907] (e (s 54493183 u (s 63963007 u (e (e (b 396770533 [28387] (e (e h48)) (e (s 832569343 (e h48) h1)))))))) (e (s 54493183 (s 63963007 (e (s 127926013 (e (e (b 832569343 [1013] h1 h1))) (e (e (b 832569343 [1013] l l))))) (e (e (b 396770533 [9013] l l)))) (s 63963007 (e (s 127926013 h2 h2)) h2))))))))) (s 1320421 (e (e (e (d [1531,2131] (s 22368223 h1 h1))))) (e (s 3405823 (e (e (b 22368223 [1531] l l))) h2)))) (s 1048447 (s 1320421 (s 2096893 (e (e (b 11184127 [4957] (e (s 22368253 (e (s 63963007 h1 h1)) (e (s 63963007 l l)))) h2))) (e (e (b 11184127 [2131] l h1)))) (s 1613407 (s 2096893 (s 2288287 u (b 3405823 [599] (e (e (e (e (s 63963007 (e (s 127926013 (d [9283] l) (d [14947] l))) h1))))) h17)) (s 2288287 (d [599] (d [2017] h2)) (b 3405823 [599] h17 h2))) (s 1689607 (s 2096893 h46 h17) (s 2096893 (s 2288287 (e (d [2017] h1)) (s 3405823 (e (s 11184127 h1 h1)) (s 6758431 h1 (s 11184127 l (d [907] l))))) (s 2288287 (e (d [2017] h1)) (s 3405823 (e h44) (s 6758431 l h44))))))) (s 1320421 h17 (s 1613407 (s 2288287 (d [599] (d [2269] l)) (b 3405823 [599] h1 h1)) (s 1689607 h2 (s 2288287 (e (d [2269] l)) (s 3405823 h1 (s 6758431 l l))))))))) (s 524287 (s 699007 (s 1048447 (s 1048573 u (s 1320421 u (b 2096893 [991] u (s 3405823 u (e (s 7995391 (e (s 15990781 u (s 16777183 u (b 22368223 [907] u (e (s 54493183 (d [619] (e (s 255852511 u (e (b 832569343 [1013] (e (s 2147483647 (e (b 8588877823 [599,9241] l l)) (e (b 8588877823 [599] l l)))) (e (s 2147483647 (e (b 8588877823 [9241] l l)) h1))))))) (d [619] (e (s 255852511 (e (s 511705021 (b 832569343 [1013] (s 1023410041 l l) (s 1023410041 l l)) (b 832569343 [1013] l l))) (e (b 832569343 [1013] l l))))))))))) (s 12984703 (s 16777183 (s 22368223 u (e (e (e (e (d [1013] (s 832569343 h1 h1))))))) (s 22368223 (e h46) h17)) (s 16777183 (b 22368223 [907] (s 31981567 (s 54493183 u (e (e (e (s 832569343 h1 h1))))) (s 54493183 (e (e (e (s 832569343 l l)))) (s 80545741 h2 h2))) (s 31981567 (s 54493183 h17 h17) (s 54493183 h2 (s 80545741 h1 h1)))) (b 22368223 [907] (s 31981567 (s 54493183 h17 h2) (s 54493183 h2 (s 80545741 l h1))) (s 31981567 (s 54493183 h2 h1) (s 54493183 h1 (s 80545741 l h1)))))))))))) (s 1048573 (s 1320421 u (d [991] (s 3405823 u (e (s 7995391 (e (s 15990781 u (b 22368223 [907,1531] u (e (s 54493183 (d [619] (e (s 255852511 u (e (b 832569343 [1013] (e (s 2147477503 (s 2147483647 (d [33601] (d [599,9241] (s 16374560767 l l))) (d [33601] (d [599] l))) (s 2147483647 (d [127807] (d [599,9241] l)) (d [33601] (d [599] l))))) (e (s 2147477503 (s 2147483647 (d [33601] h12) (d [33601] l)) (s 2147483647 (d [33601] h12) (d [33601] l))))))))) (b 108973063 [619] (e (s 255852511 (e (s 511705021 (b 832569343 [1013] (s 1023410041 (e (s 2147477503 (s 2147483647 h1 h1) (s 2147483647 h1 h1))) (e (s 2147477503 (s 2147483647 (d [3833] l) l) (s 2147483647 (d [3833] l) l)))) (s 1023410041 (e (s 2147477503 h48 h48)) (e h50))) (b 832569343 [1013] (e h50) h1))) (e (b 832569343 [1013] h1 h1)))) (e (s 255852511 (e (s 511705021 (b 832569343 [1013] l l) (b 832569343 [1013] l l))) (e (b 832569343 [1013] l l)))))))))) (s 12984703 (b 22368223 [1531] (e h46) h17) (b 22368223 [907,1531] (s 31981567 (s 54493183 h17 (s 108973063 h1 h1)) (s 54493183 (d [10987] h1) (b 80545741 [5821] l (s 108973063 l h1)))) (s 31981567 (s 54493183 h2 (s 108973063 l l)) (s 54493183 (d [5821] l) (b 80545741 [10987] l (s 108973063 l l))))))))))) (s 1320421 (d [991] (e (s 7995391 (d [2131] (s 15990781 (b 16777183 [1531] (s 22368223 h46 h17) (s 22368223 h17 h2)) (b 16777183 [1531] (s 22368223 (e (d [619] l)) (e (d [619] l))) (s 22368223 (e (d [619] l)) (e (d [619] l)))))) (d [2131] (b 16777183 [1531] (s 22368223 (s 31981567 h1 (d [5821] l)) (s 31981567 h1 (d [10987] l))) (s 22368223 h35 h35)))))) (d [991] (s 3405823 (e (s 7995391 (e (s 15990781 (b 16777183 [1531] (s 22368223 l l) (s 22368223 l l)) (b 16777183 [1531] (s 22368223 l l) (s 22368223 l l)))) h1)) (e (s 7995391 h1 (s 12984703 l l)))))))) (s 1048447 (s 1048573 (s 1320421 u (s 1613407 (b 2096893 [991] u (s 2288287 u (b 3405823 [599] u (e (s 7995391 u (s 12984703 u (e (s 31981567 u (s 34896391 u (s 36612607 u (s 54493183 u (d [2137,6607] (d [9283] (e (s 511703623 (e (e (s 2147483647 (b 2343206911 [1283] (d [9241] (s 8588877823 h1 h1)) (d [9241] (s 5366191681 h49 h49))) (b 2343206911 [1283] (e h49) (e (s 5366191681 l l)))))) (e (s 1375207423 (s 2147477503 (s 2147483647 (e (b 5366191681 [9241] l h49)) h1) (s 2147483647 (e (b 5366191681 [9241] l l)) h1)) (s 2046820351 (s 2147477503 (s 2147483647 (b 2343206911 [1283] (d [9241] h49) (d [9241] (s 5366191681 l h49))) (b 2343206911 [1283] h1 h1)) (s 2147483647 (b 2343206911 [1283] (d [9241] h49) (d [9241] (s 5366191681 l l))) (b 2343206911 [1283] h1 h1))) (s 2147477503 (s 2147483647 (b 2343206911 [1283,12823] (d [9241] h49) (d [9241] (s 5366191681 l l))) (b 2343206911 [1283,12823] h1 h1)) (s 2147483647 (b 2343206911 [1283,12823] h12 h12) (b 2343206911 [1283,174169] h1 h1))))))))))))))))))))) (s 1689607 (b 2096893 [991] u (e (s 7995391 u (e (e (s 31981567 (e (d [2137] (s 139845631 u (e (e (s 581224807 u (s 832569343 u (s 1341547957 u (s 2147477503 (s 2147483647 u (d [1879] (s 8588877823 u (e (d [1873] (b 37198387711 [288851] (e (s 137422045183 (s 213137752063 (b 297587101687 [1511] l l) (b 297587101687 [1511] l l)) (s 213137752063 (b 297587101687 [1511] l l) (b 297587101687 [1511] l l)))) (e (b 92341796863 [153701] (s 137422045183 (s 213137752063 l l) (s 213137752063 l l)) (s 137422045183 (b 213137752063 [769] l l) (b 213137752063 [769] l l)))))))))) (s 2147483647 (d [1879] (b 8588877823 [677,9241] u (e (d [1873] (b 37198387711 [288851] (e (s 137422045183 (s 213137752063 (s 297587101687 h1 h1) (s 297587101687 (d [2557] l) (d [2557] l))) (s 213137752063 (s 297587101687 l l) (s 297587101687 l l)))) (e (b 92341796863 [153701] (s 137422045183 (s 213137752063 h1 (d [2557] l)) (s 213137752063 h1 (d [2557] l))) (s 137422045183 (b 213137752063 [769,1657] l l) (b 213137752063 [769,1657] l l))))))))) (d [1879] (b 8588877823 [677] (e (d [1873] l)) (e (d [1873] l)))))))))))))) (e (d [2137,6607] (s 139845631 (s 206132053 h2 (e (s 511703623 l l))) (s 206132053 h1 h1)))))))))) (b 2096893 [991] (s 2288287 u (s 2664967 u (s 3405823 u (s 6758431 u (s 7995391 (s 11184127 u (s 15990781 u (b 25814527 [907] u (s 36612607 u (b 54493183 [2731] (d [619] (s 139845631 u (s 255852511 u (s 413032447 (e (e (s 2147477503 (s 2147483647 u (d [21407] (e (b 16374560767 [5647] h1 h1)))) (s 2147483647 (d [21407] (d [677,9241] (b 16374560767 [5647] (e (d [2389] l)) h1))) (d [21407] (d [677] (b 16374560767 [5647] l l))))))) (s 532610821 (s 832569343 (e (s 2147477503 u (s 2147483647 u (e (d [599,677] (s 16374560767 (s 17043546271 (d [2389] (e (b 92341796863 [3583] l l))) (d [2389] h1)) (s 17043546271 (e (d [8117] l)) (e (d [8117] l))))))))) (e (s 2147477503 (s 2147483647 (d [1879] (d [9241] (s 16374560767 (s 17043546271 (d [2389] l) (d [2389] l)) (s 17043546271 h1 h1)))) (d [1879] (e (s 16374560767 l l)))) (s 2147483647 (d [1879] (d [677,9241] (s 16374560767 l l))) (d [1879] (d [677] l)))))) (s 832569343 (e (s 2147477503 (s 2147483647 (s 4261412863 (d [599,9241,21407] (b 16374560767 [5647] h1 h1)) (d [599,2267,9241,21407] (b 16374560767 [5647] l l))) (s 4261412863 (d [599,21407] (b 16374560767 [5647] l l)) (d [599,2267,21407] l))) (s 2147483647 (s 4261412863 (d [599,677,9241,21407] (b 16374560767 [5647] l l)) (d [599,677,2267,9241,21407] (b 16374560767 [5647] l l))) (s 4261412863 (d [599,677,21407] l) (d [599,677,2267,21407] l))))) (s 1110024703 (s 2147477503 (s 2147483647 (d [21407] h12) (d [21407] h1)) (s 2147483647 (d [21407] h12) (d [200609] l))) (s 1664933041 (s 2147477503 (s 2147483647 (s 3329866081 (s 4261412863 (d [9241] (s 16374560767 l l)) (d [9241] (s 16374560767 l l))) (s 4261412863 (d [9241] (s 16374560767 l l)) h12)) (s 3329866081 (s 4261412863 h1 h1) (s 4261412863 h1 h1))) (s 2147483647 (s 3329866081 (s 4261412863 (d [677,9241] l) (d [677,9241] l)) (s 4261412863 (d [677,9241] l) (d [677,9241] l))) (s 3329866081 (s 4261412863 (d [677] l) (d [677] l)) (s 4261412863 (d [677] l) (d [677] l))))) (s 2147477503 (s 2147483647 (b 4261412863 [1879] (d [9241,21407] l) (d [2267,6761,9241,21407] l)) (b 4261412863 [1879] (d [200609] l) (d [2267,6761,21407] l))) (s 2147483647 (b 4261412863 [1879] (d [677,9241,200609] l) (d [677,2267,6761,9241,21407] l)) (b 4261412863 [1879] l l))))))))))) (d [619,4993] (s 139845631 (s 255852511 (e (s 511705021 (s 532610821 (s 1023410041 (e (s 2147477503 h48 h48)) h1) (s 1023410041 (e h50) h1)) (s 532610821 h2 h2))) (e (s 532610821 h1 h1))) (s 227112583 (s 255852511 (e (s 511705021 (s 532610821 (s 1023410041 h1 h1) (s 1023410041 h1 h1)) (s 532610821 h1 h1))) (e (s 532610821 l h1))) (s 255852511 (s 413032447 (s 511705021 (e (s 1023410041 h1 h1)) h1) (s 511705021 (s 532610821 (s 832569343 (s 1023410041 h1 h1) (s 1023410041 l l)) (s 832569343 (s 1023410041 h1 h1) (s 1023410041 l l))) (s 532610821 (s 832569343 l l) (s 832569343 h1 (s 1110024703 l l))))) (s 413032447 h1 (s 532610821 (s 832569343 l l) (s 832569343 l l)))))))))))) (s 10659871 (d [907] (s 21319741 (e (s 54493183 u (e (e (e (s 832569343 (e (s 2147477503 (s 2147483647 (s 2728926847 l l) l) (s 2147483647 (s 2728926847 l l) l))) (s 1664933041 h50 (s 2147477503 h48 h48)))))))) (e (s 54493183 (d [1423] (e (d [1741] l))) (d [1423] h1))))) (s 11184127 (s 12984703 u (b 22368253 [907] (s 31981567 u (s 54493183 u (s 80545741 (e (e (e (e (s 2147477503 u (s 2147483647 u (d [743,21407] (e (e (e (s 41239419391 l l))))))))))) (e (e (s 511703623 (s 832569343 h1 (s 1664933041 l l)) (s 832569343 (d [2423] l) (b 1664933041 [2423] l l)))))))) (s 31981567 (s 54493183 (e (e (e (s 832569343 (e (s 2147477503 h48 h48)) (s 1664933041 h50 h50))))) (e (e (e (s 832569343 l l))))) (s 54493183 h17 (s 80545741 h2 h2))))) (s 12984703 (s 25814527 h46 (d [2731] (e (s 139845631 h1 h1)))) (b 25814527 [907] (s 31981567 (s 36612607 (e (s 73225213 h17 h2)) (s 54493183 h2 h2)) (s 34896391 (e (d [523] l)) (s 36612607 (e (s 73225213 h2 h1)) (s 54493183 (d [6607] h1) (d [6607] h1))))) (s 31981567 (s 36612607 (e (s 73225213 h2 h1)) (b 54493183 [2731] (e (s 139845631 l h1)) (d [4993] (s 139845631 l l)))) (s 34896391 (e (d [523] l)) (s 36612607 (s 63463423 (s 73225213 h1 h1) (s 73225213 (s 98417887 l h1) (s 98417887 l h1))) (b 54493183 [2731] (s 63463423 h1 (b 98417887 [6607] l (s 139845631 l l))) (s 63463423 h1 (b 80545741 [4993] l (b 98417887 [13009] l l)))))))))))))))) (s 2288287 (e (b 7995391 [2269] (e (s 15990781 u (s 25814527 (e (d [619] (e (s 255852511 (e (s 511705021 h1 h1)) h1)))) (e (d [619] h1))))) (e (s 25814527 (s 31981567 h2 h2) (s 31981567 h2 (s 63463423 l (s 98417887 l l))))))) (s 2664967 (s 3405823 u (e (e (d [907] h1)))) (s 3405823 (e (s 7995391 (s 11184127 (s 15990781 (s 22368253 (e (e (e (e (e (s 832569343 (e (s 2147477503 h48 h48)) (e h50))))))) h46) (s 22368253 (e (d [619] h1)) (e (d [619] h1)))) (s 15990781 (s 25814527 (e (d [2137] h1)) (d [2731] (d [2137] l))) (s 25814527 (e (d [619,2137] l)) (d [2731] (d [619,2137] l))))) (s 10659871 (e (s 21319741 h2 h2)) (s 11184127 (e (s 22368253 (s 31981567 h2 h1) (s 31981567 h1 h1))) (e (s 25814527 (s 31981567 h1 h1) (s 31981567 (d [2731] l) (b 63463423 [16381] l l)))))))) (s 6758431 (s 7995391 (d [2113] (s 15990781 h2 h2)) (d [6397] h1)) (s 7995391 (s 11184127 (s 15990781 (b 22368253 [907] h1 h1) (b 22368253 [907] h1 h1)) (s 15990781 (b 25814527 [907] (s 36612607 l l) (s 36612607 l l)) (b 25814527 [907] l (s 36612607 l l)))) (s 10659871 (d [907] l) (s 11184127 (s 12984703 h36 (b 22368253 [907] h35 h35)) (s 12984703 h38 (b 25814527 [907] l l))))))))))))) (s 1320421 (b 2096893 [991] (s 2664967 u (e (s 7995391 (b 11184127 [2131] (s 15990781 (s 16777183 (s 22368253 u (e (e (e (e (e (e h48))))))) (s 22368253 (e h46) h17)) (s 16777183 (s 22368253 (e (d [619] (e (s 255852511 (e (s 511705021 h1 h1)) h1)))) (e (d [619] h1))) (s 22368253 (e (d [619] h1)) (e (d [619] l))))) (s 15990781 (s 16777183 (e (d [2731] h1)) (e (d [2731] h1))) (s 16777183 (e (d [619,2731] h1)) (e (d [619,2731] l))))) (b 10659871 [4957] (s 16777183 (s 21319741 h2 h1) (s 21319741 h1 h1)) (s 11184127 (s 16777183 (s 22368253 (s 31981567 h2 h2) (s 31981567 h1 h1)) (s 22368253 (s 31981567 h1 h1) (s 31981567 h1 h1))) (s 16777183 (s 31981567 (d [2731] l) (b 63463423 [2731] l l)) (s 31981567 (d [2731] l) (b 63463423 [2731] l l)))))))) (s 2664967 (e (d [2131] h62)) (e (s 7995391 (b 11184127 [2131] (s 15990781 l l) (s 15990781 h62 h62)) (b 10659871 [4957] l (s 11184127 h43 h43)))))) (s 1613407 (b 2096893 [991] (s 2288287 (d [599] (b 7995391 [2017] u (e (s 16777183 u (s 31981567 (e h46) h17))))) (b 3405823 [599] (e (s 7995391 (e (s 15990781 u (s 16777183 (e (d [619] (e (b 255852511 [14947] u (e (e (e (s 2147483647 (d [1283,21407] (b 4686412447 [9241] h1 h1)) (d [1283,200609] (s 4686412447 l h1)))))))))) (e (d [619] (e (b 255852511 [14947] l l))))))) (e (s 16777183 (s 31981567 h2 (e (d [6607] l))) (s 31981567 h2 (e (d [6607] l))))))) (e (s 7995391 (e (s 15990781 (s 16777183 (e (s 36612607 h1 (s 54493183 l l))) (e (s 36612607 l (s 54493183 l l)))) (s 16777183 (e (s 36612607 l (s 54493183 l l))) (e (s 36612607 l l))))) (s 12984703 h62 (s 16777183 h35 h35)))))) (s 2288287 (d [599] (b 7995391 [2017] (e (s 15990781 (s 16777183 h2 h1) h62)) (e (s 16777183 h35 h35)))) (b 3405823 [599] (e (s 7995391 (e (s 15990781 h62 h62)) (e (s 16777183 h35 h35)))) (e (s 7995391 h1 (s 12984703 l l)))))) (s 1689607 (b 2096893 [991] (e (s 7995391 (e (s 15990781 (s 16777183 h2 h2) (s 16777183 (e (d [619] l)) h1))) (e (s 16777183 h35 h35)))) (e (s 7995391 h1 h1))) (b 2096893 [991] (s 2288287 (e (b 7995391 [2269] (e (s 15990781 (s 16777183 (s 25814527 l h1) h38) (s 16777183 h38 h38))) (e (s 16777183 h38 h38)))) (s 2664967 (s 3405823 (e (e h62)) (e (e h43))) (s 3405823 (e (s 7995391 (s 11184127 (s 15990781 (s 16777183 (s 22368253 h1 h1) h36) (s 16777183 h36 h36)) (s 15990781 (s 16777183 h38 h38) (s 16777183 h38 h38))) (s 10659871 h43 (s 11184127 h43 (s 16777183 h38 h38))))) (s 6758431 (s 7995391 (d [2113] l) (d [2113] l)) (s 7995391 (s 11184127 (s 15990781 l l) (s 15990781 l l)) (s 10659871 l (s 11184127 l (s 12984703 l l)))))))) (s 2288287 (e (b 7995391 [2269] h1 h1)) (s 2664967 (s 3405823 h2 h2) (s 3405823 (e (s 7995391 (s 11184127 l (s 15990781 l l)) (s 10659871 l h44))) (s 6758431 h29 (s 7995391 h44 (s 10659871 l l))))))))))) (s 1048573 (s 1320421 (d [991] (s 2664967 (e (d [4957] h10)) (e (s 7995391 (b 11184127 [2131] (s 15990781 l l) (s 15990781 h10 h10)) (b 10659871 [2131] l (s 11184127 h10 h10)))))) (s 1613407 (b 2288287 [991] (d [599] (b 7995391 [2017] (e (s 15990781 h10 h10)) h37)) (b 3405823 [599] (e (s 7995391 (e (s 15990781 h10 h10)) h37)) (e (s 7995391 h1 (s 12984703 l l))))) (s 1689607 (d [991] (e (s 7995391 h1 h1))) (b 2288287 [991] (e (b 7995391 [2017] h1 h1)) (s 2664967 (s 3405823 h2 h2) (s 3405823 (e (s 7995391 (s 11184127 l (s 15990781 l l)) (s 10659871 l h44))) (s 6758431 h29 (s 7995391 h44 (s 10659871 l l))))))))) (s 1320421 (d [991] (s 2664967 (e (d [2131] l)) (e h29))) (s 1613407 (b 2288287 [991] (d [599] (b 7995391 [2269] l l)) (b 3405823 [599] (e h29) h1)) (s 1689607 (d [991] h1) (b 2288287 [991] (e (b 7995391 [2017] l l)) (s 2664967 (s 3405823 h1 h1) (s 3405823 h1 (s 6758431 l l)))))))))) (s 699007 (s 1048447 (s 1320421 (b 2096893 [991] (e (s 7995391 (d [4957] l) (d [4957] l))) (e h29)) (b 2096893 [991] (s 3405823 (e h29) h1) (s 3405823 h1 h1))) (s 1320421 (d [991] h1) (d [991] (s 3405823 l l)))) (s 1048447 (s 1320421 (b 2096893 [991] (s 2664967 l h1) (s 2664967 l h1)) (s 1613407 (b 2096893 [991] (s 2288287 (d [599] l) (b 3405823 [599] h1 h1)) (s 2288287 (d [599] l) (b 3405823 [599] h1 h1))) (s 1689607 (b 2096893 [991] h1 h1) (b 2096893 [991] (s 2288287 h1 (s 2664967 l (s 3405823 h1 (s 6758431 l l)))) (s 2288287 h1 (s 2664967 l (s 3405823 h1 (s 6758431 l l)))))))) (s 1320421 (d [991] (s 2664967 l h1)) (s 1613407 (b 2288287 [991] l (b 3405823 [599] l l)) (s 1689607 (d [991] l) (b 2288287 [991] l (s 2664967 l (s 3405823 l l)))))))))))))))))))) (s 12703 (s 15493 u (s 20983 (e (e (s 131071 u (s 167863 u (e (s 524287 u (e (s 1689607 u (e (s 3405823 u (s 6758431 u (e (s 21318727 (d [3617] (s 54493183 h1 h1)) (d [3617] (s 54493183 (s 85274911 l l) (s 85274911 l l)))))))))))))))) (s 31231 (e (e (s 131071 (e (e (s 524287 (s 699007 (s 1048573 (e (s 3405823 l l)) (e (s 3405823 l l))) (s 1048573 (b 1689607 [643] h1 (s 2288287 l (s 3405823 l l))) (b 1689607 [643] h1 (s 2288287 l l)))) (s 699007 h2 (d [643] (s 1689607 l l)))))) (e (e (s 524287 (s 699007 l h28) h19)))))) (e (e (s 131071 (e (s 335743 l h21)) h1)))))) (s 15493 (e (s 34141 (e (s 68281 (s 131071 (e (e (s 524287 (e (s 1048573 (s 1983103 l l) (s 1983103 l l))) h1))) (e (e h20))) (s 131071 (e (s 273127 h20 h20)) h1))) (e (s 131071 h1 h1)))) (s 20983 (e (e (s 131071 (s 167863 l l) l))) (s 31231 (s 34141 (e (s 68281 (s 131071 h2 h1) (s 131071 h1 h1))) (e (s 131071 h1 l))) (s 34141 (e (s 68281 (s 131071 h1 l) h22)) (e h22)))))))))) (s 1951 (s 3301 u (s 5503 (s 8191 u (s 10321 u (s 12703 u (s 15607 u (e (e (e (s 131071 (s 249727 (e (s 524287 (s 572311 l (s 660607 l (b 1048573 [887] l l))) (s 572311 l l))) (e (s 524287 (s 572311 l l) l))) (s 249727 h1 h1))))))))) (s 8191 (s 10321 u (s 12703 (s 15607 u (s 16381 u (e (e (s 71551 (s 131071 u (s 249727 u (s 262111 u (e (s 524287 u (b 1048447 [967] u (e (b 3995647 [839] (e (d [2647] (d [1531] (d [887] l)))) (s 7928863 h37 h37))))))))) (s 131071 (s 249727 (s 262111 u (d [503] (s 524287 (s 567943 u (s 699007 u (b 851863 [887] u (s 1048447 u (s 1048573 u (d [643] (b 4194271 [1069] (s 4579327 (e (b 16777183 [1531] (b 33554167 [887] (d [2143] l) (d [2143] l)) (b 33554167 [887] l l))) (s 9087103 (b 16777183 [1531] h41 h41) (s 11184127 (b 16777183 [557,1531] (s 22368253 h41 h41) (s 22368253 h41 h41)) (b 16777183 [557,1531] (s 17479327 (s 27046681 l l) (s 27046681 l l)) (s 17479327 (s 27046681 l l) (s 27046681 l l)))))) (s 4579327 (e (b 16777183 [1531] (b 33292033 [887] l l) (b 33292033 [887] l l))) (s 9087103 (b 16777183 [1531] l l) (s 11184127 (s 13631383 (b 16777183 [1531] l l) (b 16777183 [557,1531] h36 h36)) (s 13631383 (b 16777183 [1531] l l) (b 16777183 [557,1531] (s 17479327 l (s 27046681 l l)) (s 17479327 l (s 27046681 l l)))))))))))))) (s 567943 (s 1048447 (e (s 2096893 u (e (s 4194271 u (s 4543543 u (e (e (e (s 67108351 (s 127860223 h1 h1) (s 127860223 l l)))))))))) (e (e (s 4194271 (s 4543543 h37 h37) (s 4543543 h37 h37))))) (s 699007 (s 851863 (e (e (s 4194271 u (d [953] (e (s 22368223 (e h39) (e h39))))))) (s 1048447 (e (s 2096893 u (e (s 4194271 (e (e (s 18174181 (s 33554167 (e (s 127860223 l l)) (e (s 127860223 l l))) (s 22368223 (b 33554167 [4007] (e (s 109038487 l (s 109051903 (s 127860223 l l) (s 127860223 l l)))) (e (s 109038487 l l))) (b 33554167 [4007] (e (s 72696727 l (s 109038487 l l))) (e (s 72696727 l l))))))) (e (s 13631383 (s 22368223 h1 h1) (s 18174181 h1 (s 22368223 (d [6803] l) (d [4007] l))))))))) (e (e (s 4194271 h37 (e h40)))))) (b 851863 [887] (d [643] (e (s 4194271 (d [953] h44) (d [953] l)))) (s 1048447 (d [643] (s 2096893 (d [1069] (s 4194271 (s 4579327 h2 (s 9087103 l (s 11184127 l (s 17479327 l l)))) (s 4579327 h2 (s 9087103 l h44)))) (d [1069] (s 4194271 (s 4579327 h1 (s 9087103 l l)) (s 4579327 h1 (s 9087103 l l)))))) (d [643] (d [1069] (s 4194271 (s 4579327 l (s 9087103 l l)) (s 4579327 l (s 9087103 l l)))))))))))) (s 262111 (d [503] (s 524221 (s 524287 u (s 567943 u (s 699007 u (d [643,887,967] (s 2181217 (s 4194271 (e (d [1447] h1)) h45) (b 3995647 [1069] (s 4194271 (s 4579327 (d [2647] (d [1447] h41)) (b 9087103 [2647] (d [1447] h41) (s 11184127 (d [1447] (s 22368253 h41 h41)) (b 17479327 [1447] h41 h41)))) (s 4579327 (d [3019] (d [1447] h42)) (b 9087103 [2647] h8 (s 11184127 (s 13631383 l (b 22368253 [1447] l l)) (s 13631383 (b 17479327 [1447] l l) (b 17479327 [1447] l l)))))) (s 4194271 (s 4579327 (s 7928863 h45 h45) (s 7928863 (e (b 17479327 [1447] l l)) (s 8724871 h8 (s 9087103 h8 (s 10738303 h8 (s 11184127 h8 (b 17479327 [1447] l l))))))) (s 4579327 (s 7928863 h1 h1) (s 7928863 h40 (s 8724871 h8 (s 9087103 h8 (s 10738303 h40 (s 11184127 l h40))))))))))))) (s 524287 (s 567943 u (s 699007 u (b 1048573 [887,967] (d [643] (s 2181217 u (b 3995647 [1069] u (s 4194271 u (s 4579327 u (s 7928863 (s 13631383 u (s 17479327 u (d [761] (b 67108351 [1213] u (s 73269247 u (s 90166183 u (s 109051903 u (e (s 436206367 (d [103291] (d [8941] (s 2147483647 (s 2727528871 (d [9241] (d [1471] h1)) (d [9241] h9)) (s 2727528871 (e h9) (e h9))))) (d [587,5197] (d [829,1889,8941] (s 2147477503 (s 2147483647 (s 2727528871 (s 3489634303 h47 h47) (s 3489634303 h47 (b 4689231871 [9241] l h9))) (s 2727528871 (s 3489634303 l l) (s 3489634303 l (s 4689231871 l l)))) (s 2147483647 (s 2727528871 (s 3489634303 l h47) (s 3489634303 (d [677,1471,9241] l) (b 4689231871 [9241] l l))) (s 2727528871 (s 3489634303 l l) (s 3489634303 l l))))))))))))))) (s 8724871 (e (s 33292033 u (d [761] (s 67108351 (e (s 206499967 u (s 279195871 u (b 536866807 [5197] u (e (e (s 2147477503 (s 2147483647 u (s 4261412863 (d [1471] (d [761] (e (e (s 71474143231 (d [28627] (d [1511] (b 549686607871 [109229] u (d [18583] (e (s 2199006445567 (d [13367] (b 6819012675583 [4421] h1 h1)) (d [13367] (s 6819012675583 l h1)))))))) (d [28627] (d [1511] (b 549686607871 [109229] (d [18583] l) (d [18583] l))))))))) (d [1471] (d [761] h2)))) (s 2147483647 (s 4261412863 (d [1471,9241] (d [761] (e (e (s 71474143231 (d [28627] (e (b 549686607871 [109229] u (d [18583] (d [24169] (s 2199006445567 (d [13367] (b 6819012675583 [4421] (s 8796067856383 h1 h1) (s 8796067856383 h1 h1))) (d [13367] (s 6819012675583 (s 8796067856383 l l) (s 8796067856383 l l))))))))) (d [28627] (e (b 549686607871 [109229] (d [18583] l) (d [18583] l))))))))) (d [1471,9241] (d [761] h2))) (s 4261412863 (d [1471] (d [761] h1)) (d [1471] h4)))))))))) (e (s 206499967 (s 279195871 (d [5197] (d [8941] h50)) (d [5197] (d [8941] h50))) (s 279195871 (d [5197] (d [8941] h50)) (d [5197] (d [8941] l))))))))) (s 9087103 (e (d [761] (b 67108351 [3109] (e (s 255721471 (e (s 511442941 u (b 536866807 [5197] u (e (e (s 2147477503 (s 2147483647 (e (d [761,1471,9241] h2)) (e (d [761,1471] h1))) (s 2147483647 (e (d [761,1471,9241] h1)) (e (d [761,1471] h1))))))))) (e (b 536866807 [5197] (s 1022757121 (e (b 2147477503 [104347] (s 2147483647 (e (d [1471,464773] l)) (e h9)) (s 2147483647 (e h47) h1))) (d [7417] (s 2147477503 (s 2147483647 (s 4091543551 h47 (d [1471,464773] l)) (s 4091543551 l l)) (s 2147483647 (s 4091543551 h47 h47) (s 4091543551 l l))))) (s 1022757121 (e (b 2147477503 [19603] (s 2147483647 h1 h1) (s 2147483647 h1 h1))) (d [7417] (s 2147477503 (s 2147483647 (s 4091543551 l l) (s 4091543551 l l)) (s 2147483647 (s 4091543551 l l) (s 4091543551 l l))))))))) (e (s 255721471 (e (s 511442941 (d [5197] l) (d [5197] l))) (e (b 1022757121 [103291] l l))))))) (s 10738303 (s 13631383 u (e (s 33292033 (d [761] (s 109051903 u (e (s 436206367 (d [5197] (e (s 2147483647 h1 l))) (b 865592857 [5197] (e (b 2147477503 [126097] h48 h48)) (e (s 2147477503 h48 h48))))))) (d [761] (s 67108351 (s 109051903 (s 206499967 (e (b 536866807 [5197] (d [547] (e (s 2147477503 (s 2147483647 h1 l) (s 2147483647 h1 l)))) (d [547] h1))) (e (b 536866807 [5197] (d [547] h1) (d [547] h1)))) (s 167781223 (e h65) (s 206499967 (e (s 436206367 h65 h65)) (e (s 436206367 h65 (b 536866807 [5197] (s 865599487 l l) (s 865599487 l l))))))) (s 109051903 (s 206499967 (e (d [5197] l)) (e (d [103291] l))) (s 167781223 (e (d [5197] l)) (s 206499967 h1 h1)))))))) (s 11184127 (s 13631383 u (s 22368253 u (d [761] (b 67108351 [20563] (s 109051903 (e (s 255721471 (e (s 511442941 (b 536866807 [5197] (d [547] h1) (d [547] h1)) (b 536866807 [5197] (d [547] h1) (d [547] h1)))) (e (b 536866807 [5197] (b 1022757121 [547] l (d [7417] l)) (b 1022757121 [547] l l))))) (e (s 255721471 (s 436206367 (s 511442941 h65 h65) (s 511442941 h65 h65)) (s 436206367 (b 536866807 [5197] l l) (b 536866807 [5197] (s 1022757121 l l) (s 1022757121 l l)))))) (s 109051903 (e (s 255721471 (e (s 511442941 (d [547,5197] l) (d [547,5197] l))) h1)) (e (s 255721471 (s 436206367 l l) (s 436206367 l l)))))))) (s 13631383 (s 17479327 u (d [761,2819] (d [3109,16381] (s 90166183 (e (s 206499967 (s 255721471 l l) (s 255721471 h1 h1))) (e (s 206499967 (s 255721471 l l) (s 255721471 l l))))))) (s 17479327 (s 33292033 (d [761,1259,3109] (s 109051903 (e (s 255721471 h1 h1)) (e (s 255721471 (s 436206367 l l) (s 436206367 l l))))) (d [761,1259,20563] (s 67108351 (s 109051903 (e (s 255721471 h1 h1)) (e (s 255721471 l l))) (s 109051903 (e (s 255721471 l l)) h1)))) (b 33292033 [2819] (d [761,20563] (s 73269247 h1 (s 90166183 (s 109051903 h1 h1) (s 109051903 h1 h1)))) (d [761,1213,2731,3109] (s 67108351 (s 73269247 h1 (s 90166183 (s 109051903 (s 206499967 l l) (s 167781223 l l)) (s 109051903 (s 206499967 l l) (b 167781223 [1759] l l)))) (s 73269247 h1 (s 90166183 (s 109051903 (s 206499967 l l) (s 167781223 l l)) (s 109051903 (s 206499967 l l) (b 167781223 [1759] l l))))))))))))))))))) (d [643] (s 2181217 (s 4194271 (e (e (s 16777183 (b 33554167 [761] h1 h1) h56))) (e (e (s 16777183 h42 h42)))) (b 3995647 [1069] (s 4194271 (s 4579327 (d [2647] (s 16777183 (b 33554167 [761] h1 h1) (b 33554167 [761] h1 h1))) (b 9087103 [3019] (s 16777183 h56 h56) (s 11184127 (b 16777183 [557] (s 22368253 (b 33554167 [761] h1 h1) h56) (s 22368253 h56 h56)) (b 16777183 [557] (s 17479327 h56 h56) (s 17479327 h56 h56))))) (s 4579327 (d [3019] (s 16777183 h42 h42)) (b 9087103 [3019] h43 (s 11184127 (s 13631383 h43 (b 16777183 [557] h36 h36)) (s 13631383 (s 16777183 (s 17479327 l h4) (s 17479327 l h4)) (b 16777183 [557] (s 17479327 l h42) (s 17479327 l h42))))))) (s 4194271 (s 4579327 (s 7928863 (e (s 16777183 h56 h56)) (e (s 16777183 h56 h56))) (s 7928863 (d [557] (s 16777183 (s 17479327 l h56) (s 17479327 l h56))) (s 8724871 h43 (s 9087103 h43 (s 10738303 (b 16777183 [557] h56 h56) (s 11184127 (b 16777183 [557] h36 h36) (b 16777183 [557] (s 17479327 l (b 33554167 [761,2819] l l)) (s 17479327 l (b 33554167 [761,2819] l l))))))))) (s 4579327 (s 7928863 (e h43) (e h43)) (s 7928863 (s 13631383 l (b 16777183 [557] l l)) (s 8724871 h43 (s 9087103 h43 (s 10738303 h40 (s 11184127 h40 (s 13631383 l (b 16777183 [557] l l))))))))))))))) (s 567943 (d [967] (e (s 3995647 (s 4194271 (s 4543543 (d [2647] (e h56)) (d [2647] h1)) (s 4543543 (d [2647] h1) (d [3019] h1))) (s 4194271 (s 4543543 h2 h2) (s 4543543 h2 h1))))) (s 699007 (d [967] (e (s 3995647 (s 4194271 (d [3019] h1) (d [3019] h40)) (s 4194271 h2 h1)))) (d [643,887,967] (s 2181217 h30 (b 3995647 [1069] (s 4194271 (s 4579327 l (b 9087103 [2647] l l)) (s 4579327 l (b 9087103 [2647] l l))) (s 4194271 (s 4579327 l h25) (s 4579327 l h25)))))))))) (d [503] (s 524287 (s 567943 (b 1048447 [967] (s 1048573 (s 2096893 (s 3995647 (s 4194271 (s 4543543 (d [3019] (e (s 33554167 (e h46) h46))) (d [2647] (e (s 33554167 h1 h1)))) (s 4543543 (d [3019] (e (e h39))) (d [3019] h2))) (s 4194271 (s 4543543 (e (e (s 33554167 (d [3109] l) (d [3109] l)))) (e (e h41))) (s 4543543 h17 h2))) (s 3995647 (s 4194271 (s 4543543 (d [3019] (e h41)) (d [2647] h1)) (s 4543543 (d [2647] h1) (d [2647] h1))) (s 4194271 (s 4543543 h2 h2) (s 4543543 h2 h2)))) (s 2096893 (s 3995647 (s 4194271 (s 4543543 (d [3019] h43) (d [2647] h43)) (s 4543543 (d [3019] h43) h14)) (s 4194271 (s 4543543 (e h43) h1) (s 4543543 h1 h1))) (s 3995647 (s 4194271 (s 4543543 h11 h11) (s 4543543 h11 h14)) (s 4194271 (s 4543543 h1 h1) (s 4543543 h1 h1))))) (s 1048573 (e (s 3995647 (s 4194271 (s 4543543 h11 h14) (s 4543543 h11 h14)) (s 4194271 (s 4543543 h1 h1) (s 4543543 h1 h1)))) (e h34))) (s 699007 (s 851863 (b 1048573 [967] (e (s 3995647 (s 4194271 (d [953,3019] h1) (d [953,2647] h1)) (s 4194271 (d [953] h1) (d [953] h1)))) (e (s 3995647 (s 4194271 (d [953,2647] l) (d [953,2647] l)) (s 4194271 (d [953] l) (d [953] l))))) (b 1048447 [967] (s 1048573 (s 2096893 (s 3995647 (s 4194271 (d [3019] (e (s 18174181 h41 (s 22368223 h41 h41)))) (d [2647] (s 13631383 (s 22368223 l l) (s 18174181 l l)))) (s 4194271 h2 (e h40))) (s 3995647 (s 4194271 (d [2647] h1) (d [3019] h40)) (s 4194271 h2 (e h40)))) (s 2096893 (s 3995647 (s 4194271 (d [3019] (d [557] l)) h14) h61) (s 3995647 (s 4194271 h14 h11) h61))) (s 1048573 (e (s 3995647 (s 4194271 h14 h11) h61)) (e (s 3995647 h30 h30))))) (b 851863 [887] (b 1048573 [967] (d [643] (s 3995647 (s 4194271 (d [953,3019] l) (d [953,2647] l)) (s 4194271 (b 7928863 [953] l l) (b 7928863 [953] l l)))) (d [643] h34)) (b 1048447 [967] (s 1048573 (b 2096893 [643] (s 2181217 h61 (b 3995647 [1069] (s 4194271 (s 4579327 h14 (b 9087103 [2647] l l)) (s 4579327 h11 (b 9087103 [2647] l l))) (s 4194271 (s 4579327 h25 h25) (s 4579327 h25 h25)))) (s 2181217 h61 (b 3995647 [1069] (s 4194271 (s 4579327 h14 (b 9087103 [2647] l l)) (s 4579327 h14 (b 9087103 [2647] l l))) (s 4194271 (s 4579327 h25 h25) (s 4579327 h25 h25))))) (b 2096893 [643] (s 2181217 h30 (b 3995647 [1069] (s 4194271 (s 4579327 l (b 9087103 [2647] l l)) (s 4579327 l (b 9087103 [3019] l l))) (s 4194271 (s 4579327 l h25) (s 4579327 l h25)))) (s 2181217 h30 (b 3995647 [1069] h30 h30)))) (s 1048573 (d [643] (s 2181217 h30 (b 3995647 [1069] h30 h30))) (d [643] (s 2181217 h30 (b 3995647 [1069] l l)))))))) (s 567943 (b 1048447 [967] (e (s 2096893 h34 h34)) h1) (s 699007 (s 851863 (d [967] h1) (b 1048447 [967] (e (s 2096893 h34 h34)) (e h34))) (b 851863 [887] (d [643,967] h1) (b 1048447 [967] (d [643] (s 2096893 (s 2181217 l (b 3995647 [1069] l l)) (s 2181217 l (b 3995647 [1069] l l)))) h3)))))))) (s 249727 (s 262111 (d [503] (s 524221 (s 524287 (s 567943 (s 1048573 (e (e (s 4543543 u (e (d [1447] (e (e (s 127860223 l l)))))))) (e (e (s 4543543 (e (b 16777183 [1447] l l)) (e (b 16777183 [1447] l l)))))) (s 699007 (s 1048573 (e (e (e (d [1447] (s 18174181 h1 (s 22368223 h1 h1)))))) (e (e (e (d [557,1447] l))))) (b 1048573 [887] (d [643] (d [1069] (s 4579327 h1 (s 9087103 l l)))) (d [643] (d [1069] (s 4579327 l (s 9087103 l l))))))) (s 567943 h17 (s 699007 h17 (d [643,887] h1)))) (s 524287 (s 567943 (s 1048573 (e (e (s 4543543 h1 h1))) h2) (s 699007 (s 1048573 h17 h2) (b 1048573 [887] (d [643] (d [1069] l)) (d [643] (d [1069] l))))) (s 567943 h2 (s 699007 h2 (d [643,887] h1)))))) (d [503] (s 524287 (s 567943 (s 1048447 (s 1048573 h33 h33) h60) (s 699007 (s 851863 h60 (s 1048447 (s 1048573 h58 h33) h60)) (b 851863 [887] (s 1048573 h3 h3) (s 1048447 (s 1048573 (b 2096893 [643] (d [1069] l) (d [1069] l)) (b 2096893 [643] l l)) (s 1048573 h3 h3))))) (s 567943 h31 (s 699007 (s 851863 l (s 1048447 h1 h1)) (b 851863 [887] h3 (s 1048447 h3 h3))))))) (s 262111 (d [503] (s 524221 (s 524287 (s 567943 (b 1048573 [967] (e h34) h1) (s 699007 (b 1048573 [967] (e h34) (e h34)) (b 1048573 [887,967] (d [643] (s 2181217 l (b 3995647 [1069] l l))) h3))) (s 567943 (d [967] h1) (s 699007 (d [967] l) (d [643,887,967] l)))) (s 524287 (s 567943 (b 1048573 [967] h1 h1) (s 699007 (b 1048573 [967] h1 h1) (b 1048573 [887,967] h3 h3))) (s 567943 (d [967] l) (s 699007 (d [967] l) (d [643,887,967] l)))))) (d [503] (s 524287 (s 567943 (b 1048447 [967] l l) (s 699007 (s 851863 l (b 1048447 [967] l l)) (b 851863 [887] (b 1048573 [967] l l) (b 1048447 [967] (s 1048573 (b 2096893 [643] l l) (b 2096893 [643] l l)) (s 1048573 h3 h3))))) (s 567943 l (s 699007 l (b 851863 [887] l l))))))))))))) (s 15607 (s 16381 u (e (s 34141 u (e (s 71551 (s 131071 (s 262111 (s 499423 (s 524221 u (s 524287 u (e (s 1613407 (d [839] (b 4194271 [599] h2 h2)) (d [839] (s 4194271 h2 h1)))))) (s 524221 (s 524287 u (e (s 1613407 (d [839] (b 4194271 [599] h45 h45)) (d [839] h61)))) (s 524287 (e (s 1048573 (s 1613407 (d [839] (b 4194271 [599] u (e (e (d [761] h1))))) (d [839] (s 4194271 (e (d [1753] h38)) (e (d [1753] h38))))) (s 1613407 (d [839] (b 4194271 [599] h2 h2)) (d [839] (s 4194271 (e (d [1753] l)) h1))))) (e (s 1613407 (d [839] (b 4194271 [599] l l)) (d [839] h30)))))) (s 499423 (s 524287 (s 1048447 (s 1048573 (s 1613407 (s 2096893 (d [599,839] (s 4194271 (e (e (e (s 33554167 (s 63926143 l l) (s 63926143 l l))))) h17)) (d [599,839] (s 4194271 h2 h2))) (s 2096893 (d [839] (s 4194271 h2 h2)) (d [839] (s 4194271 h2 h2)))) (s 1613407 (s 2096893 (d [599,839] (s 4194271 h2 h1)) (d [599,839] h61)) (s 2096893 (d [839] h61) (d [839] h61)))) (s 1048573 (s 1613407 (d [839] (b 4194271 [599] h1 h1)) (d [839] h61)) (s 1613407 (d [839] (b 4194271 [599] l l)) (d [839] h30)))) (s 1048447 (s 1613407 (s 2096893 (d [599,839] l) (d [599,839] l)) (s 2096893 h5 h5)) (s 1613407 h5 h5))) (s 524287 (s 1048447 (s 1048573 (s 1613407 (s 2096893 (d [599,839] h61) (d [599,839] l)) (s 2096893 (d [839] h61) h5)) (s 1613407 (s 2096893 (d [599,839] l) (d [599,839] l)) (s 2096893 h5 h5))) (s 1048573 (s 1613407 h5 h5) (s 1613407 h5 h5))) (s 1048447 (s 1613407 l h33) h26)))) (s 262111 (s 499423 (s 524221 (s 524287 (e (s 1048573 (s 1613407 h5 h5) (s 1613407 h5 h5))) (e h26)) (s 524287 (e (s 1048573 (s 1613407 l h5) (s 1613407 l h5))) (e h26))) (s 524221 (s 524287 (e (s 1048573 (s 1613407 l h5) h26)) (e h26)) (s 524287 (e (s 1048573 h26 h26)) h1))) (s 499423 (s 524287 (s 1048447 (s 1048573 h26 h26) (s 1048573 h26 h26)) h31) (s 524287 h31 h31)))) (s 131071 (s 262111 (b 405781 [503] (s 524221 (s 524287 (s 699007 (s 811561 h60 h60) (s 811561 (s 1048573 h26 h26) (s 1048573 h26 h26))) (s 699007 l (s 811561 h26 h26))) (s 524287 (s 699007 (s 811561 h28 h28) (s 811561 (s 1048573 h26 h26) (s 1048573 h26 h26))) (s 699007 l (s 811561 l l)))) (s 499423 (s 524221 (s 524287 (s 567943 h60 (s 660607 (s 699007 (s 1048573 (s 1321213 h1 h1) (s 1321213 h1 h1)) (s 1048573 (s 1321213 h1 h1) (s 1321213 h1 h1))) (s 699007 h60 (b 1048573 [887] h26 h26)))) (s 567943 h1 (s 660607 (s 699007 l (s 1321213 l l)) (s 699007 h1 (d [887] l))))) (s 524287 (s 567943 h28 (s 660607 (s 699007 h28 (s 1048573 (s 1321213 l l) (s 1321213 l l))) (s 699007 h60 (b 1048573 [887] h26 h26)))) (s 567943 h1 (s 660607 (s 699007 l (s 1321213 l l)) (s 699007 h1 (d [887] l)))))) (s 524221 (s 524287 (s 567943 h28 (s 660607 (s 699007 h28 (s 1048573 (s 1321213 l l) (s 1321213 l l))) (s 699007 h60 (b 1048573 [887] h26 h26)))) (s 567943 h1 (s 660607 (s 699007 l (s 1321213 l l)) (s 699007 h1 (d [887] l))))) (s 524287 (s 567943 h28 (s 660607 (s 699007 h28 h28) (s 699007 h28 (b 1048573 [887] l l)))) (s 567943 l (s 660607 h19 (s 699007 l (d [887] l)))))))) (b 405781 [503] (s 524287 (s 699007 l (s 811561 l l)) h19) (s 499423 (s 524287 (s 567943 h31 (s 660607 (s 699007 l h31) (s 699007 (s 851863 l l) (b 851863 [887] l h31)))) (s 567943 l (s 660607 l h19))) (s 524287 (s 567943 l (s 660607 h19 (s 699007 l (b 851863 [887] l l)))) (s 567943 l (s 660607 l l)))))) (s 262111 (b 405781 [503] (s 524221 h20 h20) (s 499423 (s 524221 (s 524287 (s 567943 l (s 660607 l l)) l) (s 524287 (s 567943 l (s 660607 l l)) l)) (s 524221 (s 524287 (s 567943 l l) l) (s 524287 (s 567943 l l) l)))) (b 405781 [503] h20 (s 499423 h20 h20))))))))) (s 16381 (e (s 34141 (e (s 68281 u (s 131071 u (s 249727 u (s 273127 u (s 524287 (d [887,967] (s 1048573 u (d [509] (b 3995647 [1069] (e (d [557,3019,3061] (s 16777183 (s 17480191 (s 27257983 l l) (s 27257983 l l)) (s 17480191 (s 27257983 l l) (s 27257983 l l))))) (s 7928863 (d [557] l) (d [557,3061] l)))))) (d [887,967] (d [509] (b 3995647 [1069] l l))))))))) (e (s 71551 (s 131071 (s 249727 (e (s 524287 (e (s 1048573 (s 1613407 (d [839] (b 4194271 [599] l l)) (d [839] h30)) (s 1613407 h5 h5))) (e (s 1613407 l h5)))) (e (s 524287 (d [967] (s 1048573 (s 1613407 l h5) (s 1613407 l h5))) (d [967] h26)))) (s 249727 (e h57) (e (s 524287 (d [967] l) (d [967] l))))) (s 131071 (s 249727 (d [503] (s 524287 (s 567943 h28 (s 660607 (s 699007 l h28) (s 699007 h28 (b 1048573 [887] l l)))) (s 567943 l (s 660607 l h19)))) (d [503] (s 524287 (s 567943 l (s 660607 l h19)) (s 567943 l (s 660607 l l))))) (s 249727 (d [503] h20) (d [503] l))))))) (e (s 34141 (e (s 68281 (s 131071 (s 249727 (s 262111 h1 h1) (s 262111 h1 h1)) h23) (s 131071 h23 h23))) (e (s 71551 (s 131071 h23 h23) (s 131071 h23 h23))))))))) (s 10321 (s 15607 (s 20641 (e (s 41281 u (e (s 131071 u (e (s 499423 (s 524287 (s 699007 (s 1048573 u (e (e (e (s 10568191 (s 16777183 (s 22368223 l l) (s 22368223 l l)) h43))))) (s 1048573 (e (e (e (s 10568191 l l)))) h17)) (s 699007 h2 h2)) (s 524287 (s 699007 (s 1048573 h17 h2) (s 1048573 h2 h2)) (s 699007 h1 h1)))))))) (e (e (s 82567 (s 131071 (s 165133 (e (s 499423 l l)) (e (s 499423 l l))) (s 165133 h1 h1)) (s 131071 h1 h1))))) (s 20641 (e (s 41281 (e (s 82561 (s 131071 (s 249727 (e (s 524287 h19 l)) (e h20)) (s 249727 h1 h1)) (s 131071 (s 249727 (s 330247 h20 h20) (s 330247 l l)) h23))) (e (s 131071 h23 l)))) (e (e (s 82567 h22 h22))))) (s 12703 (s 15607 (e (e (s 71551 (s 131071 h1 h1) (s 131071 h1 h1)))) (e (e (s 71551 h22 h22)))) (s 15607 (e (s 34141 (e (s 68281 h22 h22)) (e (s 71551 l h22)))) (e (s 34141 h1 h1)))))))) (s 3301 (s 5503 (s 8191 (s 12703 (s 16381 u (s 26407 (s 31231 u (s 52813 u (e (s 131071 u (s 262111 (s 499711 u (s 524221 u (s 524287 u (e (d [991] (e (s 7995391 (s 13520383 (s 15990781 h1 h1) (s 15990781 h1 h1)) (s 13520383 h1 h1)))))))) (s 499711 (s 524287 (s 1048447 u (s 1048573 u (e (e (e (s 13520383 (b 16777183 [1531] (e (s 63963007 l l)) h1) (b 16777183 [1531] h1 h1))))))) (s 1048447 (e (s 2096893 (e (e (s 13520383 l l))) h2)) h2)) (s 524287 (s 1048447 (s 1048573 (b 2096893 [991] (e (s 7995391 u (s 13520383 (e (s 31981567 (e (s 108163063 u (s 139809217 u (e (e (d [24907] (s 2147477503 (s 2147483647 (b 2885156863 [3697] (d [9241,200609] (d [1471] h1)) (d [9241,21407] (d [1471,4643] (d [557] l)))) (b 2885156863 [3697] (d [21407] h9) (d [21407] (d [1471,4643] l)))) (s 2147483647 (b 2885156863 [3697] (d [9241,21407] h9) (d [9241,21407] (d [1471,4643,59393] l))) (b 2885156863 [3697] (d [21407] h9) (d [21407] (d [1471,4643,194309] l))))))))))) (s 42967423 (e (s 108163063 (e (e (e (e (s 2147477503 (s 2147483647 u (d [21407] (s 5499830143 (d [1471] (e (e (d [47279] l)))) (d [1471] h2)))) (s 2147483647 (d [21407] (b 5499830143 [9241] (d [1471] (e (e (d [47279] l)))) (d [1471] h2))) (d [21407] (s 5499830143 (d [1471] h1) (d [1471] h1))))))))) h46)) (e (s 108163063 (s 139809217 (e (s 511703623 h1 (d [2423] l))) (e (s 511703623 l (d [1321,2423,22453] l)))) (s 139809217 (e (s 511703623 l l)) (e (s 511703623 l l)))))))) (e (s 31981567 (e (e (s 139809217 l h1))) (s 42967423 h2 (s 51546463 (e (s 139809217 l l)) (e (s 139809217 l l))))))))) (e (s 7995391 (s 13520383 (s 15990781 h2 h1) (s 15990781 h1 h1)) (s 13520383 h1 h1)))) (b 2096893 [991] (e (s 7995391 (s 13520383 l l) (s 13520383 l l))) (e h29))) (s 1048573 (d [991] (e h29)) (d [991] (e h29)))) (s 1048447 (d [991] h58) (d [991] h1))))))))) (s 31231 (e (e (s 131071 (s 262111 u (e (s 524287 (s 1048447 u (s 1048573 u (d [701] (s 4194271 (e (d [1531] (s 16777183 (s 33554167 h1 h1) h41))) (e (d [1531] h62)))))) (s 1048447 (d [701] (s 2096893 (e (s 4194271 h2 h2)) (e (s 4194271 h2 h1)))) (d [701] h63))))) (s 262111 (e (s 524221 (s 524287 (e (s 1048573 (d [701] h2) (d [701] h2))) (e (d [701] h1))) (s 524287 (e (s 1048573 (d [701] h1) (d [701] h1))) (e (d [701] l))))) (e (s 524287 (s 1048447 (s 1048573 (b 2096893 [701] l l) (b 2096893 [701] l l)) (s 1048573 (d [701] l) (d [701] l))) h31)))))) (e (e (s 131071 (s 262111 (s 499711 (s 524221 l l) (s 524221 l l)) h21) (s 262111 h21 h21))))))) (s 16381 (s 26407 (s 31231 u (s 52813 (e (s 131071 u (e (s 499711 (s 524287 u (e (e (e (s 4369381 h2 h2))))) (s 524287 (e (s 1048573 (d [991] (e (s 4369381 (s 7995391 u (e (s 25772743 (s 33548287 u (e (e (d [1381] (e (s 559280767 (e (b 2147477503 [7247] l l)) h1)))))) (s 31975711 (e (s 108161023 (e (e (s 559280767 (e h50) (e h50)))) (e (e (s 559280767 l l))))) (s 31981567 (s 33548287 u (e (s 108161023 (d [1381] (e (s 559280767 (e (b 2147477503 [7247] h48 h48)) (e (b 2147477503 [7247] l l))))) (d [1381] (e (s 559280767 h1 h1)))))) (s 33548287 (e (s 108161023 (e (e (s 511703623 (s 559280767 (d [1483] h48) (d [1483] h48)) (b 559280767 [5651] (d [1483] (s 2046820351 l l)) (d [1483] (s 2046820351 l l)))))) (e (e (s 511703623 l (b 559280767 [5651] (d [1483] l) (d [1483] l))))))) (e (s 108161023 (d [1381] h1) (d [1381] l))))))))) (s 7995391 (e (s 15990781 (d [5669] (s 33548287 (e (s 69910111 (s 108161023 h2 h2) (s 108161023 (e (d [2609] l)) h1))) (e (s 69910111 (s 108161023 (d [1381] l) (d [1381] l)) (s 108161023 (d [1381] l) (d [1381] l)))))) (d [5669] (s 33548287 (d [619] (s 69910111 (s 108161023 l l) (s 108161023 l l))) (d [619] (s 69910111 l (s 108161023 l l))))))) (e (b 25772743 [3083] (s 33548287 h1 h1) (s 31975711 h1 (s 31981567 (s 33548287 h1 h1) (s 33548287 (s 42967423 l (s 69910111 l l)) (s 42967423 l (s 69910111 l l))))))))))) (d [991] (e (s 4369381 (s 7995391 h1 h1) (s 7995391 h1 h1)))))) (e (d [991] h1))))))) (e (s 131071 (e (s 499711 (s 524287 (e h60) h1) (s 524287 (e (s 1048573 (d [991] l) (d [991] l))) h1))) (e (s 499711 (s 524287 h1 l) (s 524287 h1 l))))))) (s 31231 (e (e (s 131071 (e (e h57)) h2))) (e (e (s 131071 (e h21) h1))))) (s 26407 (s 31231 (s 52813 (e (s 131071 (s 262111 (e (s 524221 h57 h57)) (e (s 524287 h31 l))) (s 262111 h1 h1))) (e (s 131071 (s 262111 h1 h1) h24))) (s 52813 (e (s 131071 h24 h24)) (e (s 131071 h24 h24)))) (s 31231 (e (e (s 131071 h24 l))) h2)))) (s 12703 (e (s 26407 (s 31231 (s 52813 (e (s 131071 h1 l)) (e h22)) h53) (s 31231 h2 h1))) (e (s 26407 (s 31231 h53 (s 52813 l l)) h54)))) (s 8191 (s 12703 (s 16381 (s 20983 (s 26407 (e (s 52813 (e (s 131071 (s 167863 h1 h1) (s 167863 l l))) (e (s 131071 (s 167863 l l) l)))) h2) (s 26407 (s 31231 (s 52813 (e (s 131071 h1 h1)) (e (s 131071 h1 l))) (s 52813 (e h22) (e h22))) (s 31231 h2 h2))) (s 20983 (s 26407 (e h53) h2) (s 26407 (s 31231 h53 h53) h54))) (s 16381 (s 20983 (s 26407 (e h53) h1) (s 26407 (s 31231 (s 34141 (s 52813 (s 68281 h22 h22) (s 68281 h22 h22)) h53) (s 34141 (s 52813 l l) h53)) (s 31231 (s 34141 h1 h1) (s 34141 h1 h1)))) (s 20983 (s 26407 h1 h1) (s 26407 (s 31231 (s 34141 l (s 52813 l l)) (s 34141 l (s 52813 l l))) (s 31231 (s 34141 l h1) (s 34141 l h1)))))) (s 12703 (s 20983 l (s 26407 l l)) (s 20983 l l)))) (s 5503 (s 6343 (s 8191 (s 12703 (s 16381 h17 h2) (s 16381 h2 h2)) (s 12703 h2 h1)) (s 8191 (s 10321 (s 15493 (s 16381 (s 20641 (e (s 41281 h1 h1)) h2) (s 20641 (e (s 41281 h1 h1)) h1)) (s 16381 (s 20641 (s 31231 (s 41281 h1 h1) (s 41281 h1 h1)) h54) (s 20641 (s 31231 (s 41281 h1 h1) (s 41281 l l)) h54))) (s 12703 (s 15493 (s 16381 h2 h2) (s 16381 h54 h54)) (s 15493 (s 16381 h2 h1) (s 16381 h54 (s 31231 l l))))) (s 10321 (s 15493 l (s 20641 l l)) (s 12703 (s 15493 h1 h1) (s 15493 h1 h1))))) (s 6343 (s 8191 (s 12703 (s 16381 h2 h1) h52) (s 12703 h1 h1)) (s 8191 (s 10321 (s 15493 l (s 16381 (s 20641 (s 20983 l (s 31231 l l)) (s 20983 l (s 31231 l l))) (s 20641 (s 20983 l l) (s 20983 l l)))) (s 12703 (s 15493 h52 (s 16381 (s 20983 l (s 31231 l l)) (s 20983 l (s 31231 l l)))) (s 15493 h52 (s 16381 (s 20983 l (s 31231 l l)) (s 20983 l l))))) (s 10321 (s 15493 l l) (s 12703 (s 15493 l l) (s 15493 l l)))))))))))) (s 487 (e (s 1117 (e (e (s 6367 (s 8191 (s 15583 u (s 16381 u (e (e (e (s 131071 (s 262111 (e (s 524221 (s 524287 (s 571903 (s 1048573 (e (s 4194271 u (e (d [1447] (s 24805831 (s 33292033 (e (s 73203583 h1 h1)) (e (s 67108351 (s 73203583 h1 (s 145263361 l l)) (s 73203583 h1 (s 145263361 l l))))) (s 33292033 (e (s 73203583 h1 h1)) (e (s 67108351 (s 73203583 h1 (s 145263361 l l)) (s 73203583 h1 (s 145263361 l l)))))))))) (e (s 4194271 h45 h45))) (s 1048573 (s 1134871 (e (b 4194271 [569] h45 h45)) (e (s 4194271 h45 h1))) (s 1134871 (e (b 4194271 [569] h1 h1)) h63))) (s 571903 (e h51) (s 1134871 (e (b 4194271 [569] l l)) h51))) (s 524287 (s 571903 (s 1048573 h63 h63) (s 1048573 (s 1134871 (e (b 4194271 [569] l l)) h51) (s 1134871 (e (b 4194271 [569] l l)) h51))) (s 571903 (e h51) (s 1134871 h1 h1))))) (e (s 524287 (s 571903 (s 1048447 (s 1048573 h58 h58) (s 1048573 h51 h1)) (s 1048447 (s 1048573 (s 1134871 h33 h58) (s 1134871 h33 h33)) (s 1048573 (s 1134871 h1 h1) (s 1134871 h1 h1)))) (s 571903 (s 1048447 h1 h1) (s 1048447 (s 1134871 l h33) (s 1134871 l h1)))))) (s 262111 (e (s 524221 (s 524287 (s 571903 h60 (s 1048573 (s 1134871 l h1) (s 1134871 l h1))) (s 571903 h1 (s 1134871 l l))) (s 524287 (s 571903 h60 h28) (s 571903 h1 (s 1134871 l l))))) (e (s 524287 (s 571903 h31 h31) (s 571903 l l)))))))))) (s 15583 (e (e (e (s 131071 h1 l)))) h17)) (s 8191 (s 15583 (s 16381 (s 25471 (e (e (s 131071 (s 203767 u (e (s 524287 (s 571903 u (b 1048573 [743] (s 1134871 u (s 1994623 u (d [1249] (s 4194271 u (e (d [521] (s 33292033 (s 33548287 h2 h2) (s 33548287 (e (s 67108351 h1 h1)) (s 66572383 l (s 67108351 (d [1381] l) (d [1381] l))))))))))) (s 1134871 (s 1994623 u (d [569] (s 4194271 (e (d [521] (s 16777183 u (s 33548287 (s 33554167 u (s 36315871 u (e (e (e (e (d [1483,7523] h48))))))) (s 33554167 (s 36315871 u (e (d [1381] (e (e (b 834480901 [7523] (s 1073733343 (e (s 2147483647 (d [18097] l) l)) (e h48)) (s 1073733343 (d [7247] (s 2147483647 (b 3337923607 [6983,18097] l l) l)) (d [7247] h48)))))))) (s 36315871 (e (d [1381] (e (e (s 834480901 (s 1162107871 h48 h48) (s 1162107871 (b 2147483647 [7247] l l) (b 2147483647 [7247] l l))))))) (e (d [1381] h2)))))))) (e (d [521] (s 16777183 (s 33548287 (s 36315871 (s 67108351 h1 h1) h39) (s 36315871 h39 h39)) (s 33548287 (s 36315871 h39 h39) (s 36315871 h39 h39)))))))) (s 1994623 (e (s 4194271 (e (d [521] (s 16777183 (s 33548287 (s 33554167 h1 h1) (s 33554167 (s 66572383 l l) (s 66572383 l l))) (s 33548287 (s 33554167 h1 h1) (s 33554167 (s 66572383 l l) (s 66572383 l l)))))) (e (d [521] (s 16777183 h42 h42))))) (d [1249] (s 4194271 (e h6) (e h6))))))) (s 571903 (d [743] (s 1994623 (e (s 4194271 (e (d [521] (s 33548287 l l))) (e h6))) (d [1249] (s 4194271 (e h6) (e h6))))) (b 1134871 [743] (s 1994623 (d [569] h61) (d [569] h61)) (s 1994623 h63 (d [1249] l))))))) (s 203767 (e (s 524287 (s 571903 (s 1048573 (s 1994623 h46 (d [1249] h2)) (s 1994623 h2 (d [1249] h1))) (s 1048573 (s 1134871 (s 1994623 (d [569] h1) (d [569] h1)) (s 1994623 h2 (d [1249] h1))) (s 1134871 (s 1994623 (d [569] h1) (d [569] l)) (s 1994623 h1 (d [1249] l))))) (s 571903 (e (s 1994623 h1 (d [1249] l))) (s 1134871 h27 h27)))) (e (s 524287 (s 571903 (b 1048573 [743] h27 h27) (b 1048573 [743] (s 1134871 h27 h27) (s 1134871 h27 h27))) (s 571903 (d [743] l) (b 1134871 [743] l l)))))))) (e (e (s 131071 (s 202183 h1 h1) (s 202183 l h1))))) (s 25471 (e (e (s 131071 (s 203767 h24 h24) (s 203767 l l)))) (e (e h22)))) (s 16381 (s 25471 (e (e (s 131071 (s 203767 l l) (s 203767 l l)))) (e (e h22))) (s 25471 h2 h2))) (s 15583 h55 h55))))) (s 1663 (e (s 5503 (s 6367 (s 8191 (s 15583 (s 16381 (e (e (e (s 131071 u (e (e (s 524287 (e (s 1048573 (s 1397761 (s 1994623 (s 2795521 (s 3405823 (s 5591041 (e (e (s 33548287 u (e (e (b 255311743 [1381] (e (d [10333] (e (b 2147477503 [7247] (s 2147483647 (e h12) h1) (s 2147483647 (e h12) h1))))) (e (d [10333] (e (b 2147477503 [7247] h48 h48)))))))))) (e (e (s 33548287 (e (s 89456671 l l)) h1)))) (s 5591041 (e (e (s 33548287 (s 54493183 l l) (s 54493183 l l)))) (e (e (s 33548287 l l))))) (s 3405823 h17 h17)) (s 2795521 (s 3405823 (s 5591041 (e (e (s 33548287 l l))) h2) (s 5591041 h2 h2)) (s 3405823 h2 h2))) (s 1689607 (s 1994623 h17 h17) (s 1994623 (s 3405823 h2 (s 6758431 h1 h1)) (s 3405823 (d [1249] h1) (b 6758431 [1249] l h1))))) (s 1397761 (s 1994623 (s 2795521 (s 3405823 (s 5591041 (e h43) h1) (s 5591041 h1 h1)) (s 3405823 h2 h1)) (s 2795521 (s 3405823 (s 5591041 h1 h1) (s 5591041 h1 h1)) (s 3405823 h1 h1))) (s 1689607 (s 1994623 h2 h2) (s 1994623 (s 3405823 h1 (s 6758431 l l)) (s 3405823 (d [1249] l) (b 6758431 [1249] l l))))))) (e (s 1397761 (s 1994623 (s 2795521 l l) (s 2795521 l l)) (s 1689607 (s 1994623 h1 h1) (s 1994623 (s 3405823 l l) (s 3405823 l l)))))))))))) (e (e (e (s 131071 (s 262111 h1 h1) h24))))) (s 16381 (e (e (e (s 131071 h1 h1)))) h17)) (s 15583 h17 h2)) (s 8191 (s 15583 (s 16381 (s 25471 (e (e h22)) h2) (s 25471 h2 h2)) (s 16381 (s 25471 h2 h2) (s 25471 h2 h1))) (s 15583 h55 h55))) (s 6367 (s 8191 (s 15583 (s 16381 h17 h2) (s 16381 h2 h2)) (s 15583 h1 h1)) (s 8191 (s 15583 (s 16381 h55 h55) (s 16381 h55 h55)) (s 15583 h16 h16))))) (s 3301 (s 5503 (s 6367 (s 8191 (s 15583 (s 16381 (s 26407 h1 h1) (s 26407 h1 h1)) (s 16381 (s 26407 h1 h1) (s 26407 l l))) h18) (s 8191 (s 15583 (s 16381 h16 h16) (s 16381 h16 h16)) h18)) (s 6367 (s 8191 (s 15583 (s 16381 (s 26407 l l) (s 26407 l l)) (s 16381 (s 26407 l l) (s 26407 l l))) h18) (s 8191 h18 h18))) (s 5503 (s 6367 (s 8191 (s 15583 h52 h52) h18) (s 8191 h18 h18)) (s 6367 (s 8191 h18 h18) (s 8191 h18 h18))))))) (e (s 1117 (s 1951 (e (s 6367 l l)) (e (s 6367 l l))) (s 1663 (s 1951 (e (s 5503 (s 6367 l l) (s 6367 l l))) (e (s 5503 l l))) (s 1951 (s 3301 (s 5503 l l) (s 5503 l l)) (s 3301 l (s 5503 l l))))))))) (e (s 487 (s 859 (s 1039 h2 (s 1279 (s 1663 (s 2557 h1 h1) (s 2557 (s 3301 l l) (s 3301 l l))) (s 1663 h15 h15))) (s 1039 (s 1279 h1 h15) (s 1117 (s 1279 h15 h15) (s 1279 (s 1663 (s 2539 l (s 2557 h1 h1)) h15) (s 1663 h15 h15))))) (s 859 (s 1039 h13 (s 1279 (s 1663 l l) (s 1663 l l))) (s 1039 (s 1279 h13 h13) (s 1117 (s 1279 h13 h13) (s 1279 (s 1663 l l) (s 1663 l l)))))))) (s 199 (e (s 397 (s 487 (e (s 1117 l (s 1663 l l))) (e (s 1117 l l))) (s 487 h1 h1))) (e (s 487 (s 859 l l) (s 859 l l)))))) (s 103 (s 127 (s 199 (e (s 397 (e (s 823 (s 991 h2 h1) (s 991 h1 h1))) (e (s 823 (s 991 h1 h1) (s 991 h1 h1))))) (e (s 619 (s 823 l l) (s 823 (s 859 l l) (s 859 l l))))) (s 199 (e (s 397 h1 h1)) (e (s 619 l l)))) (s 127 (s 199 (e (s 397 h1 h1)) (e (s 619 l l))) (s 199 h1 h1)))) (s 61 (s 103 (s 109 (s 127 (e (s 487 (s 823 (s 1279 l l) (s 1279 l l)) (s 823 (s 1279 l l) (s 1279 l l)))) (e (s 487 l l))) (s 127 (s 199 (e (s 397 (s 487 (s 823 h1 h1) (s 823 l l)) (s 487 (s 823 l l) (s 823 l l)))) (e (s 439 (s 487 l l) (s 487 (s 823 l l) (s 823 l l))))) (s 199 h1 h1))) (s 109 (s 127 (e (s 487 l l)) (e (s 487 l l))) (s 127 (s 199 h1 h1) (s 199 h1 h1)))) (s 103 (s 109 (s 127 h2 h1) (s 127 (s 199 h1 h1) (s 199 l h1))) (s 109 (s 127 h2 h1) (s 127 (s 199 h1 h1) (s 199 l l)))))))))

set_option maxHeartbeats 400000000 in
private theorem ok_H1 : chk tree_H1 (Frame.mk [31, 13, 11, 7, 3, 313, 157, 79] [19, 5] [31, 13, 11] 682788126720 361399965927 2 5) = true := by
  decide +kernel

-- Section 8. The step proof.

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

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  refine ⟨127, fun n hn hS he h4 h1202 _ _ hforced _ h19 h11 h13 h31 _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have hmem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q ∣ n →
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
    intro q hq h2 h5 hd
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors]
    exact ⟨⟨h2, hq, hd, hn0⟩, h5⟩
  have h19P : 19 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
    intro hq
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors] at hq
    exact h19 hq.1.2.2.1
  have h3P := hmem 3 (by norm_num) (by norm_num) (by norm_num) (hforced 3 (by simp))
  have h7P := hmem 7 (by norm_num) (by norm_num) (by norm_num) (hforced 7 (by simp))
  have h11P := hmem 11 (by norm_num) (by norm_num) (by norm_num) h11
  have h13P := hmem 13 (by norm_num) (by norm_num) (by norm_num) h13
  have h31P := hmem 31 (by norm_num) (by norm_num) (by norm_num) h31
  obtain ⟨hP, h5P, E⟩ := setup hn hS
  rw [he] at E
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P
    at hP h5P E h19P h3P h7P h11P h13P h31P
  generalize padicValNat 2 n = m at E h4 h1202
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ := facts hP (hK5 4) E
  have h313d : 313 ∣ 1 + 5 ^ 4 := by norm_num
  have h313P : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hn5 (by norm_num)) h313d
  have h157P : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hn5 (by norm_num)) 313 h313P (by norm_num)
  have h79P : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hn5 (by norm_num)) 157 h157P (by norm_num)
  have h313lock : ∀ p ∈ P, ¬ 313 ∣ p + 1 := S8 313 (by norm_num) (by norm_num) (hn5 (by norm_num)) h313d
  have C : Ctx P m :=
    {
      hP := hP
      E := by
        have e1 : (1 + 5 ^ 4 : ℕ) = 626 := by norm_num
        have e2 : (5 ^ 4 : ℕ) = 625 := by norm_num
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hm := by omega
    }
  have h5d : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one h4
  have hX0 : ∀ x ∈ ([31, 13, 11, 7, 3, 313, 157, 79] : List ℕ), x ∈ P := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hbase : (Frame.mk [31, 13, 11, 7, 3, 313, 157, 79] [19, 5] [31, 13, 11] 682788126720 361399965927 2 5).Holds P := by
    refine ⟨hX0, by decide, ?_, ?_, by decide, by decide, ?_, by decide, by decide, ?_⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact h19P
      · exact h5P
    · intro p hp hp5
      have hpp := (hP p hp).1; have hp2 := (hP p hp).2
      have hp5' : p < 5 := hp5
      have h3 : p = 3 := by
        interval_cases p
        · exact absurd hpp (by norm_num)
        · exact absurd hpp (by norm_num)
        · exact absurd rfl hp2
        · rfl
        · exact absurd hpp (by norm_num)
      rw [h3]
      decide
    · intro c hc hno hex
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · exact absurd (by norm_num : 7 ∣ 13 + 1) (hno 13 (by simp))
      · exact absurd (by norm_num : 3 ∣ 11 + 1) (hno 11 (by simp))
      · obtain ⟨p, hp, hd⟩ := hex; exact absurd hd (h313lock p hp)
      · exact absurd (by norm_num : 157 ∣ 313 + 1) (hno 313 (by simp))
      · exact absurd (by norm_num : 79 ∣ 157 + 1) (hno 157 (by simp))
    · exact led_of_sub hP h5P E h5d (r := 1) (k := 1) (by norm_num) hX0 (by decide) (by decide) (by omega)
  exact chk_sound C tree_H1 _ ok_H1 hbase

end OMA.S3_Erdos1052_z5_e4_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  exact OMA.S3_Erdos1052_z5_e4_H2_R2_H1.step_proof
