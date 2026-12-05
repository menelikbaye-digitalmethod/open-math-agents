import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R2.H2

Hypothesis H2 of the reduction (the Wall core): n unitary perfect, 5 the only repeated odd prime,
5^4 exactly dividing n, m = padicValNat 2 n = 2 mod 4, m >= 1202, and 3, 7, 11, 19 divide n
(11 is the supplier of the factor 3).  No such n exists (so A = 127 works).

Proof.  Only these facts are used: the balance equation for the kernel 5^4, 5 | 2^m + 1,
128 <= m, and 3, 7, 11, 19 | n.  The forced chain 313, 157, 79 comes from 1 + 5^4 = 2 * 313.
Start frame: X = [19, 11, 7, 3, 313, 157, 79], Y = [5], open primes [19, 11, 7] (3 has its source
11), one unit left in the 5-adic ledger.  A certified frontier search decides one candidate prime
after another; every branch ends with a product above 2 or a Graham path-weight bound below 2.
The search has 141617 nodes.  Its top (53 nodes) is replayed by tactics in the step proof; the 39
subtrees below are decoded from compact hint words (`build`) and checked by `chk` in the kernel.

The checker (Sections 1 to 6: `Frame`, `chk`, `Ctx`, `Frame.Holds`, `extend_holds`, `up_kill`,
`low_kill`, `chk_sound`) and `led_of_sub` are copied from the merged proof of the sibling step
  proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean
(namespace OMA.P_Erdos1052_z5_e4_H1 there; that step is the case 3 | m or 5 | m), with ONE change:
`candOk` has one more way to discard a candidate, the Fermat test to base 2 (`fermatFail`, proved
sound by `fermatFail_sound`), so that no factor lists are needed; `extend_holds` has the matching
extra case.  New here: `pmod`, `fermatFail`, `subProd`, `cand`, `build`, `close_chunk`, `base`,
`frame_holds`, the hint words and the step proof.  The checker never uses a hypothesis on the
divisors of m; the two conditional hypotheses of H2 and the sieve hypotheses are not used.
-/

namespace OMA.S3_Erdos1052_z5_e4_H2_R2_H2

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

-- (new in this file) Modular power by repeated squaring, with fuel, and the Fermat test to base 2.
def pmod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
      if Nat.beq e 0 then acc
      else pmod m k (b * b % m) (e / 2) (if Nat.beq (e % 2) 1 then acc * b % m else acc)

def fermatFail (v : ℕ) : Bool :=
  Nat.blt 2 v && Nat.blt v 18446744073709551616 && !(Nat.beq (pmod v 64 2 (v - 1) 1 % v) 1)

def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  Nat.ble N' v ||
  (Nat.blt 7 v && Nat.blt 1 (Nat.gcd v 105)) ||
  (Nat.blt 47 v && Nat.blt 1 (Nat.gcd v 307444891294245705)) ||
  (Nat.blt 499 v && Nat.blt 1 (Nat.gcd v 62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445)) ||
  hasFactor v F || memL v X || memL v Y || fermatFail v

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

-- (new in this file) Soundness of the Fermat test.

private theorem pmod_spec (m : ℕ) : ∀ (k b e acc : ℕ), e < 2 ^ k →
    pmod m k b e acc ≡ acc * b ^ e [MOD m]
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by
      rw [pow_zero] at he
      omega
    subst h0
    rw [pmod, pow_zero, mul_one]
  | k + 1, b, e, acc, he => by
    rw [pmod]
    have he2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at he
      omega
    have ih := pmod_spec m k (b * b % m) (e / 2)
    have hsq : (b * b % m) ^ (e / 2) ≡ b ^ (2 * (e / 2)) [MOD m] := by
      rw [pow_mul, pow_two]
      exact (Nat.mod_modEq _ _).pow _
    split_ifs with h0 h1
    · have h0' : e = 0 := Nat.beq_eq.mp h0
      subst h0'
      rw [pow_zero, mul_one]
    · have h1' : e % 2 = 1 := Nat.beq_eq.mp h1
      have key : acc * b ^ e = acc * b * b ^ (2 * (e / 2)) := by
        conv_lhs => rw [← Nat.mod_add_div e 2, h1', pow_add, pow_one]
        ring
      rw [key]
      exact (ih (acc * b % m) he2).trans ((Nat.mod_modEq _ _).mul hsq)
    · have h1' : e % 2 = 0 := by
        have hne : ¬ e % 2 = 1 := fun h => h1 (Nat.beq_eq.mpr h)
        omega
      have key : acc * b ^ e = acc * b ^ (2 * (e / 2)) := by
        conv_lhs => rw [← Nat.mod_add_div e 2, h1', zero_add]
      rw [key]
      exact (ih acc he2).trans (Nat.ModEq.mul_left _ hsq)

private theorem fermatFail_sound {v : ℕ} (h : fermatFail v = true) (hv : v.Prime) : False := by
  simp only [fermatFail, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨h2, h64⟩, hne⟩ := h
  have hpow : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hspec := pmod_spec v 64 2 (v - 1) 1 (by omega)
  have hcop : Nat.Coprime 2 v := (Nat.coprime_primes Nat.prime_two hv).mpr (by omega)
  have hf := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hv] at hf
  rw [one_mul] at hspec
  have h1 : pmod v 64 2 (v - 1) 1 % v = 1 := by
    have h3 := hspec.trans hf
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < v)] at h3
    exact h3
  rw [h1] at hne
  exact absurd hne (by decide)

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
    rcases h1 with ((((((h1 | ⟨hb, hg⟩) | ⟨hb, hg⟩) | ⟨hb, hg⟩) | h1) | h1) | h1) | h1
    · omega
    · exact not_prime_of_gcd hpp hb [3, 5, 7] hM7 hL7 hg
    · exact not_prime_of_gcd hpp hb [3,5,7,11,13,17,19,23,29,31,37,41,43,47] hM47 hL47 hg
    · exact not_prime_of_gcd hpp hb smallPrimes hM499 hL499 hg
    · exact not_prime_of_hasFactor hpp F h1
    · exact hpX h1
    · exact hY p h1 hp
    · exact fermatFail_sound h1 hpp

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


-- Section 6c (new in this file). Search trees decoded from compact hints.  The decoded tree is
-- checked by `chk`, so no soundness statement about the decoder is needed.

/-- Product of the members of the open list selected by the bits of `m`. -/
def subProd : ℕ → List ℕ → ℕ
  | _, [] => 1
  | m, c :: t => if Nat.beq (m % 2) 1 then c * subProd (m / 2) t else subProd (m / 2) t

/-- The candidate `2 ^ i * 5 ^ j * d - 1` of the current window named by the hint `h = 4 * mask + j`. -/
def cand (f : Frame) (h : ℕ) : ℕ :=
  2 ^ (Nat.log2 (f.N / (5 ^ (h % 4) * subProd (h / 4) f.O)) + 1) * (5 ^ (h % 4) * subProd (h / 4) f.O) - 1

/-- Decode a search tree from a stream of words (each word: records from the low bits up, closed by
a leading 1).  Record: 0 = upper kill, 1 = lower kill, 2 = double the window, 3 followed by a
12-bit hint = branch on the candidate named by the hint. -/
def build : ℕ → ℕ → List ℕ → Frame → T × ℕ × List ℕ
  | 0, c, ws, _ => (T.u, c, ws)
  | k + 1, c, ws, f =>
      if Nat.ble c 1 then
        match ws with
        | [] => (T.u, c, ws)
        | w :: ws' => build k w ws' f
      else if Nat.beq (c % 4) 0 then (T.u, c / 4, ws)
      else if Nat.beq (c % 4) 1 then (T.l, c / 4, ws)
      else if Nat.beq (c % 4) 2 then
        let r := build k (c / 4) ws (f.setN (2 * f.N - 1))
        (T.e r.1, r.2)
      else
        let p := cand f (c / 4 % 4096)
        let r1 := build k (c / 4 / 4096) ws ((f.setN p).incl p)
        let r2 := build k r1.2.1 r1.2.2 ((f.setN p).excl p)
        (T.s p r1.1 r2.1, r2.2)

private theorem close_chunk {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (k : ℕ) (ws : List ℕ) {f : Frame}
    (hf : f.Holds P) (h : chk (build k 1 ws f).1 f = true) : False :=
  chk_sound C _ f h hf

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


-- Section 8. Hint words of the subtrees.

private def cw_0 : List ℕ :=
  [0x540235010c00399a000e008e014e00c300038008c030c010c008c01300c3,
   0x6008d404365000d4003004e020c00394003a666004e000e80038043030c013,
   0x1400380235000e00cd400396000e010d6000e018c0c35008d4043000e668003,
   0x69aa8020e002300038008c004c000e80130023060c003004e00c30043008d9,
   0x1000da69a004e030d40039400381839400396000e060e004d40235010c003,
   0x180c3641839981838013694003a004d4003a5004d98023000e8023008c183,
   0x6010c0c366000e666004e000da5008e5008e004e000c013804380436998013,
   0x5400395060c003540134183000c013802358003998003666004e000c013]

private def cw_1 : List ℕ :=
  [0x1040c0038020c048c028c008c004e000e004300238020c004c010c008c083,
   0x18080c008c02300438004c060c043008c043040e00430243000300130043,
   0x699801366008c083a004ea0a0e000c2136a94103aa80030223040e02430023,
   0x6090e0203004d90e0d814399870368283800369a050e660c0da080e94083,
   0x1a0043000c02366010e66020e020e998183a8010e0083a008c000c010c103,
   0x169a0c0da820366004e666020e008e0c0da680839a9a80838023a080c083,
   0x598103080c083a008c0035040d4103010e941836040d418368103010e8023,
   0x19a004d42035020d4103080c083a50c0d4303010d98083080d90c0d90c0c083,
   0x18203650a0e000d9470342838003004d422394443800369a000c023040e6,
   0x1818366090d4103941038243004e5000d4003080e96000d98003080e8023,
   0x5404381839a5040e800366020e998203a8040e8003010ea040c010c020c083,
   0x1a69a82039a9a80138080e040e8003010c023a81030043010d40235008c113,
   0x168103641439a8103008d4013a9a68003694103a000c043694103a000d98083,
   0x15080d98203008c02366080d98203008d98203668203010c043010e5050e,
   0x1a80036a6aa000c083020c043a8103010c0438008c183010d42035080c013,
   0x199a000d9a000c02369a000da6a000c043020da6800369a8003010da94103,
   0x1801366040d41839a040c0236418364183010e69a020e040d4023940438183,
   0x1941038043020e060d42035080c0135080d4203008c0239982039982038023,
   0x4083020ea80838043060c183008c01366004d98023010e65040e008d4103,
   0x1040d98103020c043802366010d9a020c0839a96000d6000c04366000d98003,
   0x140439980438023090d40235020d41035040c083010c0439410366040c08366,
   0x182435008d4043010e5010d4083020e060c1835008e5010d4043008e004d,
   0x1060d9a004d9a008c24369a008da68043060c183008d4023940235010c043,
   0x14143030c0135008e5010e030d98013666010e008c0c3008c02366090d98183,
   0x680c0c050c000c004c0d0c0e0c023642235050c0c366004d4023088d98023,
   0x16090d98013814366090d980138143004d4013a5004d4023008e8023010c083,
   0x10123a00438004c060e00438004c020c0030e0d42236048d838369a0e0c0236,
   0x5a8283000da680a36a6a8143000c0c36a5040ea80036a8000c183040e0113,
   0x1000c34366008e9a680439a998013a80438013804369a044da050da9a8223,
   0x1010e66004d9a008c02369a008da9aa010c043010e008c083040e00130083,
   0x4083020c01380436940135008c023a010d98023998023801366004d98023,
   0x4010c08302830a0c0035020e66010d40135008c083020d9804366004d98023,
   0x1a090e0043010380235020e5088d4243020e010da9a80830a0e008301030013,
   0x150a0d40434283004d40135008c083940235010c0838023020c10394043a6,
   0x42035020e5010d98083020e010e8020c080c0130043020c6035090e68043,
   0x19a681038023040e5000d6000c20396000e0c0e8020c004c008c040e008c103,
   0x194103808394013941035020d4103040c023808380135020e5020e004d98103,
   0x1080ea00830013002380c0c023020c203802366010e940135008c083a020d,
   0x59800366000c103010c023a8103802383035000d4003010d6000d6000c083,
   0x65020e004e69a040e6a5000d4003040d6000d6000c103010d6000d6000c103,
   0x18183804369a0c0d4013a5020d4103040d40835040c103008e8303004d4083,
   0x1804350c0d4303004d408343035020d0c0c023020c2039981839401394023,
   0x54203080d41035080c203008e8203a0023008e8023020c1038023110d94183,
   0x15004e99802399a008e004e0a0c013668013a66080e99a080e8013694103,
   0x16428364283004d98023020c10394303998013824350c0e804369a680138283,
   0x4083aa1c0c100c020c013a04830283004c020c103008c023010d424368043,
   0x4103110c20399830369a180c00369a8003080e120c2039a9aa000daa0003,
   0x166180c003020c4235180d98c03000d9180d98c03000c103668003668003,
   0x50c0d4a036180c0035140d0c0d9280d8603000c0836430366180c00364303,
   0x1000c103964303000d98003040e090c4435020d40035000c103040e1a0d4503,
   0x40435010c22354603000d5180c003020d40035000c083090c10382235000d6,
   0x1120c100e100c0835010d4043104d40035000c0835020c423040e5000d4003,
   0x1080c043a0003010304430203802369a080da68203020e8000c040c080e0043,
   0x14103a69a080e8003080da9aa80036a8000c203120c203991c0da080d91c0da,
   0x1a000da5040e8003040da6a000da94403a8003040c4435020e998103a000d,
   0x1998003668003040e9a5020e80035020e998103a000c103a008e8703694083,
   0x1000d98003080c203802366000d98003080e66800369a000c2038043140c203,
   0x1040e010c283120d40035000c1035800358003080c20399800366000c10366,
   0x4103940035000c2435000d40030a0c10380235000d4003040e5800358003,
   0x5090c10380135020d4103040e5020d40035000c103040e008c2435090d4283,
   0x598483080e6a1c0d984435100e840384035088d4243040e5020d088d4103,
   0x1010d44035100c083a6a84835088e68203a00138283642235090c4434683,
   0x182436a1c0d440343835100d0e0c0135080e5080e008c303a6a8008e8703,
   0x150a0c013a5004d428350a0c023008e8023020c10364303990c0e110da68013,
   0x182436870369a1c0c04366120d98013828369a120d9402380138283004d4283,
   0x1120d82835010d120d8283004d4083942835010c0838023020c103004d9110d,
   0x5448342835120d0a0c01366008c083040d44436090d87035010e61c0c0435,
   0x1418342435060d090c0136418364183008c043040e004d42434703661c0c043,
   0x1a050c14351c0d4703008d40135008c043040e5088d1c0d40c35060c703008d,
   0x5980435060d4183004d98023020c083004e010d980435004d4023020c083,
   0x166010d40135008c083040c01380430c0d40839980435004d4023020c083,
   0x10003008c023008c0835020e5020d4083004e008da088d4103940435020c103,
   0x598083a5004e99802394013940238023801381038004e000da69a80138083a,
   0x6010d42035080c023942035080c0438043004e020c01381038004e000c013,
   0x165008e010da68043004e020d40835008d4043020c02394023940235010c043,
   0x598083004e040e004e000d98083a666008d98023004e010e5020d4083008e,
   0x166040c023008c0435040e66040e008c243000c0135020e9981039998083,
   0x165040e008c243000d980236048d41039410380135040d98103004d98103,
   0x1008c1c3004d980236048d9410380135040d4103004d41035040c023008c043,
   0x6004e000da5020e66020e004e000c023068da69a004e000da6a6a80138003,
   0x1020e5020e004d410399810380230c0d40839980838023050c003004d994083,
   0x5981836028d94083801365040e008c30365020e008c143000d98183680a35,
   0x40434143050c00354043000c1a35008d980135004d4023008c043000c1c3,
   0x1028d980135004d4023008c0235008c2235010c30366008d40135008c043,
   0x401366010d024d4003805354023000e5008d98043000e010e004e5060d40a3,
   0x1030d98003999802366008c01380038183000e010e8000e00438008c0430023,
   0x14043028d9808365000d4003004e020c143000da58003a000c0c35000e5000e,
   0x1028d980038023a665010e004e000e8000c004ea038c000e002380135010d,
   0x19050d98283000e66050d98283000e008e004e000c013802395070c00358003,
   0x18000c0238010e010c0235038d9801341c3000e69a6801380035004e9980239,
   0x15020c0039998013800369980138003004e010c00381438004e000d9a000ea,
   0x6000c02380239980a3a5004d98023000e5000e5800358003004e008d4043,
   0x65004e5050d4143008d414364143008c01380035008e66804369a010c013,
   0x180035008e5010d98043004e000c0138043008e010d98003666004e000c013,
   0x158003004e008c01396000e66000d98003004e010d980039940435010c013, 0x5980235000e58003]

private def cw_2 : List ℕ :=
  [0x1000c001c008e0007010e00230003008c001c043010e0007001300430047,
   0x1a004da940835008d4043040c003aa80830013a0023010e80430003009e0023,
   0x1a8103080e00430023008c020e001c008c083000d98023a6940435020c083,
   0x195080c00382035020d4103000e5010d4083040d40835040c203000e080c013,
   0x19a5020e80138283a00038040c013a808302038043004da6a020d4203a94003,
   0x69985036040ea5020e99a000d9a000c083a004e0203a00138603a000e040da,
   0x166020da68103080e010da6808369a8103080e66040ea69a000e69980138303,
   0x6001c01366004d40135008c043940235010c0438023010e66020d98103080e,
   0x18043800769a008e5010d98083080e660c0d98303010da68083080e004e0043,
   0x1801365008e001d4023940235010c0438007010d9802394013940435010c023,
   0x15008e800766008e941039410380135040e66040e008c043a001c023010c003,
   0x5402366004d98023010c003005e66001d98007008da6800769a8007004da,
   0x54303010e008c083000e80038008e001d40235004d40075001c023010c003,
   0x400369a000c007004e5008d4043000e9980435008e5008e004d404394303,
   0x100430007a00070083004c008c0035011d9021c003668003001d9011d98087,
   0x1aa020c0439402366010c003aa8020c010e008e008e020e0003001380870003,
   0x6000c017668013940835020c043998083668083010e004e69a80836a5000e,
   0x1a004e5000d6000c10396000e060e8008e020e004300238060e010c0830013,
   0x18043008c01369a80836a66010ea8083010daa00830043008c083060e694143,
   0x5998083804366020e66020e010c023010da6804369a8043008da6a010da9aa,
   0x1010c023010c143998023998043668043004e050e008d9802365020e008c013,
   0x540430c0e040c007004e000d9801366008c043940135008c0235004d40435,
   0x1a0007020d40435020c007998083650c0e040c00765060e020d428394023,
   0x15040e66040e008ea001302030023020c008c0038010c008c000c040c007,
   0x6004e6a6a81038008c004e010e0023040c043004da9a82035040ea8080c013,
   0x1980238103699408380138023998083a69a80838004e008e004d98103998103,
   0x1010c000e00430047008c000c08366040da6801369a008c103010d980139,
   0x1010d981039981038043004ea001d9804766021c0839a680838043a00130007,
   0x16a6a001e0003004daa00030023011c0436a8000e011da5010e804765040e,
   0x1080ea8203808366040e5010e5020e040e020e8080e0083004ea001c0138003,
   0x1a008c023020c003009da680079a940835020c013a80075010ea69a080e6a5,
   0x18023001d98023668043001c023020c00366010da6a004da680135020e94083,
   0x1008c0035011d80075004d4023001c0435021d80075021da001c01366004d9,
   0x18013810766808369a020c013a0107010e001301030007010c000e00430047,
   0x18020c080e0023008e00838203001d4083a5020d4103040e66020d9a040c103,
   0x1008e699a004e008e004e8080c083040c003a004ea040c20380135060d0c0ea,
   0x4043020da9a82035004e998023a080c0436a99980138023aa080da66004e,
   0x59820366080c083040c003a69a040da68103008da6a040d4013a5008e8103,
   0x18023804399a020da68103080e6a6a020daa5008d4043020d9820366080c043,
   0x1998103668103008e010e020c087040d9410380139401399810366040c023,
   0x5a66004e041c02369a010c0475004e66008e010d9802399810366040c013,
   0x194023808381038000c008c047010d98023994023804381038000e011d98107,
   0x199a010da68083040e004e020700438080c001c004e000c01366804394013,
   0x1008e010e5004d4023008e66008d98043010e020e080c00799804366020c103,
   0x10023802380838100c007004e000d9041d9041c023994023804381035004e66,
   0x140835040c20380139a6a080da9a8203004e5040d140d180d98203100ea0203,
   0x1021d9820366080c02366080d98203010c087008e020e080d40835040c2039,
   0x1402380138207010e5080d011d42034047004e5080d4203004d42035080c023,
   0x1010c0835010d9840366100c083020c043010e040e100c00769980138207699,
   0x598043004d9804366010c023008e5004d4023020d40235010c083008d40235,
   0x198207010e5004e5008e020e080d40235008c013940435010c0238083998043,
   0x1008e010e040e010c203008c083000c02766040d9980838203001e66081d,
   0x19a6a020e008d40139980238103998023998203668203004e69a080da68203,
   0x166020e080c01366020e66020e004d98103940239404381038023080da68083,
   0x6020c403001c023020c0035040d9801366008c103010d998083820366010e,
   0x16040e010c403001d98023666020e010c20366020e66020e010d98103998103,
   0x1100c0075008d021d40434107080d98403001c01366004d98023080d9802366,
   0x10103004e000e009c0135040d4203001d41035080c007010d40875041c20366,
   0x1040c001c0138003004e008d980839a99802366008c013a81035040ea0083aa,
   0x40135000eaa02038010c008c023a080c0075020e9981039a68103801381078,
   0x666041e6a040d9802366008c013a69a82039a9aa820380436a6aa080e0043,
   0x1080c007641079a040da5004d4023008e8203001c013800366020d9a040c007,
   0x166010c10366010d98083080c007008c043000e5020d98103001e66810369a,
   0x1008d41035080c0075040d98203001c0135040d9802366010c203001d98023,
   0x19410366040c0138003008c027008d941035040c013800380275001d4007,
   0x165040d4203001d41035080c007004e000c01365040d4103004e000d4083,
   0x18020c003020e80075008d4043000d40235010c003005d940075001c0138003,
   0x15000c0435800358003010c013aa8083020c083004e180c0238004c040c003,
   0x1a010c04366804369a020c083020da68023694083a010c04369a80436a94003,
   0x598203010c04366080d98203010d98203668203020c083020c50366008d9,
   0x1008c02366080d98203008d9820366080c043010c0435080d98203008d98203,
   0x1008d98043020d9404380235020e5020e010c083004e180d401366080d98203,
   0x140835020c0138303008e004e020d9801366008c04366008d98043020c50366,
   0x1a660c0e80138003004e010d430350c0c013a660c0d98303008e660c0d40439,
   0x40138043000d404366004d40135008c023020c0039a69a004e000da94303,
   0x1820366140d98503010e66180d4023940435010c0138603020e080c0138003,
   0x16080d946035180c0838203004e000d98103945035140c04399180d9180c083,
   0x15040d4103010d42035080c0135080d9802366010c203008c083000e5040e6,
   0x598083000c083001e940235010c00399800365040d4103004e000c0138023,
   0x58027000d4087402766010d4083041d8047000c0435008d98043000d4043,
   0x100130023000e004300030083001c0238001c04380135021d005d40234107,
   0x1010d9a020e699a004e004e6a66010ea004e00238083801369a004ea0103,
   0x1011e66011d98047008da6a010c0438009e00238011e8001e000380430003,
   0x40238020c001e00038043000d400799a001da68007004e000da69a80138003,
   0x198043a8047666020e010e8004e021d408340479980838043a0013a00470087,
   0x5408399804399808381036680439401399802380838103004e000c0479a9,
   0x1000e008d40835040c00799810366080c00766040d9980838203001c0138003,
   0x60083000c083001d9800358003009e65020d4103001d408366040c007004e,
   0x1008c1839a6a000da6a000c02380838010e8008e008e004e010300430003,
   0x1650c0e000d943038003004d98013666004e008c00366008da66004e010c003,
   0x1940435010c013a808300430003804369a008e5010e99802366010c043a004e,
   0x18043000d408366020c02366040d9a040c01366810369a040c023010c0039a,
   0x15010ea5040e998013668023040e8043a0013801300438040c020c0430003,
   0x15040d4103010e8023802366040e9a5008e8103a008e0043010e020e040c083,
   0x19980239940238043810366004e66008e010e66004da68023008e6680139a,
   0x1004d9820366080c10366080d4083940835040c1038203040c023010c003,
   0x6008d41035040c0835040d4103020c0235080d98203040d9820366080c103,
   0x54103020d41035040c083004d41035040c0835040d98103020c023010c003,
   0x18023010e8000e021c043000c043540135008c023000e5010d4043008d4103,
   0x199404381038007040c013800394083998083801366020e66008e6680438083,
   0x1941079408380075020e66040e001c1035010d4083041e66020e001d98083,
   0x18003666040d98103004e000c0479a65010e004e000e021d9800766001c083,
   0x540035000c02796000e011d98003999801380038047008d941035040c013,
   0x40135800358003009e66000e011d980039941035040c01380038047008c003,
   0x18003a66004e8000e8003010c02380075000d005e5000e009d4003940038027,
   0x1a000d4003a66000e8003010d6000e94083941035040c0138003a000d998013,
   0x1001d40475021c0035011d9021c003008d98003668003010c007004e694003,
   0x19a001da5000d4003020e8007010e54027000d5011c003008d6000d6000c043,
   0x1040e004e000d9804366020c103a0003040c043000e008e010e0003008c0076,
   0x4083008d9980138003699420380138003040da5010d4083040e66010d98083,
   0x154083000d40835040c003040c023000e5000d6000c08366000d9980138003,
   0x1a0083004e000d400396000e004e5020d40035000c083004d40035000c103,
   0x166000c20380035800366000c1039998013800369980138003080e000c043,
   0x15080c40380138003008c203020c043000c083a020d40035000c103998003,
   0x1008c203000c203666004e000da66004e000c0136998013800369440394103,
   0x401366000d9980138003008c203020d40835040c0035040d980135004d4023,
   0x59800366000c023040c043008d5040c0035040d4203000c20366000d98003,
   0x15000c1035004d40035000c023040c0435000d5040c003040d6000d6000c013,
   0x15040c003080d9800366000c01366000d98003008c203010c023000d4003,
   0x1004d40035000c2035000d4003004d6000d6000c023080c04354083000d4083,
   0x54003040d40135008c103008d40035000c1035004d40035000c023040c023,
   0x1001c0438001c043004e000c01369a010e54023000d5010c003010e94003,
   0x6004c008c0136a6a80136a8008c2038010c008c083a020c000c203020c003,
   0x400366010e9982039998103820380236680839a6810382039aa8020e0203,
   0x19420394203801380235080e9420399802366010c20380138043020e008c083,
   0x65020e008c083000c203694043a010d98043998043801366004d98023020e6,
   0x1020c003040c04366008d9801366008c043000da680435010e5010e004d4083,
   0x15004d4023010c003040d9802366004d98023010c00366010d98013668023,
   0x1000c08765001d4007004e000d9980138003041c103010c00354023000d4023,
   0x1011d6000c08766000d6000c08766000c107040d41075004d4023081c00366,
   0x5011d4003021c0835000d4003011d6000d4003021c083008d5081c00358003,
   0x15080c0835100d4403040c003080c043000c0075000d009d4003011d4003,
   0x1040d40035000c103008d400354083000c2035010d42035080c083000d4203,
   0x5400340474087040d40035000c0475000d4003021c103008c0035000d4003,
   0x1000c10396000d6000c2038003804380075020d40275011c083004d40274047,
   0x1000d6000c0075011d4087000d98003001c0239940035000c2038003940035,
   0x1080d6000d6000c01366000d98003008c203040c083000e020e001c04354087,
   0x1040c083010d40035000c2035004d40035000c023080c1035000d5100c003,
   0x1080d40135008c203020c043000e5040d4103020d40035000c1035004d4023,
   0x15010d41035040c083000c007010e5010d4043008d42035080c0835000d4003,
   0x4023940075001c023995020c003804380075000d5010c003001d5010c003,
   0x666800769a001c04369a001da5020e8007010c013800366001d940438007,
   0x6002301030003004c040c060c020c008c043000c007008d9800766001c023,
   0x40130083080c0035030d050e640c380a394023a8030e010e002301830003,
   0x140135008c303998023828380235010e998083a0c0e0043040e004300830003,
   0x166120ea8008c083004306030083020c2038020c004c040c00350c0e682839,
   0x1080ea80030023a00438040c010e020c008c603010daa5004d4023110ea8013,
   0x19a998013a80838043004d402399804381036a6a040c0239aa5020e5040e,
   0x18083010c60366020d98083004e5008e5010e020da68083008e010da68083,
   0x1008c503010c04366010d9980838043008d4103998103808366040e668103,
   0x4603010c0135008d98043010d9804366020c083020da680436a6a020c083,
   0x15008d98043010d404366020c083180c04366008d9a010c60369a010da68083,
   0x166010c08366010d98083020c043140d40135008c0235008d4043010c603,
   0x15004d4023010d4083180d9802366010c04366010d98083020c603008d98023,
   0x1140d9180d9180c0236460366180c023004d9804365020e010c023140c023,
   0x101030c0e00430083020c040c023020c0835180d4603004d40435010c023,
   0x1a010e80136a5000d4003080ea020e8008c0835000ea69a8003a8083a0023,
   0x1080ea8003004ea8040c04383030023010c043668043a5004e942035080c023,
   0x6a000daa5010e5010e008e65000e020e66000e5040e66080e000e020e010e,
   0x15008e66010e020da9a8083008e69a010e69a8003a00138020e040da94023,
   0x166020c01399810366040c023830365020e020e66020e66040e040e0c0c013,
   0x166010d980830c0e66020e66020e010d9810399810380830c0e008d98083,
   0x16000c0230a0d9800366000c023080ea0083801300238004c020c103040c103,
   0x1a004da5000d4003080e8023020e5090d4483000d42435120c003004d980036,
   0x55120c00366000c203004eaa008d5140c00366000c203aa8010c103804369,
   0x1008e9a68103a008c043020da68013694083a008c1039aa5000d6000c203,
   0x59804366020c303008c043020c0835020e66020e008da6801366040d98103,
   0x180235008d40430c0d980235010c303004d40235010c0435010d4083020c303,
   0x4083040c01366004d430350c0c01350c0d4303008c023010d4303940834303,
   0x166010d98083020c10366008d98043010d99801380436999802380138083,
   0x16430364303010d401343035008d0c0c083020c083040e010d402366010c043,
   0x401380435004d4023008d40235010c043040e5008d4043010d40235010c043,
   0x400366088d41834283a008da69a004e090da68013a8043020e004303030003,
   0x1010c013848369a004da68023110da5100e8023010e8083040e008300130603,
   0x50c0d4023140d402343035010c503008e8043644235020e008e69a010da6a,
   0x4040e020c3035140d4503004e50c0d4303008d430350c0c023004e110d4423,
   0x50a0d980438083020e010da6804369a8083040e5020e9a68083a004e0083,
   0x4080c010c103010c103180c003942236008d42436010c083942436010d4023,
   0x16a040c2036a66004ea020d98103aa0103080c02366040e9a68103a004e0103,
   0x19a020e96000e66000e004e8020e8013020300838203080c023040da680836a,
   0x410366008d98043040c04381035080e5080e040d982039982038103010e6,
   0x15004d4023080d402366010c203010e080c20366020d98083008e5004d98023,
   0x16808369a040c203004d40835020c013941035040c02381035040d98103008e,
   0x666008e020d98023940139402380438103080e020c02366020d9a040c2036,
   0x4023020d404366020c20399808366040c203808366010d9a020c203998013,
   0x166010e020d980435004d4023020c5035004e5008e020e040c103010c083,
   0x1040c0235120d4023808366008d4043140d980438103040d980235010c483,
   0x545036040c103008c0835110d80435120d8083040d44436010d448368083,
   0x1040d44436010d44836020c103004d44836020d45036040c1035120d8083,
   0x1020c10380435008d4043040e5110d80435120d8083040e010c0135010d4083,
   0x1004d40835040c1035020d98103040c023020c0830c0d40235010c103940435,
   0x15020c0135020d40435020c083008c043010d9410380435040d40435020c103,
   0x19430350c0c013a69a8023a040e008300138003008c023010c10366008d4083,
   0x16810399430380139a9a802381038083004e000d98083940139402380838043,
   0x6020c0138003004d998083804399a040e5004e5010d4043008e040e020da,
   0x150c0c023008c08394103998103802369a004d98023a6a8023010c1038103,
   0x1020e5008d4043040e040e020d4043998083810399801350c0d4303004d4303,
   0x1998103808366040e65040e040e020c0138003666020e010e65020e040e5,
   0x408366040d98103008d9810366040c043020c023020c003004d98043998103,
   0x140135008c043010d98043666040e010c0135040d4103004d9810366040c023,
   0x1010d98043004d40135008c0835008d41035040c043020c023020c00366008d,
   0x5940838043004d9410380835040e66040e020c0230c0c003004e008d404366,
   0x418366010d98043004d9808366020c0230c0c00366008d98043060d98043,
   0x180038080c008c0038040e020c0135008d060d40435020c303000e5008d4043,
   0x19a8203040e6a998103aa080d941038103aa0203040e004e110c010c1038013,
   0x545035140c0836460364603040c203040e66020d98103080e140da6a080da,
   0x166080c043040c50366080d98203008e120e008d40435140d4503020c203,
   0x166004e108d9820366080c01366080d98203008c0835080d98203008d98203,
   0x54023020e9448344235120e008d45036110d45038043040e5020d140d8483,
   0x15010c103020e66810369a040c083801380238083a000300138103004d4013,
   0x181035010e9980839a6808380138003999801380139a5004d4023040d4023,
   0x18183666004e000e69410399810380138003699810399a040e004e000c013,
   0x1008d9808366020c043000e040e020d41035080c00399a000e040da68003,
   0x40838043802365000e040d400381835004d42035080c023000e5010d4043,
   0x1008c0c35000d5040d4103010c003008d66010c00366010d98083000c043,
   0x4023008c0035030d40838043940035000c0135000d4003008c0835000d4003,
   0x16998013800394023a66010e668043801380038103000c103040e001c043,
   0x4003020d4003940038043580039980038083000d98003999801380038083,
   0x1010d400399800366000c013820366000e66000d9980138003004e080c083,
   0x166040c02366080d940035000c0138203010c00366040d940035000c0138103,
   0x1000c01366010d98083000d980435000e5000e020c003008c083021d4103,
   0x16010d98083000d9808365000e040c003001c083020d66010c0035008d98043,
   0x142035080c083000c007010d40235041d4107010c00366010d98083000c0076,
   0x400754023000d5080d4203010c003001d5040d4103010c0035040d4103010d,
   0x1010c0c35000d5080c003010d9800366000c083040d6000d98003020c183,
   0x40835000d4003004d40035000c023010c0875000d4003001d40035000c007,
   0x40435000d4003001d40035000c007008d40035000c0075000d4003001c043,
   0x1021d400354083000c04354083000d40835080d4203040c003020c1038007,
   0x54007008d40035000c0075000d4003001c043020d40135000d4003008c043,
   0x54023030d40035000c0235000d4003010c1035000d4003010c183001d4007,
   0x1020d021d030d41036060c0075020d808766040e001c043004d40835008c087,
   0x140c3001d40476001c02380135030d41034183001d408340875040e001c0435,
   0x5060c0435040d050d060d41036060c043004e000c0075001d4007008e5018d,
   0x140075001c0235030d4183001d40c35060c007008c01380035008e5060d4103, 0x59]

private def cw_3 : List ℕ :=
  [0x16a030e8010c000e00430003008c0438008c010c043000c023008e00138027,
   0x1010e01030013800369a050da68143008e00838000c0138083000da680a3,
   0x54023088d402382835004d4023008d40235010c043090d40235010c0438283,
   0x16010d980830c0c0838043040c023040c00394023941835060c043808394013,
   0x54283010e50a0d4283010e008d401343035008d0c0c083940235010c3036,
   0x10c0d4303010e020c01366004d430350c0c0839430350c0c0838023040d4283,
   0x598083004e000c013804366010d40135008c083020d40239404380835008e5,
   0x18003004e020c183000c0135010d4083000e666020d98083004e000d998083,
   0x1000e66000d9980138003004e010d40835040c0039998013800369940838013,
   0x1004e020c183000d940035000c013802365000d4003004e010c0c35010d4083,
   0x15008d41235050c043000e8004c008c0235008d4043030d9804365000d4003,
   0x1001380038008c003002380138023008d9400380239400399800380238013,
   0x19a680438023a0043050da6a010da9a68013a8083040e0023a0043010e0083,
   0x1810366040c01366810369a040c023008d9a008da6a010c043050e008d98043,
   0x140a35008c02399802366010c0c365010e010c043804399801366008c14399,
   0x19980239a5004d40435010c023010e8043668023a0043004e000e004d4013,
   0x169a008c023000da69a004e004d40135008c023a5800366000c023998003,
   0x6001c02366000d9801366004d9a004da68023008c023000c01366004d98013,
   0x1818300130023000c060c020c004c000e01438004e000c008c004c010c013,
   0x1000e5008e9aa028e00038113a8050c048c040c008c020c0238060c050e0013,
   0x18103004d41434113a9a6a000ea8183012301030023020d9812366050e68243,
   0x1010e090e020da681436a044da810366004e66008e050d4003a58003a008e,
   0x15080d4203020c02394023940438043828365010e020d404341839980838083,
   0x1004d404366010c023060d40435020d4083010c023050c183942035080c083,
   0x600c300138023008c0c3004d40135008c2835008e090d402382235008d4023,
   0x6004da66004e9aa004e008c0c3004e004d40439a030e69a020da9aa020c043,
   0x1940439a030d40835020c043940835008d4043020c04366020d98083010c013,
   0x1801380c35048d030e5050d048d40c3030e004d9050e66050e008c043640c3,
   0x10043000c043010d40039400380a3a65048e010d940c340a35030d028c013,
   0x5402399810366040c0438043088e008e8000c004e010c003004e020e0013,
   0x142835040d0a0c04366010c213940135008c2835040d4103008d40430a0c043,
   0x1a8203100c20369a81036a66004ea080c203140c0838010e008c023020c0039,
   0x1040c50366040c403080d9808366040c203140d9a020da68103100da6810369,
   0x402366080d98203010c503020e010e66010d4083120d98083100d9808366,
   0x145035080d4203140c083940135008c50366100d98403080d9840366100c203,
   0x402380135020e5020e010e5008d4043020e5010d4083020e010e004d4203,
   0x169a004e000c0138023699801380436448364483008e66120d4043940838483,
   0x180138003004e010c0035008d980135004d4023008c043000e699a004e000da,
   0x1004d98023000e5000e5800358003004e008d40435020c00399980138003699,
   0x1080d941038203008d9a010c303010e008e004e000e8003008c023010e80235,
   0x14013a65010e008e64303660c0c043942436080d42436080c01366008c30366,
   0x1a66000d9a000c01369a000da66000e8003004da66000e8003666004e000e9,
   0x6008301030023010c008c223000e8000c008c010c060e008c023000d98043,
   0x4023a80230083a00830103004da6a060da94003a8183004ea004300830013,
   0x1a000ea8004c008e0083a040c1035004ea6a5000ea060d4003a9aa0003a8183,
   0x140235010c083a66010e808366010d9402380135010e5010e008c083040e9a6,
   0x1a9a80436a99a000da68003040eaa020c203020e0103008e0103040c043004d,
   0x10003040e0243a020e00430203040c013810364283998283802369a8043080d,
   0x1000c103a80838010c2035000d4003040e5000d4003040e088e9a9aa80036aa,
   0x1040da6830369a0c0c0439a6a0c0d9090e94103a8303010e008da99800366,
   0x166020e6680838043080d980839a68083804369a040e6a5080ea040e020c203,
   0x6020d9801366008c20366008d98043080c08394043990c0d90c0c0438023,
   0x16080c083998103830366080d9980838203020e66010e69a020e040e0c0c023,
   0x43035010e5020d4083004e020d4083941035040c01381030c0c0139982036,
   0x4103010d4303990c0e020d98103a6a040c10366020d941035040c0138103,
   0x1008e020d40435020c1035010d4083040c023940835040d4103020c0438103,
   0x6020c083008c023044d94303808369a040c1035004e5010d0c0d40434303,
   0x1980435008e5010e020c0835008e66010e010d9808366020c0439a5010e8083,
   0x15020c08366010d98083020c02366010d98083020d9804369a020c083004d,
   0x100130103000e00830003004daa008300038020c000c008c043020c18394043,
   0x1694023a004d9a010da68043004e8008c083020d9a004da68023008ea0083,
   0x1004e000da6802394043a66010e80138010e040e0003004e040c00369a8043,
   0x65020e66020e008d980839a680838023004e0083820366010ea8010e0203,
   0x6008d9808399404380838043080c023080c0039402399804381039a68043,
   0x1040d40239404381035008e5010e040c01366004d9980838023080d998043,
   0x1410366040c0138003666040d98103004e000c013808366020d40135008c103,
   0x180435020d4103000e66000d9980138003004e020c003008d40835040c00399,
   0x1804381038000c0138083000c023008c0435010d98083000d940035000c013,
   0x18023a04038010c403004e0103048380838203004e000d9802394083998083,
   0x19a000da68003040e010e82038010c50366000d98003020e66000d9a000c083,
   0x16020ea6a6a8103a8003040e020e8503080e008d98023a668003668003040e6,
   0x15000c10396000d6000c1038083140e9a6a000da6a000c1039a998083a80036,
   0x15010c6035010c483a66010e84835000d4003020e5800358003020e010d4003,
   0x5a684039a94103a84038043100da684835008d140e94043a140c20394023,
   0x1110e66120d98503080e69a120da68503080e008da682039a6a080e010c503,
   0x59820366080c043100e040d4023a65080e040d42039982038103010e8103,
   0x16010e020c4435008e66010e040c6038043945035008c40399810366040c023,
   0x1040c103120e020e080d9808366020c42366040c603940139402380835008e6,
   0x1008c103000e66040e65180e010e5008d4043040d110e5010d4083040d40835,
   0x1020d9820366080c01366004d98023080d998043802366020e66020e010c203,
   0x40039941035040c01380035020e5040d4103004e000c01380435040d4103,
   0x180435020d4103000e66000d942035080c0138003004e020c0035010d4083,
   0x401380435020d4103000e66000d98003004e020c003004d940035000c013,
   0x54043000d402366010c003004d9804365000d4003004e020c00365000d4003,
   0x65000e5800366000c01380435000e66000d9a000c0138083060e004d4023,
   0x15008c0235010c0c3a004d940035000c013804365000d4003004e020c183,
   0x1000c043001c0239a65050e004e000da66010e66010e004e000c023694013,
   0x1008d40035000c043011d40235004d4023010c00366010d9801366008c083,
   0x54003008c0475800358003008c007540135008c023000d5004d4023010c003,
   0x4020c083020e008c083000c043010c043010c01380075000d4003004d4003,
   0x18003818366000e6680038183004ea010e020e8008c2238040c0a0c000e8003,
   0x1020e99820366080c01366080d9a080c023020e801369a802394183a96000e5,
   0x199090e040c01366801369a008c10369a008da5008e8043040c0230a0c003a5,
   0x4023a008e001302030503000e8003010d980835004d98023020c14366040d,
   0x1a5100d4403004d44035100c023040d9840366100c02366100d98403010c103,
   0x69401366008c023a040da68023998023aa0023801301030a0d41035040c013,
   0x166004d98023040d9801366008c02366008d9a010c043040c283000e998013,
   0x1000e8003010c0435000e9410342435080d4203120c003a000d40835020c143,
   0x1695120c003a000d41435004d0a0c003a660a0d9801366004d98023008c503,
   0x40235020d4103000d408366040c003010c083020e668003694003a000c023,
   0x154043000c01354083000d40435020c003008c04354083000d40435020c003,
   0x1010e008c043000da5010e80435008d4043010e66008d98043010e004d4003,
   0x6008c043000c02369a008d9402380135004d4023010e5008d40835020c043,
   0x1666004e000c023008d9801366004d98023008c00366802366004d404394043,
   0x59802366004d98023010c003008c02366000d9980138003004d9980138003,
   0x55004d4023010c003008c043010d6000d98003004d40135004d4023008c003,
   0x140135001d4007008c023940035000c0235000d4003004d5004d4023008c003, 0x5]

private def cw_4 : List ℕ :=
  [0x4023008e8020e00138003a0003050c010e8020c01380030023804300130023,
   0x18143004d98083668083010d9a020e050da680836a6a8083010daa00838143,
   0x600030c0e000d98043a5020d98083010d4083814366020d9a020c043668083,
   0x408394083a5040d4103004d41035040c023020e804366040e8020c1038103,
   0x1010e01030083020e01030023110c00366040d9a040c02366810369a040c043,
   0x60a0da9aa000e0c0c013a810381035000d4003080d8243a8040c020e0103,
   0x19a000c20366800382836680038303660c0da68603000da6a000c20369a8003,
   0x4010c103010e0103010da6810369a040c083942434283a990c0d98603000d,
   0x5a6a000c203010d9a000e69a800380830c0ea040c083008d42034283aa0103,
   0x410369a040da6a040c0835060e9a810350a0ea668003668003080da68003,
   0x6040d9810366040c08366040da68103020c01369a81036a50c0ea040c023,
   0x4120c01366040d941038103008e66020d98103040e66808369a040c1038043,
   0x4003040c30382038283a0043010304230083060302830503a004301038103,
   0x404369a81036a6a040c083000da6810369a8103020da9a82036a6aa080c103,
   0x1010c00369a020da68083010da6a040da9a8103020c003020d9a020da68083,
   0x1010d9a040da68103020c003020c18399a010da68043008da6808369a8083,
   0x169a020c043000c04366010d98043008d98083668083010c00366020d98083,
   0x4043870399802366008c01366010d9a010c023000d9804366010c023668083,
   0x1000c08366020d98103000d9810366080c003040c503100c4035000d4003,
   0x1020c28350c0d4303010d46035180c083000d430350c0c0835180d9180c103,
   0x408366040c903000c0435010d46035180c083000d40835180d4603040c003,
   0x400354103000c0830a0c2035120d430350c0c0434903000d448350c0d4303,
   0x15000c043050d40235280d4a03010c0035010d4a035280c083000c04354083,
   0x19a680138223a030300430c0e040c043020e54483000d5120c003008d4003,
   0x1aa8000c040e0013a0023a010daa8000c080ea0023a0083080c6035084d8203,
   0x1a6aa02030283a004c000c040c080c008e004e110e8140c043040d9a004e9,
   0x54303a5100d8603a000c1036a6aa000daa0003080c203008e66820368283,
   0x1008c4039a68003694603a000c10369a80036a6a000c203080da5140e8003,
   0x598003080d9800366000c403100d9800366000c203668003668003100c403,
   0x41035120d140d49036280c0035140d180d4a036300c003080c203004d98003,
   0x1000d46035280d300c003080c2035120d48834903000d45035240d280c003,
   0x1a998003668003080ea004e140d5240c00354a03000c1035140d49034a03,
   0x669a80136a6a8023000e6a8008c000e010e0c0e004e120c02366108e94203,
   0x50c0c423a5008e5010e0c0e66000d9a000c20365180e000da68003080c023,
   0x1008d98303660c0c043040c28394413a50c0e6430380138483660c0d4013,
   0x166140c043040da6804369a020c203180c1035040d41030a0d41035040c283,
   0x541035040c483008c08366008d942038043040c60366120d98483008d98503,
   0x198203180d41034283830381035040d110d41035040c443004d41035040c483,
   0x1140e040c0235020d180d41034603040d981030a0e5020d110d41034483040d,
   0x150a0c0430a0d9801366008c04366008d98043020c10366008d98043020c303,
   0x54443008d44835120c043020d42035080c0435080d4203020c103180d4283,
   0x1140e040d46035180c1035008d4043040c2435020d4103040d0a0c48394443,
   0x4080e004ea040e040c0c0c043a00838103120d44839460360a0d41034303,
   0x669a100e080c003080e66080e66820381039a6a040e8080e010380830003,
   0x1a020e6a941039410380835080e66080e040c0035080e66080e040d98403,
   0x540830c0c0838103010e66020e69a040e040da6810383036940135008c303,
   0x1040e040d40239430350c0c043810350a0d4283010e5040d40430c0d4103,
   0x1180d40230c0d9802366010c10366010d98083080c60366010c303020e8083,
   0x669428345035180d0a0d140c043a010d460343035180d0c0c043a5040d4203,
   0x40838083088d9810365010e040c02365010e040d4043940838103010c083,
   0x15008e66010e020c2435020d4083008d40835020c043010e66010da68083,
   0x166020c023088c003666040d98103004e000c183940439402366010c0838083,
   0x4000e00830043000c083a020d4123411366020d090d980834243004d4083,
   0x1004da998043a830366010e94083940838043a004e80c0c023040e03030083,
   0x1008d90c0e6a0a0d41035040c0135008c303941836040d9060d8103008e8283,
   0x40839a818369a808366060e940835020c123aa020c0130183010c000e0043,
   0x142234303004e99824369a090c023a040e030300138003004e010d414364183,
   0x666060e66040e6a0c0da681039aa0c0c013800366020e6a060e5088d0c0d,
   0x198303004d41035040c01366008c3035040d4103008d980430c0c023020c003,
   0x6010e00230103a0003001380830043000c183641835004d060c043660c0d,
   0x166040c20380838010c080c008c023040c0039410394043418366020c103,
   0x166000e66000e008c203aa010c103040e020c203004d420399808366040c303,
   0x180435040e5040e020c1039a6801369a8023020da6a008daa5000e580038013,
   0x166008d98043020e5004d4023010d40235080d4203010c083020e010d94083,
   0x1080e004d40839408380435040e5004d4023020d40235010c103040e020c203,
   0x1008d4043040c013808366008d98043080e5010e5010e008d40839980838043,
   0x16998103a040c023008c083000e668083a000300138043008d4103941035,
   0x65040e004e000c013804366010d4103998103801366040d98103004da68103,
   0x4020e01030a0e0003004e010c023000d40435020c00399980138003694103,
   0x4203a8040c01302430303a020c040e040d4083941038103a6aa0103a8103,
   0x5a9a81036aa0103010d98103aa8080c020c00366040eaa8020c000c3030023,
   0x166120d410386039a8683a0103010c00366050e998183aa80430003060c013,
   0x1060d422399090e020d4343a50e0e8083008d46839a110e647039a84838103,
   0x166020d98083008d94483810369a040c043000da6804350a0e9aa020c003,
   0x1a66008d40430a0e8103020c0839982235040d4103004e0c0e9a998203a8103,
   0x5428394303810350a0e5090d0c0e040c043694243a040d42435008d0a0c103,
   0x666080e000c043aa8080c008c203140e0203008301038080c140c0138003,
   0x4083a66000d9a000c083a008e0c0e0203040c0135040e66080e000d98103,
   0x5982839a080d9830394023a080c10369a0a0e6a820369a004e5800358003,
   0x1040daa66000ea80236682039a6a100e000e8004e8010c203080c4238203,
   0x1040da944035100c013a8203080da6a004d98013a50c0e5000d0c0e008e8023,
   0x14283802369a010c203660c0e660c0e010da5010e8083080c103040c4139a6a,
   0x1643039a080c103040d98013668023080d990a0e008da68043080c08350a0e6,
   0x6080c0239aa8080e0043820301038080c50366080d9a080c08350a0e68203,
   0x401306030043a040c080e080d4103998203820366080d98203040e668203,
   0x1080c0436a9aa240daa8280c4030083000daa8020c000c6030023100ea0203,
   0x1aaa8020c000c303110c01369a120da6a140c2036a6a120daa66080eaa8503,
   0x1a6a120e8020c0030c0da9a81036aa0103010d4103aaa02030083000da68103,
   0x1a220e69a140e140c2036a6a848366300ea0503080c043000d98243a6a80436,
   0x166090d9110e642838283040da6824369a0a0c103008d98843998483848369,
   0x1040da68103010da682036a6a080c083000da9a80836a9aaa040c0030c0c443,
   0x1848366140c20366120da68503080c043000da680435120e9a8083000c30366,
   0x18603008e94403a944836100ea080d424364283040d98243660a0c103008d9,
   0x6080c103040e5080e5080d4203004e180d410366080c20399820366080c013,
   0x54203008e66010e080d40135008c2035008d4043080c04399802366010c083,
   0x15008e080d45035140c023940235010c6035010d4083180c0438203020d4203,
   0x14103020c08399808366040c10381035040d4103020e66810381030a0e5004e,
   0x1080d98203040e010da682039a6a080e020c203140c023020c003940435040d,
   0x1040c02366040d9a080c20366810369a080c203010c20366080d98203040e66,
   0x1140d42035080c0835080d98203040c10366080d98203020d9820366080c103,
   0x420366040d98203080c023080d942035080c103802366080e66080e010c203,
   0x1040e080c503004d40835040c1035020d42035080c103040c01366040d98203,
   0x18203140d40435020c103945035140c0835180d4603040c20382035020e66,
   0x1040c023040d402366010c1030a0c0435040e5020d4103080e080d408394103,
   0x6080d4083941038203140c0138003004e010d9810366040c2835004d41035,
   0x166040d981030a0e65080e080d4083941038203140d4103940835040c203,
   0x5140c023020c003998103428399820366080c50366080d98203140c0138003,
   0x1008c0135010d4203450366080d140c0135004d4023080d140d40235010c203,
   0x15040c283004e000d414399810366040c28366040d981030a0c0138003004e,
   0x1010e95010c00399800366000c01380235008d4043000e666040d0a0d98103,
   0x402380c369a010e5004d4023000d5010c003050d402350c0d4303010c003,
   0x16a668013a8043060ea00238013804300038010c00380238020c004c008c003,
   0x6000da9a9aa80138003004e008d98013a6a5060d4183004ea008e69a8023,
   0x5940035000c0138023000e5008d980135004d4023008c043000e69a68013,
   0x6004e000e00130003a004da69a801380038004c000e8008c043004d98013,
   0x14003020e8083004e000d9801394003940038023804358003a6998023998023,
   0x18083020c083000e8083020c043010c043060c003004e5010e69a020da5000d,
   0x1010d40039400380235000e5000e010c0435000e58003804358003998003,
   0x1694003a010d4003a66004d940038023008d9400380235000e5000e010c043,
   0x59a004da68023020da68023694003a010c083008da68023694003a010c083,
   0x16418366060c043010c023008d9808366020c01366020d9980838083008c023,
   0x541835060c043004d41835060c0135060d9060c023010d41835030d060c023,
   0x1640c35004d4023060c0035008d4023004d40135008c023030d41835060c043]

private def cw_5 : List ℕ :=
  [0x102838008e00130443000c0c0c090e000e8020c023010c003008e8010c047,
   0x1830399a040e8203a0043000e088e090e0183008300238010c180c090c013,
   0x6180e69a080e8403a0043000e080d4103a66060e68103a008d98083998103,
   0x198603942039a180e008c003998203a660c0e66040e8203a008d98103998203,
   0x166060c003080d98143660a0c00369a000c103030c413990c0e660c0e004d,
   0x19828369a140c003694403a000c203060c4035018d82235030d8443000d40c3,
   0x165180e000c103030d40c36110d490341836220c00364183660c0c003100d,
   0x1088d40c348835120c443000d40c344835060d8903000c20364143660a0c003,
   0x18023048d5020c0039404366020c0038023040e81830083004382435110d,
   0x40438020c6035088d084d8203a5000d4003050d40035000c143004d94003,
   0x6004d9800399a000e008c0239a9aa000e6aa8000e008c010e010c3030103,
   0x6040d9400341838013940035000c183940035000c183802380235000e58003,
   0x1000eaaa100e800382030a0c023a020c043804369a004da680230c0da9a8023,
   0x668c038003100c4036428343036824366140d860368483000e66080e9aa66,
   0x1000da5100e8003140c20350c0e6850366180e5100e8a03000d98603998803,
   0x546036120c503000da68003120d46036110d46035180c9036300d46038883,
   0x142235180d8443000e69a000e080c2835140d842350c0d090c2835280d8843,
   0x16210c00366000c503080d9850366280c0035180e5300e000c403100d4303,
   0x1060c023a060d441342835280d208d4443140c00366000c4835180d108d4c03,
   0x15000d0c0c103008d40035000c2035000d4003080c043080d9804366020c103,
   0x14003080d40035000c203008c20366008d98043040c18350a0d4303040d4283,
   0x1080d4403100d4203090d42035100c4035080c243004e941035040c0135000d,
   0x1418381835008d40430a0e8083008e69a060d42035100c4035080c243a80835,
   0x1000c123998013a66050e5004e5008e050e008e822366060d4283a020d42439,
   0x4023000e808366044d9801366008c223000da6680138003060da65008e004e,
   0x1020e0c0c0838023a0083008e00130103000c24369a010e8000c004c0a0c083,
   0x1808366004e99801350c0e50c0e008c023a020d430350c0c0839983035010e5,
   0x1040c00366010d98043004e66808369a020c02369a020da9a8083008c013,
   0x404399140d9140c043801366020e668083801369a020e6a6a020e008c023,
   0x1010e8083010e6a8020c010e004e000c0230a0c083699801380835140d4503,
   0x54083008e66020d98083008e004e000d40435010c023a69a020da5004d4023,
   0x1040c003090da5010e5010e004e000da5010e66010e004e000c013694083,
   0x15020d980135004d4023008c103000d9808366004d40135010d4043008c023,
   0x40136940239980238013800369980439a6804380138003008c143010c013,
   0x40035010d980135004d4023008c083000c1236998013800369a680138003,
   0x598003004d98003666004e000c023050c0435010d980135004d4023008c083,
   0x140038043000e020c083004d40235010c003a54083000d5020c003048d98003,
   0x6010d4003940038083020d40039400380435004d98023000e66008d40039,
   0x15000e966008c003a020c023008c0035008d98043010e69a010e008d94003,
   0x4043998043801366008d98043020d9802365000e010c083004da5000e8083,
   0x10003a0003028ea0013000300438004e021c010c031c001c0235004d4023,
   0x4044c048e00238020c004c060c02300030143800369a018daa010e00130023,
   0x1a82836a8243000e010da9aa000e81436a8000e0083060e00c3010300238013,
   0x6694003a010e060c103008e64123411366090d8223000e69a050da048da9,
   0x5a6a008e060d980c369a060c1035050d060e66008e030d9808366020c023,
   0x19a020c023008c043000c0a3941139a004d40a39a008c0a3641239a80238083,
   0x166020c0234183008c023000d40235020d4083004d9808366020c01366020d,
   0x1a00078000c043000780c35030d40c3004d41835060c0135004d060d98083,
   0x6000da6a6a80138003a0003011da99028e6a030e8004ea004c000e8000c007,
   0x4023a66801369a008c02369a008da6a010c043010e80438008c023000c087,
   0x15010e66010e008c047000da5008e801366010e69a804380135004d98023,
   0x5a009d40239404380075008e66010e001c0135010e5008d4043010e008c087,
   0x4004e000d40175004d011d009c003540135008c023000c04799800768047,
   0x169a004d9a004da6a008c023010c0039aa0003001380230003021e00070087,
   0x666060e94003aaa030e004e004e010380230003001380230003001d98023,
   0x1010eaa8183801380438008c080c043010c023000e69a040e66030e9a680c3,
   0x1a804380c0c020c01380438023080d98183a69a8183998303a5800358003,
   0x65020e0c0c08399804399a020e0c0da680839a9aa81038303020da998203,
   0x4013802380135020e50c0d4303020d90c0d90c0c083004e010e660c0d4043,
   0x6010e080c02365010d4043004e008e5010e5060d4183010d9060d9060c043,
   0x19a80236a6a010c203008c04366004e66008e080d99801380239a6643038013,
   0x1040d9801365010e008c103008c01366080da68203004da6801369a008c2036,
   0x18103004e000da680838000c01380230003011d410366004d98023040c02366,
   0x1004d9801366008c10366008d98043040c023010c0039980839a681036a6a,
   0x169a010e694303a020e080c01380038027000d40835020c0235040d98103,
   0x1a020e0013a00838080c004c010c003008c087008d981039980439980838203,
   0x666020e040e694023a010e5004e66020d98083008e008e8020e040e008da6,
   0x1668103008e69a040da6a040c0438043010e8040e080c008c023000d98043,
   0x15008d98043010c043a020e66040d98103004e66040d98103008e008d98103,
   0x169a020e6a5008d4023004ea040e080c0135004d4023008e940135008c023,
   0x1010c0838080c023021c003004d9810399980838103801366020e6681038203,
   0x1800369a000c0438023040e80c0e0083801380138023660c0e9a68303a004e8,
   0x60c0c023020e5800358003008e66000d98003008e004d98003668003010e66,
   0x182036a66020e99830369a0c0c0135004e5008e0c0d41035040c023998043,
   0x1008c0135020d40435020c083010d9808366020c043008c083004e010c103,
   0x1004d4023020e5010d4043008d40835020c043020d40435010c0235010d4043,
   0x15010e5010d4043004e008c0839404399804366004d98023010c01380235,
   0x1aa0083010c603804381038403001d98013994303802380838207004d98013,
   0x1180e69a010da9a8043008da9aa020d40035000c10396000d6000c1038013,
   0x14023430380238083998603998603802399802366008c01366010d9a010c023,
   0x1008e5020d4083010e040e100c00766020e081d9a010e69a020e080d9801399,
   0x166040d98203001d4043810766040e011d98043998083820365008e020e5,
   0x5940235010c10382035008d4043020e66010d98083040e080c023021c003,
   0x1040e100c0075020e081d998083820366020e66040e100c00766020e081c013,
   0x18043080c043020c023000c0875040d98203001d81075040e011d98203666,
   0x59820366080c02366004d9981038023080d98083998083802366040e668103,
   0x15040c043004d9820366080c01366004d98023080d9802366010c203008c083,
   0x142035080c0235080d9802366010c203010c083021c0035040d4103010d4103,
   0x40075008c20766008d98043080d9804366020c403001d4043081c023010d,
   0x1011d42035100c0076081d420366100c0076081c0135080d40235010c403,
   0x15040c023010c003008c047004d9800380175041d4107008d41035040c043,
   0x4047000c0135004d40135040d4103008c023000d980235040d4103004d4103,
   0x1000c0475009d40135008c047000d408740275041d4107004d41035040c023,
   0x6a004c010c003010c0475011e5000e80075000e8047940275011c00354023,
   0x195090c00380435088d40134443000e66090d9801366008c483000e020c003,
   0x1008c0036a5000e9a54243000e8003a004e008d5008d4043020c003a94003,
   0x15120c0035090d4483000c0138043000e8013695110c003a000e8008c023,
   0x4303000c043001da69a004e004da6a004d5010c003a66008d5110c00394243,
   0x1004e008d40435020c0039998013800369980138003004e010c003a00130023,
   0x1060d418394003830399800366000c1839a68003830380135000e5800358003,
   0x19400380135000e66000e008c003a008c0230c0c00364183a694003a004e,
   0x4087699a004e060d9830399830380135000e95008c003a004d6000e94003,
   0x15008e5008e004e000da66010e65000d060d40034183004e010e004e000c043,
   0x154043000c007a66008d4003940038043000e8007008c023060c003008da,
   0x598183660c0c007004da68007694003a001c013694003a001d40035000c087,
   0x4023008c183000d40c35060c00799800766001c01380c364183660c0c007,
   0x15060c047004d980076021d9a001d8087004d9a001d80875021e6800768087,
   0x18000c010e0023020c00766030d418350c0c0075060c0475060d90c0c007,
   0x54103110c01380035040e5080d41035080c203004e000c30380038008e0083,
   0x18020e020e0003010e0023060d9800358003060e5088e5040d4103110d4103,
   0x1000d4003a666004e000e8003004e010e699810399a040e004e000e00130003,
   0x1010300130203010c000e00430023000e008381030013800366000e694003a,
   0x1004ea010c203080da5010e5010e004e040e50c0e998303a004e01038023,
   0x1080e5004d0a0d40235008c013820380236a5008d4043010d9802366010c043,
   0x1a0203080c004c010c0038008c0135040e5050d8103801369a8023040d42836,
   0x1a6998023a008e810369a004e6a6aa008e0a0da68243a002380a0c0230203,
   0x1980138103a5010ea8103008c103008d9050d9050c01366004d98023008c103,
   0x4080c0138003004e008d98083668103040da6808369a8083004da6a040d9,
   0x681035008d40135008c043080e9940438043a080c20369a680138103a0103,
   0x199810366080c20369a040da68203080c013800366020d98103040e694023,
   0x15080d4203004d42035040d4103008d42035080c043080c023010c00394103,
   0x401380035040e5080d4203004e000c0138043000c0138043941035040c023,
   0x56000c0138043000d400396000d6000c01380235010d4083000e65080d4203,
   0x6004d980239940035000c013804380839401366008c0039980235000e58003,
   0x5404399808365060e020c0138003a00038008c18300438060c000c008c013,
   0x19a6a000ea004e00438183a00238010c123030303430003028380038030c013,
   0x10143050d981136070d4013940235008c013812365008e004e070c02394003a,
   0x1a008e010d98123998013a80238010c2235060e9a6801369a008c183a008e,
   0x169a80230d0d98123941235010c3035048d40430c0c0135050d4143008c283,
   0x19980836060d98083050d980836060d98083050c0138003050e5044e68013,
   0x1088d4143050d98043048c0135020d98083008c30366008c343000d40c340a3,
   0x40138003a000e030d40a340936060d81a35088d050d4043048d43436010d,
   0x6060c0438060c000c0235050e54683000d40030a0e000e58003a65040d4103,
   0x15000e5000e010c003050e5000e58003802366000e666004e000e010c003,
   0x1000d400341235000d030c0c358003818366004d4003940038023000d98023,
   0x68003050c18366000e94103942035080c0138003a000e0c0c020c0130303,
   0x6000da5000e8003088da5090d4483000e80035000e9942035080c0138003,
   0x15080e66100d98403004e000c0138083010c0038303020d4283940034503,
   0x1020d40835100d4403004d44035100c023040c00394203944035100c0138003,
   0x166000d98003004e010c0235020d4103000e66000d944035100c0138003004e,
   0x59808365000d4003004e020c043000c2439940035000c013804354083000e,
   0x540235010c00383035008d98023004d9804366010c023000d404366010c023,
   0x600230043000e8083004e060d5008c0035000c22354043000d4003050c183,
   0x666040d98103004e000e0023008d410399820366008e66010e080c0138003,
   0x4003a020d401366008c003a66000e5020e66040d98103004e000e004d4083,
   0x181038103008c0230c0c003008e5030d818366060c04394003a5004d98023,
   0x598083020c00366008d98043010d9400380435000e5000e020c083000c013,
   0x1810381035000e5000d4003004e020e54043000e66008d98043010d98043,
   0x1040e040d980839940035000c01381038103004d9808394003940035000c013,
   0x166020d0c0c0835060d4183010d0c0d9808366040c303020c01366020e66,
   0x19980838103008c0230c0c0035060d4183010e66020d98083004e060d4303,
   0x150c0d4303020d430350c0c083004d9810365020e040c01365020e040d98043,
   0x1000c083a020d9a000da5000e8003010e8020c0138003008e004e031d98183,
   0x401366010d98043008c0035010d98043008d9808365000d4003004e020c043,
   0x19a680836940035000c043a020c0138003668043940035000c043a5008d4023,
   0x68020c0230003010e00138087010d9800365020d98083004e000c02394043,
   0x14003004e010c003a01030023008c0035000e99801366008c003a020da68003,
   0x1a5008d4023004d9804366010c023000e8103668003a0103004d9802365000d,
   0x1000d9808399a040da68103004e000c043001e69a020da5000e8083004d4003,
   0x598103004e000d99810366040c0138003010c0875020e66040d98103004e,
   0x54083004e000d99800766001c08366001d98007020c0138003008d998103,
   0x598083004e000d9804399a020d41839a020c0138003008e004e021d94083,
   0x54023008c0035008d40835020c0135020d98083008c043000c0239998083,
   0x59800366000c02366000d99810366040c0138003010c00780c35004d4013,
   0x15004d0c0c003008c007540135008c023000d5004d4023010c003008c047,
   0x55060c003540134183000c0135000d4003008c087540134303000d4183]

private def cw_6 : List ℕ :=
  [0x4010c000c1136aa00430003050c008c000e00438008c083000c01380438023,
   0x1a6a8000e0103a8083a004380230a0e8008c020c083000da940a3aa004e0023,
   0x598183010e802366020e9a68083a010c303004d98083a668083a010e66040e,
   0x5a680430c0e8004c0a0c008c0435084e5010d088e008da680430c0da64183,
   0x598243a66008ea0a0d982836830394043a8243a0283004d98283660a0c023,
   0x5a6814369a004da68023050c0235050e940239418364183008e004e010c043,
   0x1940438083004d9408381035010e5020e040c023140c003a000e010c0838013,
   0x1580030a0e000e5050d40134283000e99804366020c28365010e020d4023,
   0x14043000e5010d4083000e010c08399800399a000e008d4003414395120c003,
   0x1000d942838003010e8023020c0035004d4023010e998023a010d9400380235,
   0x19a008d9801365020e008c043000e69a804366020e65010e020e004d4043a66,
   0x5400395004d4023010c003540135008c043000c01380439]

private def cw_7 : List ℕ :=
  [0x4043a020e8103040e0023110c003a000381030043801380038020c008c083,
   0x540235010c10399804366004d98023020c103808366010e94023a50c0d4303,
   0x19810366040c0138103a69a0a0d98203a5020ea0a0c0138040ea040e120c013,
   0x146035008c483040e020d45036180d84439986035040e120e040c103940839,
   0x1110e5120e040c1039a5010e810384835108d46034443040e646036110d4013,
   0x6080c003940435020c083998083824366010d98083020e088d9410380835,
   0x1080c20399808365080e040c10366810369a080c203080e008c883000c013,
   0x598103080c20399808366040c2038903004d9808366040c10366040d98203,
   0x15020c1035020d4103080c2039408366040c203890366010d98083040d98083,
   0x1080e5020d4103040d41035080c203080e008c883000d984835040e110d4043,
   0x6110d42039420389035040d4203080e5020d4103080e240c0135040d4203,
   0x16090d9850366140c0135010e5080d4203010e008c483000c30366120d4103,
   0x54e036220d41034e036220c01366008c843000da65080e004e000c60364283,
   0x15008c443000d424342235120d9120c01366008c443000c01381035110d8423,
   0x1942135004d108c00366000c3035048d40134243000c1835090d088d4013,
   0x4003994a035280c0138003664a0364a03004e000c0138083000c023040c043,
   0x16010d400396000d6000c0138083000d400396000d6000c01380435020d4103,
   0x40435000d4003004d6000d6000c0135800358003008c023020c203000c0136,
   0x41035000d4003180d40030c0d40035000c0135008c6035000d4003008c303,
   0x14303010d40135008c083080c00350c0d060d43034183008d40135008c043,
   0x1020c023a5040d4203000e5008d98043000e040d41035180d0c0d40134603,
   0x1000c0235800358003008c0138043a0003001380830023060d40835004d4023,
   0x1941035040c0439981035004d40035000c023040c0438013800394013940035,
   0x169a80238083a0013a00430003a000e0023060e8060c000c0130023010c0136,
   0x1668023010c003a6680139a680235004e99801366008c023a008c0138183,
   0x1060e000da69a004e004daa00130023000e8000c0c3048c01366008d98013,
   0x1940135008c0235004d4023010c24380238004e000d4013940238023a0003,
   0x1010c003a000c0c3666004e000d9980138003030e5004e9401342235008c243,
   0x18283040e0c0ea000e001302030223a8090e008c040c04380c0c04380130023,
   0x19aa8000e008ea090e008c1036a6a090e5060ea6442364443020e66090d9,
   0x6010e0c0d982239a68223801369a090e50a0d4283004d98023080ea69a8003,
   0x14043020e0c0c04399408381035010e5020e040c0239401399808366020c023,
   0x1983035040e68303008e004d40239404383035040d40235010c103010e5008d,
   0x16004d40135008c023008c003a69941835060c0238013802350c0d90c0c0239,
   0x1000c0c399830351a0d91a0c01366008c603000d9980138003060e000d40136,
   0x540135008c0235008d4043010c103010c003a000c0c3048d5004d0c0c0035,
   0x40c35030e5010d4083000d5040c003060e000d4003a5008d9801366008c103,
   0x15000d4003060d40034183088e000d400340a395010c00354083000c1438003,
   0x4043010e80130023020c0038010c000c04383038004c0c0c0035030d044e,
   0x16a5008ea004d4043a643036040d90c0d8103008d90c0d8103660c0d8103,
   0x1000e080c083a8004c0c0c040e80238020e000300138043000da6680138043,
   0x1008d98043000c3035008d4023004d9804366010c023000c283998023668043,
   0x1580030c0d5008c003090e66000e080d40135008c2435008d4043120c0035,
   0x1a8004c180c080e80438008c040c023020c0039983035010e040e95110c003,
   0x1000c083140e66008d98043000d9804366080e66080e020c003020e100c103,
   0x1180d40235008c01366010d98043008c0035010d98043008d9808366020c043,
   0x15004d98023000d402366010c003010d402366010c0035010d98083000c083,
   0x158003010c60354023000d5010c003010c48399800365040e000c0438403,
   0x18023040d4043940835020c013860366020e080e99800366000c02358003,
   0x1a040e080d9a020e69a040da5008e8103004e180da6a040e080c043008e0083,
   0x1808399810366040c013860366040e080c04366020e66040d98103004e180d9,
   0x1020c60366020c203020c0238083940839410366040c013860366040e080d9,
   0x16008d4043180d98043080c08366008d4043180d98043080d980435004d4023,
   0x180135080d4203010d42035180d8203010c013940135008c6035008c2036,
   0x15080c023a5004d4023180d4023080d40235010c60366010c203010e8043,
   0x46035008c20366008d4043180d98043080c02380438103004da6804394203,
   0x4083010d9802394013940238043810369a008e5080d4203004e5004d4023,
   0x1010e66020d9a020c0138003004e008d98083666008e004d980439980438023,
   0x1940235020d4083004d40835020c023010c003940439408366020c01380035,
   0x1a8008c023a020e00138003004d98043a00030023008c083010c003050c123,
   0x16010e94083940838013a6a5020ea004d41035080c20366040d98203080c083,
   0x6004d980839a680838023008c103000c0135010e9980839a68083801380036,
   0x1801366004d98023008c103000d99801380835010e66010e004d98083998083,
   0x4023040c0039a66004e000da5010e5010e004e000c013808366020d94043,
   0x1000c013666004e000da6680138003008c023010c0235020d980135004d4023,
   0x5400396000d6000c013804354083000d40435020c003004d98003666004e,
   0x1800369980138003004da66004e000da65020e004e000c023008c043008c003,
   0x401380435010d4083000d404366004d40135008c023020c003004d998013,
   0x56000d6000c0135800358003008c023008c0135010d4083000e66000d98003,
   0x68020c000c0138103000c083060c24365000d4003004e008d40035000c013,
   0x1000300438203004c040c1038010e8020e004380130103000d4043940438023,
   0x4003694303a040d9140e942039a180e8203000c0239aa694203a080ea8203,
   0x1008e66080d9a100c00366080da68403000c043820369a040da5180e8203,
   0x168003008e69a000da6a000c043820380835040d98203000d9810366080c003,
   0x15008d4043020e010e5000d4003004e54203000d5080c003008e080e6680036,
   0x199810380838043010c043080c083000e69980439940838043801380835020e,
   0x166020e66020e008c02366020e5040e5040e020e008d410394103808394103,
   0x16004d9980438023008c20366004d980439980438023008d980839980838013,
   0x4083000c013808366040d401366004d98023008c103010d40239402380136,
   0x54043000e5010d980135004d4023008c083000d404366004d401366008c023,
   0x15080c0135080d4203004d9820366080c023008c083000c0138083000d4023,
   0x540235010c003940435080d4203004d40135008c023020c00366010d4203,
   0x19408380138003008c303020c003010d400395010c00354043000c0138043,
   0x4023080c0030c0da66004e000da65010e004e000c01369980138003694083,
   0x1010d428366004d40135008c023040d4023140c0035040d980135004d4023,
   0x1008c283010c00354283000d4003060d9800366000c0135800358003008c183,
   0x10c0d5040c0030a0d9800366000c01366000d98003008c30366000d98003,
   0x4043060d418341435000d4003004d060d050c0235090d4483000d5040c003,
   0x15004d4023008c103000d9808366004d401366008c023040c003004e020c003,
   0x5400395020c00354083000c01380435010d41035040c083000e66020d98013,
   0x1010c003008d9802354043000e5010d4083000d40435020c003004e010c003,
   0x15004d4023300c00366180d40135008cc03000c01366000d98003008c303,
   0x15000d4003004d060c0235090d180d44835040cc03000d5040c0030c0d98603,
   0x5300c003004d40035000c0230c0d6000d6000c023090c023000d40034183,
   0x1004e060d41235060d048c0135000d40030c0d4003090d5004d300c00354013,
   0x1000e010300430c0e004c0c0c003004d4093940238183a668003668003008e8,
   0x194203a50c0e5040e080e804381038023040c023a004e000daa0003004e040c,
   0x1020e69a020e004d9801366008c02365010e008da68043010c1039a68023,
   0x1a5040d4103008e99808366020c02399810365010e040c04381035004d98023,
   0x666088e004e000d4013a69a008e66040e9941038103a008e004e000c1836,
   0x4004e048c0c0e0243001300230283000c060c020c000c1430083008da64223,
   0x1050e8023060e5044e9a80135000d050d4003810394003a048e8008c0830023,
   0x422360d0d418360c0d4183090da0e0c0836a6a020c123004d9050e940439a,
   0x50d0d4303424360e0c0835048e641438083044da68083048d414360c0d4143,
   0x1008e9a68003a8020c010e80438030ea008c123004d980a3a0023050d4223,
   0x1050301830103000d41839a048d9818399030e6818380136a66020d98083,
   0x1020e0e0c043020e694103a008e00438183008e0303008e024380a0c000c283,
   0x15020c20381035040e8183010da998043a80830c0da99800399a000e010ea,
   0x541036060d41036060c0236680430c0d98043838366040da060d420394043,
   0x540230c0d402383435040d81435040d8143008d9a010c30366010e0d0c023,
   0x4023020da6802369a8043020c12366050e66050e008e060d41435050c013,
   0x541434303422360d0c0135060d0c0d090d83835060d83035060c24368383,
   0x1008c12366040e5004d4023010e5008d4043020e040e008e0c0d42234343,
   0x5434350e0c0839a060c01366020e66020e004d98083940239404380838023,
   0x10303004307030c0c0238210c2c0c110c004c180c220c300c0035044d8183,
   0x59830369a180c00369a000c28369a80038203a001382830013060300230103,
   0x54023080c2135090d8203088e5000d4003120d6000e100e82035000ea8683,
   0x41035000e5000e080ea8010c50300438a035110d090d9120c40361c0d4013,
   0x6100e8403694083a000e6a5040d4103004ea020e8000e080e8004e140e0043,
   0x6008d9120d9140c2036180d98203110e5000e5000e080e842358003998003,
   0x68003998043a69a8083a000e008da998013a8083a00038010c203a00138483,
   0x165000e010c203a108d6000e66000e008d980039980038043100e8403694083,
   0x544239a104da100da6801384839401344435008d120c2036180d8703998023,
   0x1a66004eaa010c30366088da090e66000ea820302838010c040c0c0c0438b03,
   0x169a004e0c0e5004d0a0d4023090e9980039980038023a820303038043040da,
   0x18283a010c043320d9820366004e0a0e69a080da68013828380235090e68203,
   0x40c0e020c0830c0c903694283a008da6a010c2435080d8283a66080d4103,
   0x169a020e00030a0d942238043a66088ea010e0003022302430283004ea0203,
   0x183039980439a68083800369a010e69a8083a00838003088daa6aaa000c243,
   0x1140c04366080d830399a080d980138303804350a0e6a080da94003a8013,
   0x65000e580038043a080c01385038083040d420360c0e99a080da0c0e8083,
   0x18503998203683035140e684035010e8603100d43039a080d9802366010c303,
   0x59820366080c013848380435080d830366100d8603100d9820366080c013,
   0x450350a0d44034503100d42035080c01384839420360a0d984036140c403,
   0x1804366080d830399a080d9801383038083040c243694303a010da6a020c283,
   0x650c0d44034603100d42035080c01385038043040d420360a0e66080d8283,
   0x18603010c0430a0d44036120e50a0d4503100d8483802350c0d4603100d8503,
   0x161a0d9801382836870369a004e180d9a080d868366004e0a0da870369a8013,
   0x5468360a0d870366004e180d4203468360a0da1c0d980138603008d98203,
   0x180138c03010c08350a0d1c0d860361a0d428347036180da1a0c043120c023,
   0x40135008c70366008c603120d982032a0d43038d035100d140e5100d8503,
   0x6340d980138c0350a0d44034503100d982032c0d8c8366100ca035080d4203,
   0x150a0d4503100d2c0d320d4403280d401347035008c603120d42032a0d4303,
   0x5310d4403280d401347035008c603110d4203290d42838d0366004e300c023,
   0x152c0d310d280d4603110d4203290d8d0366004e300d42435120c4034b03,
   0x5a1c0d980138603010c083088d460346835180d8683008da68043090c483,
   0x146436090d870366004e180c02351a0d828361c0d9801386035080d1a0d8283,
   0x14a035180c4835080ca836340d980138c03008c0835190d090d87036180d,
   0x58d0366004e300c0135280d4603120d42032a0d8d0366004e300d4b034c83,
   0x19a020c04380431c0c3035280d110d290d8d036300d4a035180c4435080ca43,
   0x166802369a010c10369a010da6a020c103010c24366020d98083008e6680836,
   0x166004d98023040d9802366010c103020c603040d9808366020c0430c0c023,
   0x1180d470360c0d470360c0c0835080d1c0d830366080d1c0d8303020c043,
   0x1010d468360a0d468360a0c043008d40135008c08366008d98043020c043,
   0x541035008d4043040c043180c1035020d4083008c30351a0d0a0d46834283,
   0x18a035010d4043004d40835020c023180d408351c0d0c0d47034303020c023,
   0x16140d9440345035100d140c08381035020e140c02366040da68103010c443,
   0x1008c683088d9810360c0d9810360c0c02366040d9a040c043090e2c0d98103,
   0x6040da0c0d420360a0e5080d8303810368303010c023140da6804369a8043,
   0x58603020da0a0c023004d9810360c0d942034303810368303010d942034303,
   0x5424347036180d428347036180c08360a0d424361c0d860351a0d0a0d8703,
   0x14703460351c0d180c08360a0d424347036180d428347036180c08360a0c023,
   0x19a010c28366040d090d98103010da680830c0c503108d9088d40438023320d,
   0x16140c0235020e5020e010c303240d464351a0c08342235190d4683020c0236,
   0x5300c0836120c0135180e51c0d180e008c28366040d088d4243140d98103,
   0x198043010c103a0c0c023a180d4c035300c08342135088c4835340d300d4d03,
   0x6090c0c0c4436428366004e088d4103a0c0d9828399801366008c02366008d,
   0x183035088d81235050e060da68183008e5040e66040e010ea014301830043,
   0x16438360c0da060c0239a680438383088d43039430380239a5020e80438243,
   0x4183004e5048d818366060c023842366008e160d42834123438360c0d8183,
   0x4043a80a0c004c0c0c003008c183020d4583450350e0c1835160d140d4383,
   0x1650a0e040d4243990a0e040c0135004e5008e040d9802399a010e040c023,
   0x1801366008c083020e8283004d40435020c083a00230c0c00369a050e6a8183,
   0x15040c023aa0023180c003004d981439a818369a0a0d40235010c043a5010d9,
   0x14283a84435088d4243020e66040e0c0ea090c0135008ea02830023120d4103,
   0x1180c00366088da048da6a050c2436a0c0da6a110d4303a82435140d1a0e9,
   0x68243004d4043a5020e82835010e998083a0a0c023120d4043a5010e8023,
   0x6008c303000c0c3642236048da68143090da0c0d984436824369a110d4043,
   0x18143004d9804399808381836680439a680838183008c28366010e668043,
   0x16028d9030c1436818366008d4043090d98043814366008d98043090d98043,
   0x10a0c003050d981239a6824369a090c013800369a6a004e000c1830a0d4123,
   0x166090c0236680430c0c443668023180c00366050d9090d98243004da68023,
   0x54423458350e0c22364423458364383088c0135090d9090c0230c0d98243,
   0x18004c008c0430503000e8003060c08350b0d044d8183641236060c22368303,
   0x165020e000c4435010e5020e000e100e0603a001301030043048302038043,
   0x68008e8083080e080c020c503080e5180d140d848366300d8a036240c003,
   0x6080c04369a008da5008e8043040e6a6a804369a004e9981039a9a82038003,
   0x199802366010c103820366802369a010c0839a680435004e94023a020c103,
   0x6040c02366020e66040e040d9a020e69a040e040c043120d9801366008c083,
   0x19aa8000c020ea848304430023040e048302038023801366040d98043998083,
   0x140035000c083a99a000da68003040e9a9a80036a6aa000c103a004e040c603,
   0x54c034a03000d45035300d280c003020e66000d9a000c1038403004e020d,
   0x1008ea110c108c01365020e100e5000d4003020e66000d98003040e100d4503,
   0x16a64603a8003020e50c0ea00030083804380138083180e66060ea000300438,
   0x158003010e008e99a000da68003020e69a000da6a000c08380439a9a8003,
   0x1668003020e66800369a000c0838043100c01380435000d4003010e58003,
   0x15300d8a036240c0035180d140d120d9300d8a036240c003010e008d98003,
   0x1100d44835300d280d240c0035120d4c034a034903000c0439460345034483,
   0x1010e54903000d5240c003010e008d9800366000c08399800366000c0838043,
   0x6010e6a66000e99a000e801380438013842366004d98023100e5000d4003,
   0x6010d42039982038083040e080e140c20399804366020c6039a84436998013,
   0x16008c04366008d98043020c083110c20399802365040e010c0839420394203,
   0x15008c0435008d4043010c4236450364503008d9140d9140c043020d40136,
   0x540435020c503080e008e5008d104d40434423040e666020e040e120d4013,
   0x66a8004e01038043801380430a0d401344835008d140c203940235010c483,
   0x1699802399410380238013802366008e998103994023810380439a5020e8103,
   0x15008c14366004d40135008c023008d980235004d4023010c0430a0c003a,
   0x165010e008cc03000d9828365010e004d940838023140c0030c0e000d4013,
   0x144435008c603000d41435004d0a0c003060e66110da180d9801366008c883,
   0x408366008d40135008c043040c503000c0138103000c1435088d0c0d4013,
   0x180135004d4023008c0835040c503000d40435020c28366004d40135008c023,
   0x1000d50a0c003004e020d42435010d120c0035010d4083000c3035010d0a0d9,
   0x1004d42835140c00350a0d4503000c0230c0c103000d40035000c18354283,
   0x41835110d180d401348835008cc03000d444346035004d220d4023300c003,
   0x14183020d5210d300c00354483000c283580035000c303140d5120d180c003,
   0x6000c0138103000e040c0430c0e5050d41830a0d4003030d40035000c013,
   0x4023008c103080c0039940035000c01380835040d4203000e66000d998013,
   0x4083040d40035000c3035004d40230c0c0835004d40035000c0135000d4003,
   0x1020c0235040d4203000e5010d98083000e040d41835060c0435004d4023,
   0x54103000d40835040c003050d404350c0d4303020c0035020d98103000c183,
   0x15020d4103000d5040c003050d40235010c0035010d4083000c183020d4083,
   0x19a69a004e000e010da5008e5008e004e000e0083000e020c02380138183,
   0x598003666004e000c183666004e000da66004e000c0138103010c003998003,
   0x15000c0c35800358003004e020c0235800358003060d9800366000c0138103,
   0x16040c023000e65000e008d4003940038043000e020d400340c36020d4003,
   0x165000e020d5040c0039980038083008e5020d4083004d41836040d40034183,
   0x65000e010c00381038023008c303000d40435010c0135020d4083008c183a,
   0x16040e004d940038103941035040c0135080d43036080c023000e66008d4003,
   0x10c0c003004e010da66004e060d40835040c303940835040c303801366040e6,
   0x40035000e58003804366000e666004e000e020c003008c083020e008c023,
   0x1000d9400380235000e5000e010c003004d40039400380435000e580038083,
   0x1020c0839401366008c00399802366010c003804366008d4003940038043,
   0x15040d4103020c003008c083020e004d980435000d4003004d6000d6000c023,
   0x54083020c30380135010d40135008c083020e66010d40035000c0135000d,
   0x6008c0230c0c003699801381835008d4043010d0c0e5008d4043010d4043,
   0x166008c0230c0c0039a66004e060d943038013666020e004d98083998083, 0x59818366004d98013]

private def cw_8 : List ℕ :=
  [0x18010e008e004e020c000e0083000c043008e00138003004e010c01380c7,
   0x6a004e000c013804366004e998043994023804380239a5010e80439aa0013,
   0x18043000d404366004d40135008c023020c0039a69a004e000da9a998043,
   0x166004d40135008c023020c0039a66004e000da5010e5010e004e000c013,
   0x59801366008c103000c0138043000c0435000e5800358003004e008d4043,
   0x1000d940035000c01380235020d4103000e5020d40135008c103000d4083,
   0x19801380039a6940235010c043a004e000d4013a66004d940035000c0138023,
   0x6001380038020c0138087010d6000e666004e000d9980138003004e010d9,
   0x100230203000da6818369a060c0438008c000c060c008c040c000c0230103,
   0x43038603840380a0c010e042300238110c180c010c1038004c010c0030303,
   0x1000da68003060da68003140da9a80036a6a80030c0e100da9a80036a6a8003,
   0x56000d4003030d6000c28366000d98003060e080d9800358003060e0c0e69a,
   0x1a0a0ea000e87030403030381c0c050c090c040c060c008c02301838180c023,
   0x142439a82236a090d47039a120e69a020eaa110daaa8483000e0a0d4143a9a6,
   0x1340d0a0d888366140c6039a8e03660a0e6a180e210da9a86038883000e080d,
   0x150c0e110d43038483000c2435110d42830c0e68703660c0e108d9830384435,
   0x4060c023108d45836104d842364b036208d8843000d90e0d82236090d98703,
   0x69a8303a000c090c0136aa0303a00038008c203028380c0e014302430103,
   0x15000e040ea0183060da64303a000d9060e9a68303a000c24366060e94583,
   0x1a050da824350a0d820360c0e94183a9a9aa040e80c0ea000ea8283040d4183,
   0x158003580030c0c04366000e66000e020c20382038060c183004d9830394183,
   0x18043a02038283040d400341835000d060c02366010c103940035000c303,
   0x460384039a64443a000e66090e99840366080c303a668203a0c0e8120e8003,
   0x5980430c0e5000d4003140d40035000c503010d940038083100d940038083,
   0x1940435020c2035020c3038203814369a080e090d428350a0c02366010c203,
   0x1040d982039981038183060d47035140e100d9a080c3039a1c0d41034183,
   0x18020c008c004c010c3038603661c0d420381435080e090d984039982038283,
   0x42036a8020c3035000d030d4003090ea80a0c010c080c0c0c02380235060ea,
   0x5a6a020c20369a80830c0c0139a6a0a0d98013a69a008e8283010daa0083,
   0x4023060c423660a0d98283010da68083080da680830c0d9828369a0a0c043,
   0x401366060e66004e66008e060e004da9a81838008c0436a6a060e00230043,
   0x198283040d98183060e50c0e681436824350c0e9a8283040da6a060c1838023,
   0x5424350a0c1035060c183941436090d98283040d98183060e008d41436090d,
   0x65060d4183010e088c0135060d9060c04399818366060c0438023008c183,
   0x15040d060d4183104d40235010c1035010c183801366088d41835060c043,
   0x1004e090da830366004e9a9aa801366004ea8008c023a0c0c043020c0138023,
   0x1088d98183830366030e5008e5010d402366010c043004e060e0c0c023699a,
   0x1640c399060e0c0c02366090da0c0da5008e8303010c08366030d401340c3,
   0x1008c1035084d0c0d90c0c0135088d8303660c0c023020e5030d088d8303,
   0x100c3008e0083a0003004d980836030e9aa001380c38020e8000c008c023,
   0x5418399060e004d98023a5040d060ea008c08366008e94083a8023030e0013,
   0x166020d80c3008e69a80435004e9408399808366020c0138023a010c01380c3,
   0x166008e998103a8023060e002300130183010e01038004e000d9808340c3,
   0x18040ea80830023008c18350c0e660c0e004d98023a66080d0c0ea008c103,
   0x198013a5040e66040d940038103004e008e8083004daa69a060da9aa0c0c003,
   0x69981036060d981036060c0436681036818369a040da060c043004da6a020d,
   0x1010e8103004d9a040da060e9aa001381838040c008c023010c003004d98083,
   0x1668103941839a810380135060e5010e810366008d40135008c043060e69a,
   0x1004d981035010e66020e040c023008c043000d40839408366020c0138023,
   0x1980c39aa8083008e8000c023060c01366008d4103998103801366040d98103,
   0x166008d9801366008c043060e6a6aa010e8103008e001380035030e6a020d,
   0x199830369a0c0c08380138003004d40835020c013a5004d060e66008e8103,
   0x4023010c003060da5020e50c0d4303020e004e000d4043a64303660c0c083,
   0x15040d4103010d41035040c043004d9810366040c04366040d98103010c023,
   0x1020e9401366004d40135008c023008c00366008d4023941035040c0238013,
   0x65000e940435004d4023020c003a000e004e8008c000c01380835004d4023,
   0x1940835040c0035020d4103000c0138043000c023a00130043000da68003,
   0x6008c023000e6a5000d4003008ea008d9801366008c00366008d5040c003,
   0x5a5008e5008e004e000c023001c0439980135040e5040e004d4103998103,
   0x598007004e000c013666004e000da65010e004e000c023021da6680138003,
   0x1021d9800366000c087666004e000c007666001d98007004e000d4007998007,
   0x1666004e000e699a004e000da5008e5010d4043008e004e000c0138043004e,
   0x55008c003940235004d98023010c0035008d9801366008c043000c0138043,
   0x1000d98003001d9800366000c013666004e000d9980138003008c007010c0c3,
   0x10c0c003008c007540135008c023000d5004d4023010c003008c047008d6,
   0x1540134183000c0135000d4003008c0875060d40134303000d41835004d4023,
   0x15000d019d4003021d50c0c003001d4003011d5004d060c003]

private def cw_9 : List ℕ :=
  [0x10043040e8000c2438008c0038008c010e020e0003008c023020c023020c007,
   0x1a6a6a80038020c040c008e8023020d6000e66000e040e8008c020c043a040e,
   0x1a5040e9404366020c103a004d9808366040c10366020d940038103040c013,
   0x6a6a6a8083a80038020c040e8083040c043008e020e008d9804366010c023,
   0x16a66000d98003008d9a000d9a000c043020ea020c1835010d4083040e94043,
   0x1a5040e8043040c04369a008da68043060da5040e8043040d4083a5020e8043,
   0x166010da68043008c18366004d98023060d9a008c10369a008da68043060d,
   0x1000d9818368083941436040d41436040c023641436040d9050d8103008c013,
   0x4100c110c080e04438004c040c110e0083080c008c020c2038180c008c083,
   0x1080e9a9a8403a300e8300c210c00350a0e998303a040ea8000c41304830603,
   0x598103008e120e020d98103a8020c443804366180e9aa180d98103aa108d9a,
   0x15140d84034423448366100d110d140c103004e66080d98203008e180d98103,
   0x1008c0435108e5110e020da68083108e66180d41038443944835110d140c103,
   0x4443580038403040e66000e66000e080e180e820300230603030300430103,
   0x10c0e0a0d40035000c4835000c4235000e140d400384035000d4003140d4003,
   0x6a80038203a00238004c010c6030083040d4083941038503942236080e6a,
   0x194083998103860380038043040e8010c0c0c080c443008da680039a998043,
   0x184838010c20365140e000e50a0e5140e000e008d43039986038003998303,
   0x1100d9800399a000e020c503080e69a80039a9aa000e010daa00038020c203,
   0x158003120d6000c60366000d98003120d98003180c04366000e6680038083,
   0x56000e66000e010c60366000e66000e010c403580039980038043120d98003,
   0x682838010c3035000d4003110d4003140d5300c0035000c44358003140c023,
   0x15010c043080d40235010c0430a0e96000d6000c02366000d98003010c043,
   0x4483040e66010d400396000e020c1038443802350c0d42434303008d4023,
   0x15120c0235010c50366010c4035010c4435140d4503010d98083100d98083,
   0x166080e99a000e69a80038203a010c203110d4103940235010c103844394483,
   0x65080e66080e120e008c2035040e94103a008da940035000c023aa010c303,
   0x40430c0c04366110e66110e004d982839a6828380230c0d4203942038483,
   0x5aaa00038010c2036aa8000e00430a0daaa00038010c303040e0283a0283,
   0x66a6aa000e008c24369a80039a9aa800380230a0da6a000e6a9aaa80038023,
   0x4003801369a000e6a6a800380230c0da6a000e6a6aa000e008c20369a8003,
   0x1180d4103941038283a65000e040ea0a0d90c0d98603000e660c0da68603,
   0x1a8203110c0236a9940038103aa004d980135000e580038023040ea8008c043,
   0x10a0da8203110d9140d8443990c0d8283828366180d848382036a6a0a0d4103,
   0x1008c60369a090d9090e9a8243008c3035110e50a0e0a0d46034483820369a,
   0x59828368203108d982835110e080d9828368203108c01369a80136a6a8023,
   0x1080da680039a9aa000e080c023a020c103004e180c043040c013660a0d8203,
   0x1a010da5008e8083040d4203a66080e804366080d98203004e99800399a000e,
   0x6180d98023668043020d98043668083040c30366804369a020c103080e69,
   0x1010c1030c0d9802366010c103080e66008d98043040d98023668043040c013,
   0x166020c20399808366020c013860366020e0c0c0235004d98023020d40235,
   0x15020c103004e180c043040d4203940835020c01386035020e0c0d980434283,
   0x1008d42034423941035040c013860350c0d4103080d4203110e5040d4043,
   0x42038120c180c01366180d422383035108e5020d4083004e180d42438303,
   0x18403040c023a008c0835000e5000e040e8004c008c020c4438180e080e0043,
   0x1aa140da9a8c039aaa280c003040da9aa80036aa0003080c6036aaa00030203,
   0x5a686039a9a8c038003040e100d986039a848369a300e6a8903000da686039,
   0x1020da6800369a8003040c60369a800369a8003040e140d986039a68c038003,
   0x16180e220c0035180d0c0d850364303848366300d860368a0366180e240c003,
   0x1080c60369a80036a6a000c2038403040d43036140d844364c036180d8a036,
   0x166120d4c039a240c0035180e6850366300e68a03000c10369a000da68003,
   0x18003040c60366000d9a000c1038503664c0380035180e66300e000c1038403,
   0x15140d84435180d280d8883000d45036120d46034a036240c003020d9800366,
   0x680135180d140d84035180d8403040d46036140d84035180d8403040c013a,
   0x598023010c4239a6808369a8083004e140e5040e945036100d46036100c103,
   0x16a66040ea8003040e008c103a00438008c043180c103802366010d98013,
   0x199986038003643039986038003020e004da6800369a8003040e6a6a8003,
   0x1940035000c08399800366000c1038103a0023801366000d99180e000c083,
   0x4103a6a8000c020e00230103a010c0c0c080c008c043140d4103a5040e8023,
   0x1004ea8010c30369a80036a6a8003040e0203a0043080c01366004d98023,
   0x198103a5020e5800358003040e040e802366000d98003040d9800366000c103,
   0x4083080c443008da5040e80236a6a80430c0d4203a65080e080e8043080d,
   0x19980038083040e802366000e66000e020d9a000e69a000e040c103a0043,
   0x15008d4043020ea0043020c2835010d4083040e96000e66000e010d98003,
   0x4203694083a004d4083a66010d98083020e8023010da940235010c043a8023,
   0x169a008da5040e8043010c203110da6802369a80430a0d4103a5040e8043,
   0x16801369a008c28369a008c20369a004da68023008da6802369a8043010c283,
   0x1180da66004e090da66004e090c02369a80136a5040ea008c0430c0c3036,
   0x1828368203004d982836820369a0a0da080c023008c48369a004da6a008c023,
   0x14023080c42366090d820366004d4023090d98023080c423004d982836080d9,
   0x1120d8603660c0c30366140d40835020c0138603040e66090d82035004d090d,
   0x420399801366008c04365008e008d980239980438043020c2038043860366,
   0x669a0c0eaaa000380130203a002380230103080e020c203848366008d98043,
   0x54103941038083080e69a004da9aa008c0835080e998203a004e6a6a8003,
   0x540235010c303010d42035080c0235080d4203010c083040e010d940838043,
   0x546035180c083080e010c203990c0d90c0c02366010c103940135008c303,
   0x141035040c043010e0c0c0435040e5008d4043040e008d40235010c20394043,
   0x65008d4043040e090d402383035004d4023008d40235010c043040e5008d,
   0x10a0e8103010e040e0303008c043000d98083a0003048e004d40135008c103,
   0x18183660c0c083008e69401342434283a040d98243a66004d9801366008c023,
   0x18103940435020c1035010d98083040c023a0c0d90c0d060d90c0c083660c0d,
   0x18103941836020e66040e040e090d98103a8303004d4013941035040c023,
   0x18003048e66048d81835020e68183008d9810399810382436a0c0d408394103,
   0x6008c023940235090d0c0d9090d0c0c0136430364303008c043000d998013,
   0x54003090e000e580035000c1839945035140c0138003666004e000c3038003,
   0x18000c010e00238040c013800366000e650c0e000e004d4123940035000c303,
   0x1080d5040c00354103000c043aa00230c0c020e020e02030103004e000c303,
   0x4043a5040d40235010c203000d410366010d98083080c003020e8203a0023,
   0x15040ea020c28350c0d8103a5090d830350a0e040e801354103000d5040c003,
   0x1680439a6a020e080c083010c2038203040d9a080d830369a080da0c0c0436a,
   0x169a040c043008d94023820366008e66010e080c08366008e66010e080da,
   0x4023004d41035040c0435040d4103010c023040e66040d98103010d98103,
   0x1040e080d40835040c3035020d41030c0c0235020d41030c0d40835040c303,
   0x4103020c023108c0035040d98103020e5004d4023020e5008d41035040c043,
   0x166060c01366008c08366008e0a0da680236998023a010c1036a6a80438303,
   0x41035020d82835040d8303040c0835050d80436090d9808368283040d98183,
   0x160c0c103020d408360a0e5004d4023040d83038103140c0135090d40834283,
   0x1943038103140d42435020d0a0c10350a0d41034303040c4835020d0a0d4103,
   0x15020c04382135090d4283040d428350c0c103120d428350c0c103020d4283,
   0x10303004300038010c0230003020e004381035090d4083010d980830a0d4083,
   0x16a6aa020d5080c003a99810399a080e000ea040e0013a0103040c283040e,
   0x59818366060c0435040e5040e020c083090da680435004e998023a020c103,
   0x1040ea0c0e0003004e010d90c0d8183643036060c023660c0d98303010c083,
   0x184238020c080e080e0603004e000d4083940435020c1038103998043668083,
   0x18103808399a020da6a040c0036a6a80136aa0023000c2838040e00838013,
   0x1040e66020d98103180e5040e66040e004e120d94003430381039400394003,
   0x598043080d404343035008d98043020c203110e66010e66010e004e180c083,
   0x166090e0c0c04350c0d4023080d4203108e65008e004e180d40235010c303,
   0x169a020c103080ea180d441399801386035088e0c0d420344239980138603,
   0x16040e68303940435020c103940835040c2038203998023668043020da68043,
   0x5420366080c013668023180d9820366080c02369a010c603008c083000e6,
   0x4000e0043008c003660c0d40135008c303010d42039a180d42039a180c013,
   0x544436100c0139a6802386038083a0023020305030083080c10306030043,
   0x18003a8603a080c008c180c0c0c02301030483010d44039a180e5110d8403,
   0x19a830382835180d4c03000e65080e000e100d98003842399a040e69a8203,
   0x54083a040e000e004ea8008c023180daa00230c0d44139a140e66080d8223,
   0x1004daa66000eaa004d42836020e66140d81038003998283680839a68503,
   0x18023a010c203080e0043040c483660a0da080d9140e64303828366180e8203,
   0x1080e6a66004ea040e0c0c02369a004da5008e8023040da9a802366004e9a6,
   0x169a020c103004e180c023040d9808366040c203998103830369a020da68103,
   0x14303008d430350c0c043020d9804366020c103080e66010d98083040d98043,
   0x18303004d40835040c203940235010c1035008d98043040c013860350c0d,
   0x45035080e5020d4083004e180d408383035080e5020d4083004e180d4083,
   0x1008d9a010c203008e040e010d98083a69a004da68023040e82038020c203,
   0x10a0d820350a0d8203004d9a008c30350c0d4303004d98023080d90c0d98303,
   0x169a100da9a8403008c003a080e80138010e040c483010c203660c0da040e5,
   0x16008d98043180c023810369a802399a080e9942038003a66820369a080c013,
   0x6020c443008da68103694103a040c4836460366180c013940135008c6036,
   0x540135008c6035008c2835008d4043180c0835008d40430a0d430350c0c043,
   0x18023080e00838203180e0003004e010d4603428364603020d90a0da020c443,
   0x4103a5080e998203a008d40039400382035000e5000e080c013a0043040e,
   0x4203040d98103940139980238103804394083a66020e801366004da68023,
   0x1008c4835008d4043120c04366008d4043140d9804366020c503020c2038083,
   0x1448346035120d180c043040e010d44435110c0235120d4483010c203940135,
   0x59820399402382038083080c5035004d4023040e5180d0c0d46034303008d,
   0x1000d4083942835180c083802366040e66040e010c2035040e50c0d81038043,
   0x4040e8004c020c140c100c8238300c180c01302038020c100c2030c03004e,
   0x10103100d9801366008c08366008d98043040c503a80a0c180e000304830603,
   0x15080e998403a100ea0c038000c10388036a6a86038000c020e210c2038300e,
   0x168903300da9803000c0839a9aa300e5100e954035600c803a200ea18038003,
   0x16220cc0369803000d9220d8843645036120c60368c0366440da420d98a03,
   0x1800366140e69a280e000c04388235208d4443180da300d990836410d98903,
   0x40838a0366280e69a500e000d98a039a694038003020e200d98503998a03,
   0x54883280d980366300d403000c04399180e66300e000d986039a68c038003,
   0x14603280d50235210ca036600d9300d403000d482345036300d4603280d5043,
   0x169a800369a8003020da6a000da9aa000c083008ea180e0103140d45036300d,
   0x16000d94c038003020c023840366000d98003010d9800366000c043008e108e,
   0x54c03000c0435180d4c03000d46035300c003010c01399800366000c0836,
   0x164c036240ea80035180ea8000c0838080c0238a0380835180d4c03000d4603,
   0x1210c103004e69a000da6a000c0839a9aa000daa66280eaa8003040e080daa,
   0x19a68c038003020d98013a69a008e800369a008e9aa6aa010e8003040c603,
   0x18023a000da68023a6a6a8043a000c203300c80366180e69a300e000da68603,
   0x4043a000c103180d98c039a69803800369a300e69a600e000c10366004e9a6,
   0x1180d8a0366300d9403000c08369a000da68003040ce0369a000da5280d4a03,
   0x1998c038003010da6800369a000c083180c823646036280d98c036500c00366,
   0x16300e66600e000c08369a000da66010e8003040cc03200d998c03800364603,
   0x164c038003666300e000c08366800369a000c103180c90364c0399980380036,
   0x4003010d9800366000c083380d460366300c0036460366300c003020c6036,
   0x19a000c103180c843040d49035300d500d480c0035240d9300d94035300d203,
   0x18003040da6800369a000c203300c803664c038003666300e000c0836680036,
   0x408366000d98003040ce0366000d9a000c103180d999803800364c03999803,
   0x598003010d9800366000c083180c8235280d5403000d4a035300d500c003,
   0x1800366000c103180c90366000d98003020d98003668003040cc03200d98003,
   0x158003020ce035180d4c03000d46035300c003020c60366000d98003020d9,
   0x1200d4603208c1039982038a03949035480c0035240d5203000c04358003,
   0x59a000e6a6a80038203a00130103110e180d49035300c80348135180d4c03,
   0x166000d98003040d6000d6000c103120d9800366000c2038403080c013a8103,
   0x15000c0835000d4003020c4435000d4003040e180d9800366000c1038403,
   0x140035000c10384035000d4003040d4103120d6000d6000c2038403080d4003,
   0x669a8c038003020e080ea0103004e300d4203a940835020c4435040e180d,
   0x6a040d450399280e000d4503998a038003010e66180e69a300e000da68603,
   0x680235004e99820366080c023a010c103100c8239a99820365040e080c013,
   0x1100da68013694023a008c08369a008d4013a66008e8043040c503694203,
   0x18020c100ca035280e64a0380835180e66180e040c50364c03998c038103,
   0x6180d9801366008c10366008d98043080c60366008d9a010c203100e8203,
   0x18083100c4038a03a08430c03004e02038083100d408345035040c403998103,
   0x6010d40235010c0035010d4083000c203940435020c0035020d4103000c203,
   0x18043080d940035000c1038043180d40035000c10395010c00354083000c103,
   0x154203000c2038083200c203100e66008d40035000c10396000d6000c103,
   0x16010c403140d9802366010ca0366010c80366010d40035000c20395040c003,
   0x1210d98203a8c0366004d98023240d98023200d9802366010c803040d980236,
   0x18103450366080c403a5000e5000e040d400385035000e5000e080c403a004e,
   0x1004d4023008d40235010c043040c84366008d98043080cc03a080e66280e99,
   0x666010e008c043300c10380435020d4083208d4103300e99801366008c1035,
   0x1020c4035020c603210d404346035020c403280c0235008e66008e004d98043,
   0x5180c8435180d4043100ca035008d4043140d4043100d4043180d404345035,
   0x19110d180d9110d8603008c5035004d140d4023100d4023180d45035010c403,
   0x16140d98c03040e5180d208d280d460348234a03004d9801366008c023300d,
   0x1000e100d4003940038403004e8010c2038020c023100e01038403300d98c03,
   0x1040e9a6a080e80038100c008e8043080e020d4403a65000e100e80235000e5,
   0x5a68023080e5100e998403a008d40039400384035000e5000e100c013a66,
   0x166010c083080e020e66040e66040e010d981039a6a040e010c013668013,
   0x166020c103020c4038103100c20366008d98043080e5004d98023010d98023,
   0x1010c4039401366008c08366008d98043020c04366008d98043040d98043,
   0x54083300d40835040cc03020c043080e020d9804366010c02366020d98083,
   0x1180d40434c035020c603010c0235008d4043300d40435020cc03020d4043,
   0x54043008c203940134c035008c6035008d300d4043180c0435008d300d4043,
   0x1404366020c403940135008c0835008d4043040c4038103100ca035004d4043,
   0x1080e5010d40235010c083080e020c4035008d4043080e5010d4083080e020d,
   0x410366010e66020e080c603940135008c103940235010c10380435008d4043,
   0x1100cc03008c083000e5008d98043080d40435020c203140d9804366020c203,
   0x59808366040c403010c20366020e66020e010d98103944039440381038083,
   0x16040c403280d9804366020c40366020d98103100ca03008d9808366040c403,
   0x1008c203666020e008d981039981038043100cc0366010d98083100d980836,
   0x15010d98083100d40835040c403280c0135020d98103100d9808366040c403,
   0x15010d4a035280c083100c203666020e100cc03004d40435020c4035100ca03,
   0x166010c203180c0435100d280d4403080d98403300d40235010c4035100ca03,
   0x6000c0138023004d41035080c6035140d4503004d42035080c023040d98023,
   0x180138603010c023040e5100e68603a8120c010c008c080e080c10306030013,
   0x6004e180d98043668083080e69a020da6a040c203848369a020e6a6a8083,
   0x166010e004e180c04366008d98043080e66010d98083080e120d98043998043,
   0x4203848365008e004e180d9802366010c20399804366020c203848366010e,
   0x1998203844369a004e180da6a0a0c303008c0135004d4023080e5008d4043,
   0x198013860369a0a0c303008d4203998203844366004e180da682830c0d98203,
   0x6a8008e8083080e080c50366110d980138603660a0c3035080e66080e110d,
   0x1120c043040e080d98303660c0c02365080e010c1039a9a804369a004e94003,
   0x5444346035110d180c023020e5180d84435180d8443008d46036120d46036,
   0x1004e000d9810366040c28366040c08369a040c3039460342835180d0a0c013,
   0x15008c103940235010c2038203040d98103a66801369a008c203a080c603,
   0x15080e080c103694203a080c6035020e5040e080d41039982038203140d4013,
   0x59a020c203180c023010c003942835040c08366040c30399820366080c5036,
   0x166008d98043080c6035080d140d42034503008d420366080c043040d98043,
   0x198203180d45035080c10366080c603004d45035140c0135080d4203008c103,
   0x1180c0138003004e008d40835040c3035020d41030c0c0235140d4203040d,
   0x541035080c603004e000d40834303941035080c6035140d4203040d98203,
   0x18023940235180d4603004d46035180c023010c00394303941035080c603,
   0x1040c00354203000c60366000d98003004d9800366000c023180c083000c043,
   0x40135000d4003008c603010c0035000d0c0d40035000c0134303010d40835,
   0x540235180d4603010c003010e50c0d4303008d40035000c6035800358003,
   0x6040c0138003004d98013940439404380238083940135180d4603008c003,
   0x16060d828399830381039408366040c103aa0c0c090c000e008c000c0a0c043,
   0x4283660c0da090d42039a180d42039a180c0135080e66080e008c483000e6,
   0x5a68203008c083a008d9a010e69a020e040e8010c2038040c000e010c003,
   0x15010c0435010d4083020c4038023080c00394083a66080d9a080c013668203,
   0x4103000e008d9420381035100e5008d4043100e004d40435020c40394023,
   0x6004e000c4838023000d40835040c00399808365080e004d4203942038023,
   0x19440380235100e5040d4203100e010c103220c003694403940835040c403,
   0x58c0366240d40838c03004d4403941038c035100e5040e300c023040d4403,
   0x18043040c883000d9980138003120e644836180d98603020d98083110d98903,
   0x424380135020d4083110d4c035240d300c01364c0364c03008c10366008d9,
   0x18003668003090c02395110c00358003090e5088d40835020c443000d98003,
   0x540835020c04366040d98103020c0030a0c043810366000d98003090d94603,
   0x4023000d40235020d4083010c0030a0d40435010c02366020d98083010c003,
   0x6000d40139402380839400342435000d090c023940235008c0135010d4043,
   0x418366040d98103010e020c0138003004d980839a68103694283a040c013,
   0x540c36010e5040d4103008d060d41035040c04380835040d4103008d98043,
   0x6000d99810366040c0138003004e020d4043941836020d41836020c0138003,
   0x18000e010c0438040c0138003008c023020c023060d9800399410366040c013,
   0x1004d98023040c003a000e6a6a9422360c0d424360c0c08368283aa004e000e,
   0x1020c0038083020e040da680039a66000e800380235010d4083000e99808366,
   0x669a010e004da680439a9a80438023008c203000e69a008e8000c004e040c,
   0x6a8004e000daaa0003004e020c0436998013810366008e66008e004d98043,
   0x19a680138003004e020d9808369a004d9a004da68023008c103000e6a998013,
   0x4003004e020c043000e5020d980135004d4023008c103000e699801380036,
   0x1810366004d941038023080c00366040d40839408380135040e5040e008c203,
   0x6020d410366004d40135008c023040d980235004d4023010c203080c00399,
   0x18043008d41035080c003941035080c0035040d9801366008c203000c013,
   0x1804365000d4003004e010d5040c003940835040c0035020d4103000c013,
   0x40235000e5800358003004e020d5040c00399800366000c0138083010c003,
   0x140435020c0038043010e5008d4023004d9804366010c023000e66010d98043,
   0x401380035008e5008d4043010e020e5000e54043000e008d40235010c0039,
   0x666008e66010e040d9404380239408395010c00354083000c08380438103,
   0x598103004e000d9808399404381035008e66010e040c0138003004d98083,
   0x199800366000c013808366000d941836020d41836020c0138003004d998103,
   0x401366040d940835040c1038103008c0230c0c003008c023010c01358003,
   0x1008c0230c0c00366060d430350c0c08350c0d4303020c01366040d98103,
   0x15008c0230c0c003004d981835020d4083004d41035040c01366040d98103,
   0x140135008c303000c013641835004d40230c0c003641835020d4083004d4013,
   0x6031d4003950c0c003540134303000c01380435060d40134303000d9060d,
   0x1810366040c0138003004e020c0138087010d9804365000d4003004e010c013,
   0x1940235010c0035008d4043000c013808366000e65040d4103004e000d99,
   0x140875000c0075000d4003004d4023021d6000d6000c023001c04395008c003,
   0x14003001d40135008c007010c0c366010d940035000c0138043004e021d4003,
   0x540875000c0075000c0475021d4023001d4023011c0235000d]

private def cw_10 : List ℕ :=
  [0x40a35800399800380c3666004e000e69a6a004e000e030c023008c0138017,
   0x1010c0c380235000e5000e030d5050c00396000e030c0135000e580038023,
   0x4183008c043001d980c38027004d401340c36028d40035000c0235000d4003,
   0x1010d9800366000c043004d9800366000c08366000d9980138003020c023,
   0x1000d4003010c0138023050d40035000c043940035000c08381835800358003,
   0x15000d4003008c0135010d40035000c043008c183004d4043940035000c0435,
   0x16004e021d40075001c0c36031d9404380138087008d9801380a766060d4023,
   0x540235004d4023010c083060c023010c0075030e009d402740c36028d80c76,
   0x40135010d4043008c14366010d4083060d40035000c0135004d4023008c043,
   0x1028d031d80875008d030d031d8087008d80a75008d060d40135008c0234183, 0x15030d]

private def cw_11 : List ℕ :=
  [0x18018c000e001300538018c000e006300530043a8000c047002300130043,
   0x1501ce640c3980e35028e680c39a69a8013a801380e3004e000da8000c033,
   0x1000300c38000c004e030e008c030c023000e8030c047002700c300878003,
   0x401380c3940035000c1239422351c0d110c00366000c2438003998013a00a3,
   0x6800380430023008c0c354043000e5010d4083000d40435050d4183020c003,
   0x1804381035004d98023010e69a008da6a010c0838103010e008300230a0c003,
   0x19aa8103000e8008e0083008c083090c083a0303010300438043004d9802399,
   0x6020da6a010da94003a8043004d9a004e58003a668003a008e020da6a020da,
   0x168023004d9402380435008e5010e010c023010c22366802394013940238043,
   0x10a0c1035090e6830368243694103a0a0c103008e66004e66008e010d980236,
   0x5404381035010e5020e0c0d41035040c0838103010e010d983036824369a,
   0x598083010e010c14350c0d090d90a0c10364303424364283040c023998303,
   0x6010c013668003940a35004d4023050c003a5004e5008e008d4023998083,
   0x18010e8020c0038013a0043a008c183a020e0043020e000300138083010c003,
   0x6998083a020c003998023a668083aa8010e80436a5010ea000e00830103aa,
   0x1a00238010c183010e008d9050e998023a668023a004da68043a69a010d4043,
   0x59a004d9a008c1839a9a80236a9a6a80039aaa00038013aa8043060e008daa,
   0x1020c103008c103000e66060d98183010e641839981838013694083a008c183,
   0x1000da6804369a8083040e00830003020e004e8010e80230c0e81038010c,
   0x40839402366010c1039a6804369a8083040e010da6804369a8083080e0083,
   0x15040e5020d4103040e020d9808366040c2039a6810369a8203080e040c003,
   0x401369a010e941039410380435010d4083080e66020d98103080e020c003,
   0x1a008e5008e998043a010d940038023a0043004e090d4023a66010e80438283,
   0x10c0c0838010c0435090d8283a66008e66010da68043004e090d98043828369,
   0x19a6a080e000c0839a681038000c020e004eaa010c30380236aa8008e0043,
   0x182436a0a0da9a94023a801382436a8283008daa5040e66080e000d98103,
   0x15040e998103a008c30366090d828366090d8283004da680230c0e69a68013,
   0x160c0da68303020e69a0c0da5008e8303020e008d424360c0e5090d83038013,
   0x18283008da5088e808394003a8040e0c0c010c103008e040e0043020c1036,
   0x160a0c013660c0d4083941038303008c10366010e66020e0a0d980439a68083,
   0x169a040e69430350c0c083a040e008d980835090e50a0e020c0139982836,
   0x150c0d4303020c0435008d4043040d40435020c103020c303020e008c043,
   0x15040d4103010c303020e5010d4043008d40835020c0430c0d430350c0c083,
   0x401350c0d4303020e64303660c0c08380135004d40230c0d40835020c023,
   0x1694043a020c0138283008e008da94103a8083a00238010c303020e010c083,
   0x1a008c303660a0d98283004e66010e66020d98083004e0a0d980439a68083,
   0x1802366010c28366010c303010e008d9830369a0c0c0839a680135040e94103,
   0x54103010c303020e010c08350c0d42834303010e5004d40230a0d40230c0d9,
   0x650c0d4303010e008d430350c0c083940135008c3035020d4083008d4103,
   0x140438023010d9801366008c02366008d980839980838043010c083020d4043,
   0x50c0e020d4043430399808366040c3038083004e000c013808366004d40439,
   0x4103000e66010e650c0e020d4303943038083004e000d980439430394083,
   0x1000c0138043008d408366010d98043004d40135008c0835008d4043020c023,
   0x1020c01380035008d4043010e66010da68083020da6804369a020c083004e,
   0x15000e5800358003004e010d40435020c003999804366020c08366010d98083,
   0x180c3008e004d400395020c00380435008d4023004d9804366010c023000e,
   0x18063004d980c366030c02394003940035000c01380c35000e5000d6000c013,
   0x4050c0075004e5008d98023004e018d9018e94003a5004d98023000e8013,
   0x600130043010e00138003a000c008c023010c0c3a00c300038008c1830083,
   0x18023010e66004d98023008d9802369a010c043010e008d980439a680438023,
   0x669a010e020e020c02380138003a000c01366000e940135008c023a66004d9,
   0x16000e94013a66020d98083008e66010e69a020e020d4013940238043998023,
   0x100a3004d6000e66800369a000c013802366000d9a000c013696000e80036,
   0x1010e8083aa0083060c14380138003a000e00c38004c030c1830003001300c3,
   0x1a99a004ea010c18366020e9a680136940434143a008c083a010da5004d4023,
   0x4183668043668083060c1439a5004d4023020e80235050e998013a80430a0d,
   0x1028e00c300138063666004e000e9414340c340a3a66008d9a010c283668043,
   0x660e0c0135010e66020d98083010e008c303000e800369a680138003a0003,
   0x18000c004c028c013801380c35030d40134183000e99070e68183660e0d4023,
   0x18004e000e010c003028da65030e004e000da66030e66030e004e000c013,
   0x16000e66000e008da5008e5008e004e000e5008e9a5060d40234183008e8043,
   0x1004d98003668003008c0a39400396000e004d98003999801380038023000d,
   0x1800340a3004e018d400396000d6000c01380c3060d4003a070d98003668003,
   0x69a81138048c000e8000c004e010c008c013800380a35044d068d400340a35,
   0x15000d4003030e5088d40134443000d41435004d0a0c003060e000e64113,
   0x5a9aa010c283008c083000e69a81438000c004e010c000c008c023010c023,
   0x1010d9824350a0e68243004d428394283801369a008c283642839982838023,
   0x18013aa8083060c0838283008e8000c004e020c003004d9048d980134143,
   0x59a010c14369a80436a9a6808369a8103000e6a6a808366040ea8040c003,
   0x166010c143020d9802366010c14366010d940438083060c083010e668023,
   0x19048c0836412366050c083010e6412366050c08382835004d4023048d98023,
   0x18023010e8303008c083110e0103020e050300438023008c103000e5044d,
   0x166004e940135008c023a0c0da68023a66000e66000e004d9a000e69a8003,
   0x142835008d40430a0c0135010e5010e008c303110c08369a0c0da6a0c0c013,
   0x1110e040d983035090d4243004d980230c0c4235108d0a0e5090e0c0d4023,
   0x10a0d4283008c043110c08366802369a008c01369a010da5010e8043008c083,
   0x1010c4239980135004d42435090c023008c423650a0e008d428350a0c0135,
   0x1660c0e69a0c0e010e040e140c0439441350c0d108c0435004d430350c0c023,
   0x650c0d4303120d850350c0d4303120d8503010e040c08394283990a0e008e,
   0x54443004e5120d428344434483008e040d42834443448350a0d110d120c023,
   0x540435020c103040e140c043801366040d944838103020e69a040e140d4443,
   0x6140d40435020c1035008d4043020d40435020c103040c083940235010c083,
   0x6004d985035020e5020d4103040e140c043941035040c083940435020c103,
   0x5404345036120c023940435020c5036120d40435020c50366020e120c023,
   0x1008c083000e699a004e000da69a004e000c0138043699801380835140d8483,
   0x1004e000d4243944835120c0138003004e020c0035010d980135004d4023,
   0x1060c043000e004d400396000d6000c01380435020d4103000e65120d4483,
   0x40c3008d40435020c00354103000c18366000d98003004d9800366000c023,
   0x4003004e010d40235060d40134183010c0039400340c35000d4003004d4023,
   0x19802366004d40135008c023008c01395008c003940235010c0035008d98043,
   0x1010c003004e010e66000e69a000da54483000e8003004e010e004e000e030d,
   0x6000e0013002300038020e010c043010c1830c0c00394023a5000e5000d5,
   0x1802366000e69404394043801380038043000c01380839a66040e6681038013,
   0x6008d9801366008c003940039400380235000e580038043000d4003998003,
   0x1400396000e008d980039401399802365010e008c01380038043000c0138083,
   0x65000d6000c013808399801366008c00399400380235000e580038043000d,
   0x1010c20381038010c004e000c0138103020c083000c01380838023008d4003,
   0x6000d4083998083802399801366008c20399801366008c02366008da68043,
   0x1998203668203004e5004e66008e080d980239980438203008e040e010c013,
   0x166010c043008c203000e65020e008e66040e65008e040e010d942038103,
   0x166004d40135008c023040d9802365020e008c01366004d98023010d98023,
   0x40138003004e040c0435040d4203000e666004e000da66004e000c0138103,
   0x598003004e040d41035080c003999804366010c01380035008e66010d98043,
   0x14103000e66000d99804366010c0138003004e020c043010d5080c003998003,
   0x1020c00366020d400396000d6000c0138083008d400396000d6000c01380835,
   0x40138103010d940035000c013810354203000e66000d98003004e040c083,
   0x14083010c043000e5020d98083008d9808366020c043010d9810365000d4003,
   0x15000c013808380135000e5000d4003004e020e5008d40835020c0235020d,
   0x1004d40035000c0135000d4003008c023020c1838023008d980839400394003,
   0x540135008c083060e004d980435004d4023020c1839940035000c01380435,
   0x140035000c013804365000d4003004e020c183008c023030d40434183998043,
   0x15008c043008c023060d4043418366010d98083060c01366010d98083060d9,
   0x150c0d40430e0d402340c343035010c383004d40435010c01366010d4013,
   0x6031d41c36030d40c35030c013806366004d9801365010e008c023030c183,
   0x1000e66008e69a80438043a8000c004e010c000c043a00130023030c0038013,
   0x166020e65010d4083020e020e004d9a010e6a66004ea020e020e0023008c083,
   0x68083010e004e000d40435010c023a0003004e010c00366010da66010e8013,
   0x1801366004d98023008c083000e5008e99808366020c0439a68083694023,
   0x1000c043004e030e004d5010c003998003666004e000c013802366010d94023,
   0x4008c0436a9aa0003a0013a80438040c008c020c0838008c020e00138003a,
   0x169a801366004e9a5000e8023a008c04399800366000c023aa002300838103,
   0x166004d98023008c043a66008e668043810369a008e6a66004ea010e040c013,
   0x1998003668003008e668003696000e8003010da66000e800366000e94013,
   0x1008c0c3000e699a004e018d4023940035000c0435000d4003010c01380c3,
   0x4003a000e80078011c000c001c008c011c043028d9018d980135004d98023,
   0x19a801380036a8000c0130023009d64027000d98003001e66000e011da54103,
   0x1021c003a000c001c01380136998003a000e8008c0078000c001c063004da6,
   0x140835010d4083020c013a8020e008e008e010e001c0136680439aa00438023,
   0x5804766008e65008e010e001da680239a68013940839408380139a680839,
   0x1001e6680035000e99802366004d98023010c003a000c00754047000e998007,
   0x1010e008c060c004e008c000e00230043000ea00130023000c0475800358003,
   0x1050da680439a8143004da680838008c183010e5000eaa0043001300c38060c,
   0x16020e008c183940235010c0434123640c3030e5010d4083020e060d980439a,
   0x180c39980c3a6aa030c004e008c000e0023008d941835060c043801366020e6,
   0x16010d80c399808381836a6a80136a8008c183010e018380138003004e004d9,
   0x4023008c0039a5060e66060e004e000d40c3a5010e5008d4043020e060e6,
   0x198083010e81838008c060e004e000e8003a001380135004d980135004d4023,
   0x5a998003a5030e9418394183802369a010c183940235010c1436048e66020d,
   0x54003a001c0136a5000ea008c047000da9401366008c003a8004e000c007,
   0x6002300038013804300138003001c0635009d80079a009d9011da001d98047,
   0x1004e010c00399a010e6a6a80436aa0043004e008daa00838010c0830003,
   0x15040e5010d4083040e004d40835040c2039408366040c2038023080c003,
   0x540135008c043040c203000e66040d9801365080e008c203000d941038103,
   0x1a5000e54103000d5040c003004e008d410366004d40135008c023020d98023,
   0x1004e008da5000e5000e004e010c007004e000d9980138023940135008c003,
   0x1a58003a008c023008c003011d4007998023666004e010c00765001d4007,
   0x166008c047000da6680138003001d9980138013668013694003a004d4003,
   0x1000e001300038060e001300230183000e00138087010d9009d40075001c013,
   0x194003aa030c028eaa0023030c01369a030da68023a8043001300c30023008c,
   0x1010ea00c30043004d98093680a3699801380a36a030c043aa00430023028da,
   0x1a000e8004c008c0c35030da010da68043028da80c369a030daa010d40636,
   0x180138003a000c01380c380135000e9404366004d40135008c023020c003,
   0x404399802366010c10366004d98023010d98023666004e010c083040c043,
   0x65000d4003004e030e6680039a58003a000d6000e9a5040d40435020c103,
   0x19a004da5000e8023008c183000c0079a6a6a004e000daa0003004e009d4003,
   0x59801366004d940438023008c183000c087699801380c35060e6418380136,
   0x1008c08766008c04766001d98007004d9800766001c023008c0c3000d980c3,
   0x1021d40076011d80276018d40c35060c0075030d4183001c0135004d98023,
   0x1000e6a6a8004e000daa8000c01380230003008e8010c004e000e008c0a3,
   0x1060c008e80438004e000c0138023000d9802369a004d98013668023008c043,
   0x1940838183004e99824366060c183a69a80036a64243a8003004eaa0a0c004c,
   0x4023010c00394023a66010e69a010e004e000d98023a50a0e5020e060d4283,
   0x195008c003998003666004e000c013801366008d94023801366004d98023,
   0x598023004d9804369980138043008c043000e69940035000c02380138023,
   0x54023000d402366010c003010e8004e000e030c0135004d4023008d98023,
   0x54043004e008c023060da680136940035000c043a008c023030c0039a94013,
   0x19801369a008c043000e030d9030d9801380635030e640c3801366004d94043,
   0x1418366008d060c0235004d4023008d402366010c043010c0c3000e5008d,
   0x4003001e666004e000da6a58003a80138003004e009c0c35004d018d98013,
   0x5018d401340875008c0475008c0c3000d9030d9801366004d98023008c183,
   0x5401366008c023060c003004d998013800366680138003008c063005d4027,
   0x166000c007014d406340c35030d4023060c0035018d030d41c35070c01340c3,
   0x4003011d5004d011c00358003011d98003001c0635009d4047000d6000c047,
   0x15018d060d41835008c0c35008d060c303000c0075401340c35008d030c023,
   0x5005d40074027018d40435010c013804795009d031d018d060c0035000c087, 0x54027]

private def cw_12 : List ℕ :=
  [0x1804369a004da96000ea008c083000c043a0023001380478010c000c0238043,
   0x1a010e00030083001e8001c008c011c023010d402366004d9a008c043000d9,
   0x10003010d40039400380c3940c35030c0135000d060d40035000c183008c003,
   0x1a66004d98023010e804382036a8008e0203004e000e0043000e8007010e,
   0x1004e000e66020e69a040da9a8103004e000e008d9402381039a68023998023,
   0x1009d980235000e5000e010c003001d9802365000e010c003011e65040d4103,
   0x1021c0035005d4003001d4003009e66000e80075004d98023000d66010c003,
   0x1004d4003a5010d4043004d9808366020c023000e808369a000e8020c023,
   0x1004e660a0da68283008e040da5040e802383038000c0c0c010c003a001c043,
   0x1a5000eaa004d98003aa8008c1030023a8303001380030183008d9090d98243,
   0x18303004e000da69a004e000c18369a020da060e6a66040d98103008ea040da,
   0x4303010c003001d980235000e5000e010c003011e5060e5040d830366040d,
   0x15060d400340474183008c0035060d40034183008d40035000c3035000d4003,
   0x40075000c047030e5060d428360c0c00399a000e060e001d40c35030c013,
   0x15010c0235020d4083010c003a001c0435000d4003001d4003009d400358003,
   0x15001d009d4047030e5000e5000e060e001d40035000c0075000c04794043,
   0x4010c000e8020c008c083000c013a0023011d98007668007008d9a010c047,
   0x1001380038020c103000e8010c0136a6a8004e010c028c030e8008c000e0023,
   0x59a020c0430c0c043040d9802366010c10366010d98083040c0438303010e,
   0x1004d9804366010c0230c0d9804366020c10366010d9a020c103008d98083,
   0x428366008d98043020d980430a0c02366008d98043040d9802366010c103,
   0x150a0d4283004d401343035008d0c0c023040d41035040c02383035020d4023,
   0x4008c040c020c043a020e0c0c004e000da68043a00130003060e010d4023a,
   0x1a000e69a000e008ea8043008daa668003aa80830043040c0836a5020ea8043,
   0x199a008da6a008c01369a80436a5040d4103008ea8043008c10369a80436a99,
   0x15010d060c023a010e5040d4103010d40235010c1035010d4083040c043008e,
   0x15008c043940235040d4103010c0438023008c003060e66060e6940434183,
   0x1801380038043020d4183990c0d98303004e000d980135010e5010e004d4013,
   0x1941835060c01380035004d9801366008c023000c0c38023666004e000e69a6,
   0x1a01038004e040c000e0103040c103008c003a010d9800354023000c0c39,
   0x6040e008c023040c003998083a00030013808369a020e941039981038023,
   0x4083666004e020d4083998083801366040e66040e004d981039420394203,
   0x15060c08366040c1035050d4183020d9a040c103008e8020e8000c0138083,
   0x6000e9982039a684038003a004ea080c203010c013a01038004e000d4143,
   0x598283660c0c10369a8203080da6828366004e998023a0c0c1036a994403,
   0x16020e942135088c10366080c20350a0d088d90c0d8243040da68203080c043,
   0x6010d980835020e5020e004d998103801366040e6681038023008c103000e6,
   0x1008c023020c0039a5020e5020e004e000d4043a66020e66020e004e000c013,
   0x6694083a040e004e000d98083a0003004e040c103040d404366004d40135,
   0x4013808366040d408394083801366004d98023008c203000e5020e998103,
   0x5980135004d4023008c103000e6994083801380036940839408380138003,
   0x4023040c0039a65020e004e000da5020e5020e004e000c0138083020d4083,
   0x540435020c00399980138003666004e000c01380435020d980135004d4023,
   0x1008c103000e69a6a004e000da9aa69a010ea80138003004e020c083020c013,
   0x540435020c00399980138003699a004e000c01380435020d980135004d4023,
   0x1800366000c01380235010d4083000e666004e000d9980138003004e010c043,
   0x15020d4103000e666004e000d9980138003004e020c083020d5010c00399,
   0x54003004e008d400396000d6000c0138043010d400396000d6000c0138043,
   0x6008c003a0083020c023020c003668023694003a010c04354103000e994003,
   0x1020c0835000e99a000e696000e8003801380435000e5000e004d4003998003,
   0x4043000e5020d98083008d981035000e5800358003004e040c043000e004e,
   0x400380138043010c0136994003801380435000e940835020c0235040d98103,
   0x1010da66004e008da541035040c043000e5020d4083008d9810366040c043,
   0x4103000c083001e8001c0135008d402366010c043010d9802369980138043,
   0x1020c003010d9804366801369a008c083000da6808369a80136a668003a8023,
   0x598043021c043000d40075001c04366001d9a001c01366800769a001c023,
   0x1020c0030083004e004e001d40235001d4007004d4023021d9800766001c023,
   0x15040d4103008e020e010e8000c004e010c040c283000e014300238010c004c,
   0x1aa00230203080e81038020e008c023020c00399060d8083940135008c183,
   0x6942439984838003642839985038003020e8013a0023040d4203aa00030083,
   0x59a040c2039a6810383036a940035000c043aa004d9800365140e000c083,
   0x1660c0da040e5080d4203004d980230c0d42035080c02381038083998083,
   0x15040c283010e004d941038083940235010c103940435020c10380838013,
   0x180830c0e8000c004e010c1036998013804350a0d4283010e5040d0a0d4103,
   0x666010e0c0c08366008e8183010da681039a6a004e5000ea8004e00238103,
   0x100830603008c023020c003998303660c0c083681835004e5008e0c0d98023,
   0x15010e8043140c103a0603040da6a000da9aa000c043a0283a02830103a8303,
   0x1020e9a68103a180d448394483801369a008c4835140e5008d4043140e008da,
   0x1a080e69a801396000d6000c083aa00138008e080e040c60366110d98483,
   0x5a830366004e66008e180d980239980438603040d98023a0c0c083694203,
   0x14083080e5004d4023020d40235010c103080e040c603004d9860366180c103,
   0x540435020c6035008d4043020d4103180c1035008d4043020e0c0c0835010d,
   0x10c0d410360c0c0835080e5020d4103080e040c6035180d4603040d40438303,
   0x198083180e50a0d83035040d0a0d8303010d42039982038083180e004d41036,
   0x680230003008c183008d43039404343035010d0c0c013804350c0d4303010d,
   0x166004e5004e66008e008e020da680239aa668003aa004e00438083008c043,
   0x1a0303004e00430083040c023020e0023008c00366010e9a6808369a020c013,
   0x66a66008d98023004ea0a0e010c0436a9980039a680038013a8303668003a,
   0x5a68303008e69a0c0da6a0c0c0438043020c103660a0e660a0e008da68283,
   0x59801350a0e50a0e008c04350c0d4303004e660c0d98303008e008d98303,
   0x6020e004d9802365040e010c1035020e5020e008d4103941038043040c013,
   0x1000c0136940135008c043a004d9410380839a6810399801399402380238103,
   0x4083a0013a0023040daa00030043aa00230103008e81038020e0c0c0130603,
   0x15010d98083000c043aa004da680436a6a8083000da9a80835100ea8040c003,
   0x1aa080c0136aa00230c0c040e020c50366020d9a020c013a6a940235010c003,
   0x16040d98103008e8183010d42039410383035040d4203080e81039a6a080da9,
   0x15008d4043080c02366010c7035008d4043080d40435020c203010e140c0836,
   0x15080d4203004d40231c0d980230a0d42035080c02366010c303140d4203,
   0x1040e5010d4083040e020e0c0d91c0d8283660c0c5036470368503020da8183,
   0x16060d45035140c0836060c0435040e5010d4083040e020c5035008d4043,
   0x14023a0c0c0838023180c0035008d0a0d8183941835020d060c043a0c0d4083,
   0x166020e0c0c0135040d0c0d410360c0c083998103683035004e5008e040d,
   0x54283418394043a0c0d40435020c5035020e0c0d41835060c04366020c503,
   0x15010c08380135010d4083020e5010d4083020e008c043020c023000c183,
   0x598043004d404394043801366004d98023008c0835010e5010e008d94023,
   0x166010c303008c0435010e5010e008d9801366008c043020c603000d98043,
   0x14183008d980430c0d43035140d0c0c0135140d4503004d0c0d45035140c023,
   0x166008c023020c0039a9a998103a801380036a8000c0138043020c1435060d,
   0x15008d4043000e666004e000da69a004e000c013802366010d9a004d98013,
   0x1008c043000e69943038013800369430394183430380138003004e008c083,
   0x1008c0035008d9801366008c043000c023030c0135008d980135004d4023,
   0x166008c303000d981835060d4183004d980230c0c003004d401366004d98023,
   0x18043010d401341835008d40430c0c00354023000c0c366060d41835060c013,
   0x1090d98103828366040d98103090d981038283008e004e000e0023000e0043,
   0x180039a694143a004e000e004d4013a5090d82835090d8283008e66040d4103,
   0x15060c00399a000e030d9030d4003940038183000e6998003a000e030c02399,
   0x1000c08366028d980a3004e5000e5008d408366020c043000e008e008d40c3,
   0x540435020c00399980138003666004e000c0138043080c003a008300130103,
   0x1642835004d4023140c003004d40135008c0035008d4043000c0230c0c023,
   0x56000c0138023040d5010d140c00354023000c303642835004d4023140c003,
   0x1004d98003999801380038023000e8083020d41835004d060c0135000e58003,
   0x1008c603000e008c003a020c023020c003694003a010d6000e9400396000e,
   0x1940039418350c0c003801350c0d40134603000e660c0d980135004d98023,
   0x15000e8043004d9818395020d4083008c003a020d418350c0c0039980038183,
   0x540839981038103008c103000c083998023668043010d9050e6804366050e,
   0x15010c0135020d98083008c083000d40435020c08366020d98083004d98103,
   0x1004e000c013a8027004d40035000c0435000d5040c003020c007a5010d4043,
   0x18003010d9980138003699804399804380138003010c0138013800758003666,
   0x16a009d40475011c0235000d4003010c007a5800358003010e66000d998013,
   0x18083694003a008e0003a030c01380878020c00369940435010c01380138007,
   0x4103a6aa8008c040e8043010c103004e0a0e0003a000e8083004e000c083,
   0x1a010c10369a004da5020e8023008d4103a66040e802366004d940838023,
   0x10c0d8283004e000e9430364303004d9a008c10399a008e0c0da68023694103,
   0x1010c013800366804394003a5008d4043000e8083668003a5050e50c0d0a0d9,
   0x15800366000c04366000d940835020c0138003010c0a35008e66010d41439a,
   0x166004e000c043a020c023011c0835010d028d40035000c08380835000e80c3,
   0x15000c023a020d40035000c0239400358003010e030d940835020c01380036,
   0x1008e004e000c01380138007008c0c36940035000c083a008c08766030d4003,
   0x10a0e000e5000d4003050e540135008c203000d5004d4023080c0030a0e000e,
   0x65000d4003004e011d980039a69a004e000d4013a5000e54043000e008e65,
   0x1004e008c103001c01366011d40039400358003004e004e001d40035000c007,
   0x1a6680138003040da65008e004e000da66010e5000e5000e010e004e000c103,
   0x16000d940835020c0138003020c023050c01366000d98003040e666004e000d,
   0x1000d4003020c1435800366000c08366000d98003020c0135800366000c0836,
   0x15000c103001e5000d4003020d400358003020c0138047020d40035000c0835,
   0x158003040c0138023040c0075001d021d4007028d80275000d4003020d4003,
   0x15000c0835000d4003020c023050c0135000d4003040e5000d6000c10358003,
   0x16009d98047020d40835020c1435000d4003020d40035000c083004d4003,
   0x401366008c083001d402766004e001c063680475018d8043009d408740a3,
   0x16011e5010d4083001d018d80475010c027a010d40175009c0435028d40a3,
   0x1020e94013a5000d5008c003008e8083a020c003011c013940175009c043,
   0x1001c04366004d98023020c0878043000da5010e804366010d401366008c083,
   0x1000d9a010da6a020c003011d40279404780235010d4083021d8047940075, 0x166008d4047940c340878043]

private def cw_13 : List ℕ :=
  [0x18003a0043010c000c0138047000700130087050c0238040c041c0030043,
   0x40138003a000da69a80138003a0003004c008c0c3008d4043940035000c083,
   0x40139940435010c013800369980138003008e000e004d4003a666010d98043,
   0x1040e000e8020c023020c0035000e5000d6000c01380c36680039400358003,
   0x1008c043000c043040c043020c0038013808365000d4003020d40035000c103,
   0x15080d4203004d42035080c023008c00366008d42035080c0135080d98203,
   0x15080d4203040c023010c003008c10366000d941035040c0138003008d98013,
   0x540135040d4103008c023000d40835020c0235040d4103004d42035080c103,
   0x141035040c0135080d4203008c003040c02366000d98003004d40835020c013,
   0x4043020c023010d5040c0035004d42035080c023000c1035020d4103000d,
   0x54003020c0135004d40035000c023020d40035000c02354023000d5010c003,
   0x4008c023060c043004d4003a5010d41035040c083000e5000d4003020d4003,
   0x68020c08300130023000c08369a008e5004ea0043001380030083004e0003,
   0x1004e010e9a681036a6a8103008ea010da9aa040d98003aaa0103008e0083,
   0x166020c04399a020da6a020c04380138043a0043010c0135004e5008d4023,
   0x169a008da6a010c043004e000da6802369a8043010d98023a6a80236998083,
   0x1010e5010e008c023000c1038003004d9801366008c0239a6802369a010c043,
   0x1800358003540135008c023000c0839998013800369a004d40439404380135,
   0x540135008c023000c083008e000e004d40035000c0839400354023000c103,
   0x18003940035000c0435000d4003010c01396000d5008c003020d6000d4013,
   0x140435010d4083020c003008c023060c0435000e5800358003004e060d94083,
   0x18043010d981835000e54043000e004d400354083000c0135010d4083000d,
   0x18010c00380138103010c043040c303000c007940c35004d030c0236998013,
   0x1aa8023040e8010c023080d9980438103a004300230203040c008e00030023,
   0x198283000d9814369a0a0c003004ea8010e0103801380436a6a80136a998013,
   0x40839a6802369a8043020e004e008c01366040e99a010e69a020e040e5050d,
   0x10083008c0138000c008e008da5020e5020e004e008d4083a66008d98043,
   0x1998023a0083801366010e8020e0023010c0430103020daa00438008e0103,
   0x19a68083801369a020e6a6aa020e008c043010c1035020e66020e008da68083,
   0x1a8040c083008d9801366004d940438023008c0235020e5020e008d98083,
   0x16008d98043040d9980138043699410380138083040c0836a5020ea040d4083,
   0x1008c01380035020e66080d9a080c10369a080da68203040c0138003004e6,
   0x6010c00394013941035080d4203040c0235080d4203040d420366080c103,
   0x54003a5800399800380138103598023000e9400394003802358003998003,
   0x1004e040d4003a54043000e5020d4083008d41035040c043000e004e040c023,
   0x6020d4003a54043000e66008d98043000e004e020c023008da5000e5000e,
   0x1020c023020da66004e020da5000e5000e004e020c013694003940038013,
   0x1004d40135008c0230c0c083660c0d9400380135004d40035000c023008c303,
   0x590c0d0a0d980135004d4023008c3035004d4023008c283010c0136430366,
   0x19804366010c01366020d9980138083008c083060d428366004d0c0d0a0c043,
   0x18023008c083020c043010c087060c0035050d4143008d41835060c043010d,
   0x15004d9801366008c023010c083666004e010d9801365000e004d400394003,
   0x166004d40135008c023020d980235004d9801366008c023010c083008d98023,
   0x166001d9801366008c007020d9a001d9801365000e008c007020c043010c083,
   0x4007010c023008d980075004d4023001c08366001d401366008c007020c023,
   0x15008c007010c0135021d80075004d4023001c0435021d80075004d98023,
   0x541835060c043010c023011d40876001d40135008c007010d40876001d4013,
   0x19808366020c043020c0875060d4183004d41835060c023010d41835060c023,
   0x15004d4023008c083020c043020c1075060d4183010d41835060c043008d,
   0x1010d980235004d4023010c043008d980235004d4023010c08366010d4013,
   0x150c0c007010d418350c0c0075060d40234303001c043008c0435004d4023,
   0x54283001c0235050d4283001d414350a0c007008c0135060d4303001d4183,
   0x6021d40235010c0875010c0475008c0275010d011c0c35050d4283001d4143,
   0x15008d4043000ea5008e66010d98043004e000e8000ea008c103000c0838143,
   0x1040c003040c10399804369a004da68023020c00369a020da998003a8013,
   0x15010d4043008c083000d40235010c08366010d98043004d9808366020c023,
   0x40035010d428350a0c01350c0d4303008c083000c0835010d40235008c013,
   0x598043664183801369a008c083000c023814380475008d060d40435020c303,
   0x4043010c1030c0c003008c103940435010d4043004d40835020c023020c003,
   0x54083008c0835020d4083004d40835020c023008d41035040c0235040d4103,
   0x15010d060d40135008c0835040c303000d40435020c1835010d4043004d4083,
   0x141835010d060d40830c0c0035030d060d40435020c1835020c303000c013,
   0x1010c004e000e8000e00130043010c08300030023008c183008c243001d40c3,
   0x15060c043660c0d98303020c003a0183004300838060c023a010c020c083a,
   0x5a5000e8183010da96000ea020c0839408366040c003a8020c004e060d4183,
   0x198043010c083a699050e80236a66010ea010c04366060d98183004e9a68183,
   0x166800396000e9940835020c0138003a000e008d98023940135008c0235008d,
   0x1000e58003801366000e668003801366800394003a66000e80038023008c023,
   0x65020d180d40835040c603004e000c0138023000ea001301030023000c0135,
   0x1008d46035180c0135180d4603008c043000e50c0e5180d4603004e000d4303,
   0x166000ea69a004e0003a0003a8083004d5008c00399800366000c01380135,
   0x1a5020e66040d98103004e000e80038004e010c023040c0036a58003a8083,
   0x18023004d4003a5010d4083000e5010d98083000e004e010d9a000e998003,
   0x4003020c01366004d98023020da65000e004e008d4003a66000e6680038013,
   0x16080c01380035040e66080d98203004e000c0138103180c00380838008c103,
   0x1008c503020d41035040d4103004d42035080c023080c003941039982036,
   0x1800365040d4103004e000c01365080d4203004e000d942035080c0138003,
   0x1000d98003004e020c3035020d4103000d41035080c003140d941035040c013,
   0x4003940035000c2835800358003004d40035000c0230a0c04354103000e66,
   0x10023020c303801350a0d4283008d980430c0d45035120d140c04366020c603,
   0x6000e8003004da680239a940835020c023a80435020ea8010c0138003a0003,
   0x598003120e66000e140c00380436998003a000d98003a694023940238013,
   0x1008c0830c0e660a0d4483940038503000e5000d4003090e5000e0a0d98003,
   0x4503000e010d5010c0035008d4043000c0135010d4083000d404366020c003,
   0x18023020c00366008d4043060e65000e010e020d40039402342835010d4083,
   0x166008d40430a0e66008d40135008c0430a0e004d9804394003940038043,
   0x166004d9a008c083000d9808364303998303801369a8023040c003020d98043,
   0x18023040d4083998083802366040e66040e010c103008c003004e060d98043,
   0x15020d40235008c0135010d4043008c103000d9808366020c01366004d94103,
   0x4003010c043040c183004d40435020c0035020d9801366008c103000c083,
   0x54243020e5060e0a0d41438183a0003004e010c000e010c020c008c040c023,
   0x59a008c303120c103990a0e6830385036a69a004e0a0e0c0e004e000d4223,
   0x410394303850350a0e0c0e660a0d9801366008c283110d42839a0c0d98013,
   0x14303004d9140d830366140d8303008c023020c003942834183a5110d4483,
   0x15020c00399800366000c0138043000e66010d430394303801350c0d4503,
   0x1280c008c103000e0083000e0103040c008c10365000d4003004e008d4043,
   0x16a94003aa008d4003a66000e8013a0043080c2038020c4038020e00230203,
   0x59a040c1039a6808369a8103040e010da9a801366004e9a68023a008c103,
   0x15000e94003a280c023a01030013008304038300c08302030023040d98083,
   0x18503998503681039aa140e020e010c000ea00438040c080e020e300da68a03,
   0x666010e040d980439401399802380838203080e66140e66140e020e5040e6,
   0x18083080c2035020e66020e010d981039981038083080c903020c40394023,
   0x1240d9404380235020e5020e010c1035020e5020e010d410394c035300c103,
   0x598103220c04366004d98023040d9802366010c203080d9802366010c203,
   0x4010c100e0c03010c080c0135020d4103040d98103220d9808366040c103,
   0x199800380235800399800380430c0c82366000e66000e008e280e8020c013,
   0x54303210d8a03a020d400395400c00380135000e54803000e008c30358003,
   0x15000e180c013a80835000e5000e180ea0103040e010e300d48234a03a64303,
   0x19a020c103220c043100e69a020da6a040c10394603a940039400386035000e,
   0x59802366010c103220d98023668043020d9a010da68083040c1036680436,
   0x59804366020c08366020c843008d9801366008c08366008d98043040c103,
   0x1008ea0083080c043040c4039aa8080c008c040e300c083080d40835020c843,
   0x169a80236a6a8043080d4013a998023a80435280d5403000e5280d5403000e,
   0x1040c01366810369a040c023020d9801369a008c20369a008da68043080c023,
   0x1080c9035080d4203240c083100e5080e66040d98203080e020e300d9810366,
   0x14103008d410366040c043020e300c0435040d220d41035040c883010d42035,
   0x18c035004d40835020c023010d41035040c0235040d4103010c083100e5040d,
   0x1040c103a100e00438040ca03004d48435210c0235220d4883010c403998043,
   0x18023a008c0836a94503aa008d40035000c103a66000d98003040e8013a0043,
   0x4020c004e04038300c0430203020d98043668083020e9a9a801366004e9a6,
   0x1a140da68103a5004d98023000ea8040e80430603a100c000c083a80438303,
   0x1668043000e280e06030103a010c300e8803000d9802366010c3039a68043,
   0x1010c6039a5040e8043a280d986035280e68603040e9401366008c003998023,
   0x58803040c003020ea5004d0c0e685035008d4043180e840365280e008d9a,
   0x168a035010e940035000c083a280c023940435020c0035020d4a036200d4a03,
   0x1010e66020e180d4013998023808399802399a010e040e180c103040ea300da,
   0x59860366180c043040c88384039402394043860366010e66020e180c08366,
   0x59180c023020d9180d9180c02366180d98603010c103040d9180d9180c023,
   0x1008e8c03010c2035010d4083020d430350c0c083210e5180d9180c01364603,
   0x19808366020c01399801369a008c10369a008da68043040c02384039aa8040c,
   0x18403940835020c023a300c0235020d210e5040d4103220e100e5040ea300d,
   0x1010c103100e020e040ca035208e5210e100e6a300d4013940835020c023,
   0x15040c023020d42035008d4043080c0235008d4043080d9804366020c203,
   0x1100e5010d40235010c083100e010e66010d98083100e5040d4103004d4103,
   0x540235010c103100e5008d42035080c043040e300c083080c0835008d4043,
   0x1020e300c0435220d4883010d49035240c083100e66020e300d40135008c083,
   0x1300c043080d40235010c403940438c035010d40235010c083100e5008d4043,
   0x15010c403940438c03008d40235010c403940438c035010d4083100e5020e,
   0x142038043802365080e020e66080e66080e020e010c103140c08366300d4023,
   0x4083040d9860366180c04366180d982039a180c083040c023020d9804399,
   0x59860366180c02366180d98603010c103004d9860366180c04366180d98603,
   0x1010c103010d40239980438083140d9180d9180c0236460364603010c103,
   0x169a040c503004e000c01380435004d4023040d46035180c0235180d4603,
   0x1040d46035180c103020da68103140d9180d9180c10366180d98603040c083,
   0x146035180c103020d98103140c01380035020d4083010d40830a0e5180d4603,
   0x1004d45035020d140c023020c00394283941035040c08366040c5035040d,
   0x15080c10366080ca03004e000c0138083000e020d428350a0c0435140d4503,
   0x1080d4203040d4203280c01380035020d140e5080d4203040d98203280d4203,
   0x6010d40835280d4a03004d4a035280c023040c00394503941035080ca035,
   0x1000e80038020c083004d9802366010c003940435020c00399800366000c013,
   0x166120e5008d4043040e5010e240d40235280d4a03010c1039980438903004e,
   0x166020c0038083020da6800396000e998003a000e010d944835120c0138003a,
   0x1000e020c083020c01354023000e5008d4043000e010d40235010c003998043,
   0x1020d9400380235000e580038043010d6000e66000e010d9a000e6998003a,
   0x1040c103040c023040c00366008d98043010d9400380435000e5000e020c083,
   0x40836680039a68003802369a000e58003a65100d4403004e000e80038043,
   0x1000e5000e010d6000e66000e020c08358003998003801366000e6680038023,
   0x18023020d400395040c003802354203000e5040d4203000e010c103040c1035,
   0x6010c083020c083004d980435000e5000e020c08365000e004d400394003,
   0x18043010d9400380135000e5000e008c0435000e58003802358003998003,
   0x166010c04366004d98023010d9802366010c083020c08366008d400394003,
   0x40235008d4043010d40235010c0435010d40235010c083020c083020d98023,
   0x5a68043694003a010c023694003a020d6000e99a000e8083010c103008c003,
   0x598043020d9802366010c083004d98043668043004d9a020da68083008c103,
   0x401366010d40135008c083020d980435004d4023020c083008c103000d4023,
   0x4023000c023008d40235010c0835008d4043010d980235004d4023010c043,
   0x166020d401366008c1030c0d94003808366004d940038023040c303010c083,
   0x15020c3035020c28366010d401366008c0830c0d9801366008c0830a0c023,
   0x43035020c283004d40835040c30366020d40135008c1030c0c023020d98043,
   0x40035050d4183010d41435010d060c043004d404343035020c2835010d4083,
   0x54043010d40435010c01350c0d4303020d404343035020d0c0c083008c083,
   0x1020d428350c0d0a0c02350a0d0c0d42834303010c083008c003004d4023,
   0x40135010d4043008c083000d40435010c01350a0d4283004d430350c0c023,
   0x65000e020c0038203080c043010c203180c003040c023080d40435008d4023,
   0x6580038203080d40039402366010c003810366008d98043000e66010d4003,
   0x6080c2035000e5000e040d4003940038203080c0235000e5000e040d4003,
   0x16020d940038103040d9400380835000e5000e040c103008c02366040d94003,
   0x15004d4023080c603040c023040d9808366040c10366020d98103040c0136,
   0x15040c60366040d40135008c203180c10366020d40135008c103180d98103,
   0x46035020c50366020d40135008c103180d40135008c103140c083004d98083,
   0x540835040c103008c1030c0d4043460345035020d180d140c08366010d4083,
   0x4043040c503000d40435020c0835020d40435020c083004d40835040c103,
   0x15020d4103040d40835040c103008d40835040c10366020d98103040c043,
   0x4023020d40835010d4083020c0135010d4083020d40435020c083008c023,
   0x41035008d4043010d40135008c0830a0d40435010c0135020d45035140c083,
   0x166020d98083008c02366040d98103008d9810366040c043010c203180c003,
   0x54023040c3035010d4043004d40835180d4603020c023040d40835020c013,
   0x40235020d4083008d40835020c043010c103140c0035008d4043020d4013,
   0x40135010d40830a0d40235008c0135010d4043008c0835004d40435010c023,
   0x16010c043040c30366004d98023008d9802365040e010c043040c603000c083,
   0x15120c0135140d4503008c08350c0d4303004d430350c0c023008d980236,
   0x166008c02366008d98043010c083180c0035010d4083060d40830c0d4483,
   0x5470351c0c023010d40235010c083140d40235010c0835040c3030a0d98013,
   0x1040c603000c0835008d40430a0d40434183050d40430c0d470351c0c013,
   0x15140d4503008c0835008d4043040c30366004d98023008d9802366010c043,
   0x1140d408343030a0d4083180c0035010d4083060d40830c0d44835120c013,
   0x1020d4083010c103008c003008c103060d4023428341435010c3035010d4083,
   0x15020d4103000d40135010d4043004d40835020c023040d40435010c0235,
   0x40035020d0c0d41035080c603000c103080d5020c0035004d4023000c013,
   0x5180c0035060d0c0d408343035040c603000c0835010d0a0d40835040c503,
   0x1010d40035000c083001d40035000c0135000d4003008c007030c12354283,
   0x1010c043020c0c3009d40035000c0835000d4003004e060c1075000d4003,
   0x41035000d4003004d40035000c023008d40035000c02354103000d5008c003,
   0x15000d4003010d40035000c043004d40035000c0835000d5040c003020c023,
   0x54003004d40035000c023001d40035000c0235000d4003010c007020c0c3,
   0x1010d061d40035000c083001d40035000c0835000d4003040c007040d4003,
   0x14043998043801380038043000e008e00130003a020c023021c1435000d4003,
   0x401366008c183000e9401366008c00396000e66000e008da66004e000e69,
   0x101830003004e008c083001c0135000e940135008c003a020d40c35040d4103,
   0x140435020c083004ea010e0023010e8000e00430003001300230083060e0023,
   0x1a00030123004300038008c0436680239a940835020c013a802380136a5020d,
   0x6010e001380038008c000c050e004d40235010c0c36028d980439a030c043,
   0x164343004d40135008c023048d98023814366802366004da68023010c143,
   0x164303010e660c0d981039a0c0c043801380038083000c14394023a64343,
   0x1666004e000c243010c00358003998003804369941038013800394023a64303,
   0x40430303000d40035000c1135000d4003048c02366000d98003088d98003,
   0x1804366010c0238103a00430023a00830003010c020c003001301030c0e0023,
   0x600238020c403a004c080c008e0043008e00130103000d9802366008c01399,
   0x16080d8603300e80136a998503aa008c503008e66140eaa004385030a038003,
   0x1430350c0c023999801380438303140e69a140d43035180cc03a66040d83036,
   0x10043010e0023060380038010c004e140c04350a0d4283004e66008e0a0d,
   0x10c0e6a64503a9400396000e140ea004e008d9140ea580039980038503a8013,
   0x1140e000e50a0e5200d4403140e000e008e5008e5008e004d40439980438023,
   0x140434603800380236430399860380039983039a6a180e000e008c013850365,
   0x1140d98503010d98083100e96000d6000c44366000d98003110c01399800399,
   0x15008c503010e69980138083860380030a0e0483a100e00438080c023804366,
   0x18283004e140d9850394023940438a0380035008e5010e0c0e66140d4013,
   0x1808382035000d050e58003824399800399a000e0a0d99180e000e69a8003,
   0x1699801386036a100e66000e9a68003a004da66008e80038004c008c6030403,
   0x15008e5010e080d40239980438203004e5140d8403945035008e100e010e,
   0x40239a66040e80435004d4023040e99802366010c103a010c02380138083,
   0x18103004e0083a00138003008c043010d9802366008c013a69a010da68043,
   0x180035010ea66010e66020e040d98043941035080c203941035080c2038083,
   0x1008da69a004e000da998043a69a010e80138003004da998083a69a020e8013,
   0x1404366004d40135008c023020c00366010d9a004d9801366008c023020c003,
   0x6a010c5036a66010d943038043004ea010c3038020c000c0430083000e020d,
   0x68043180e00130103000d4103a5004d4023040e80235090e9404366010c013,
   0x1110d4443008e998013668023010e8043280d940438023a66801369a008c043,
   0x1010c303004e020d42035080c013a5004d4023080d40235010c203008e80235,
   0x1008c50366008c30399a008d9a010c50369a010c30369a008da68043140da6a,
   0x54103004e998023a140d940838023a0c0e00138003008c043010d9801366,
   0x1004d42834183a66140da0c0e69a140da0c0e004e000d982836060e94103,
   0x14503430399850360c0e004e000d4183a66140d83039a685036830380138003,
   0x1801350c0d45034303004d9140d83036450360c0c023008c083000c02369,
   0x1000c28399804366004d401350c0d4303008c023020c00366010d430394303,
   0x1010d9980138003666004e000c013666004e000da66004e000c023020c083,
   0x15800358003004d6000d6000c023010c0435020d4103000d40835040c003,
   0x1000c02366000d98003004d9800366000c023010c043000d40035000c023,
   0x1a010c023a00038103000c004c040c30380135004d4023008d5020c00354083,
   0x54083010c20399804366010c02366020d98083010c203801380039a6804369,
   0x18103000e020d99801380039a66004e000e020d4103a5010d4043008d4083,
   0x490366010d98083080c5038013800399a008d9a010c50369a010c303a0003,
   0x54203240d4203140e5180d4603008d98043080d46035180c04366020c203,
   0x6040c0030a0e666004e000e699430380138003808350a0e940235010c203,
   0x1080c003008c1030c0e66010d400396000e020c00365000e020d98003998003,
   0x166020c1035000e5800358003004e020d5080c00399800366000c0138103,
   0x15040c0035020d9804366020c103000c0135040d9808366040c203000d98043,
   0x6000e020e0023010c18354083000d5040c0030a0e5020d4103000e020d4083,
   0x56000e66000e040c043000e020e004d9402380039402399800366000c043,
   0x15000e5000e020e5004d40835020c023000e66020d98083008d940038103,
   0x54023020c183941439400380435000d4003004d40035000c023020c1838023,
   0x1802366020d98103040e66020d98103040e010c043010c303000e66010d4013,
   0x198013650c0e008c02366004d99808366040c1038023008d99808366040c103,
   0x180235000e580038043020e004e000c023060c01366004d40135008c023060d,
   0x1008c283000c013699408380138003699802365000e010c0839400394003,
   0x1040c10366010d940038083020d9400380835000e5000e040c103040c023,
   0x59804366020c08366020d98103040c103004d9804366020c08366020d98103,
   0x15020c01381435040d42835020d0c0c103004d940838023060d40835040c103,
   0x14103004d98023060d41035040c0135040d4103008c0230a0c00366030d4083,
   0x14043000c0138047010d41435060d40230a0c00366000c1835030d81435040d,
   0x54003008c0c3009d5060c0035060d40434303000c007940235010c0035008d,
   0x1004e008c083001d40035000c0075000d4003001c0c35000d4003004d4003,
   0x41835020d4083004d40835020c023010d40235008d4043010c0830c0c003,
   0x1400358003008c183004d50c0c0039402341835010d40830c0c0035008d4043,
   0x140035000c007940035000c0138047010d40035000c1835000d50a0c003004d,
   0x14103040c0435020e5020e010c123940135008c083a050c0875030d40c3009d,
   0x540035000c043008c023060c01380075008e8047048d40835040c1035020d,
   0x540235010c0835008d40035000c043020c0135010d4043004d40035000c043,
   0x1040d40235010c103010d940438043048e011d400740c35030c0275020d8183,
   0x1000c0835000d4003020c0135004d4023008c183010c043088c0075030d4183,
   0x15010c043040c183008c0435050d060d41435008c183008d40836060d40035,
   0x4103060d40835020c0135000d4003040d40035000c103008c2035008d4023,
   0x54283080d4103060d414350a0c2035040c183004d40835040c2035004d4023,
   0x54183041d410340c35030c0275060c107008d40c35001d030c023044d4143,
   0x18003a8083020c043020c003004e030c023a0023004e021d40c35030c017,
   0x59a008c04366802369a010c043008da6802369a8043020da6a010da994043,
   0x15020d98083010c083020c0035008d4023004d9804366010c023010d98013,
   0x4083020c003010d40235010c0435004d40435010c023010d40435010c023,
   0x6030d40235008d4043010c0035008d4043010d40135008c04366008d98043,
   0x1008e020da5030e80235000d4003010d40035000c043028d40035000c013,
   0x1001d80476021d40c35030c0235004d4023010c00766010e011d980438087,
   0x5409340475011c0a35001d009d80475004d011c0a3004e5004d4023]

private def cw_14 : List ℕ :=
  [0x180c0c060c004c040c0036a8000e8000ea00130003060c040e00130023004e,
   0x18003666004e000c013666004e000da65020e004e000c0230c0c043000c183,
   0x1004d6000d6000c023060c0235010d4083000d40835040c0030c0d998013,
   0x15010d4083000e66000d98003004e010c0030c0d40035000c1835800358003,
   0x15008cc03000c01366000d98003008c503010c203000d940035000c0138023,
   0x1008d46035300c0035020d4103000c5035180d40135008cc03000d9180d4013,
   0x4283008c1035000d4003120d5280c00354a03000c0135800358003008c483,
   0x54003090d40135008c243004d40035000c2835000d4003004d40035000c023,
   0x1008e008d418340c3994003801381835000e80c365000d0a0e000ea020d4003,
   0x1a008e6a69a004ea008e004e000e0103000c18300238060c008c040c000c103,
   0x40138503004e000e040c203000d99801380039a69a004e000e020d4013a69,
   0x199828394083941035004d4023040c013850366020e66040d9801366008c103,
   0x40138283650a0d90a0c013800380835090e5180d8483646036120c0138003,
   0x54283004e000e020c10366000e650a0d4283004e000d9428350a0c0138003,
   0x180238004c008c000c1835000e5000d4003004e050d6000e010d98003994283,
   0x10103000d404366020c0039400396000e010d980039a66004e000e020c003,
   0x1aa004e000e060d98013a00038040c0c0c003060c008c0c0c060c0130023,
   0x1000c303699801380039a69a8013800380836a6a998023999810380438083,
   0x1020d983039402394043860366008e66010e180c01380039a68023a00038103,
   0x1120c013a00838004e000e140c203000d9430350c0c01380039a66004e000e,
   0x598083040c5035120d4483010d45035140c083040e040d980439980838103,
   0x15020c103810365020e040c4835110d4443008d44835120c043020d98043,
   0x16300e020e004da5008d4043010e81038008cc03000e040d98043a5140d4043,
   0x1860366180c0135020e5020e008cc03000e5010e998083a180d9808399300e6,
   0x166140d9801365020e008ca03000e020da65010e004e000e120d43039a180d9,
   0x199830366004d98023180c003660c0d9801365020e008c603000c0138283,
   0x4603000e020d99801380038283040d9850350c0d4303004d98023280c003,
   0x14503000e010d980038243643035004d4023180c00399830366004d98023,
   0x1020c060c000e010e060d5140c003950c0c00354303000c013814350a0d4013,
   0x14023a050e6a9a6a020e6aa01038003aa81830023a001380438020c000e0083,
   0x40039980436050e69a80138043a0003001380435004e5060d4183008e010d,
   0x401366020d82839a9a8013808369a020da82839aa8004e020c023008c083,
   0x65090e66004e010e004d428399801380835020d8283940439404380138083,
   0x6000d9980138003004e020c303000e666010d98043004e010d9980138043,
   0x15040c00399980138003666004e000c0138083040d40835040c0039998013,
   0x408365000d4003004e010c1835010d4083000e66000d98003004e010d4083,
   0x1040c103000e0023010c30365000d4003004e008d400396000d6000c0138043,
   0x544035200c003010c013a8203a00130083a020e004e000da68043a0003004e,
   0x166120d98483010e94603a5100d4803000d44035200c003010d44035200c003,
   0x181035010e5010e004d9801366020e66020e008c023080c00394043a69a020e,
   0x1180c0138003643039404394083860366010e66020e180c0138003004e020d9,
   0x1020d430350c0c0835180d4603004d46035180c023040c0039430399860366,
   0x54303004e000c01380435020d4103000e666004e000da66004e000c0138083,
   0x5a5020e5020e004e000c0138083040c00380135010d4083000e66000d94303,
   0x6000c01380435020d980135004d4023008c103000e6940839408380138003,
   0x1004e010c0835010d4083000e65180d4603004e000d4303946035180c013,
   0x15000c0138083040c0039400396000d6000c013802354083000e66000d98003,
   0x54003004e040c10366040c303000c183008d9802366010c08366010d94003,
   0x1020c08366020d98103040c0030c0d9804366020c0835020c18366020d94003,
   0x1020c28366020c08366020c48366020d98103040d98103140c203000d40435,
   0x15050d4043010d4043090d9804366020c0835020c283040d980435004d4023,
   0x15020c503080c0035020d4103000c3035020d060d41035020c303000c183,
   0x1408360a0c0038023a0023020d404342435020d0a0c1035020d4043120d4103,
   0x6aa004c008c023a00038010c004c030c000e8023030c01354283000e5050d,
   0x5030d980836060c003a66008d80a39a6a008daa028e004da94013940238023,
   0x1a00838010c008c013a0043010e060e00038020c043000e00138183004d4043,
   0x1008d980839a68083804369a8083998003a8020e010c02366000e6680038013,
   0x18003808369a004da5060e8023008e6a65020e010d4083940838043008ea,
   0x1010c023a66004da68023020da68023694103a010c083010e8083040e0013,
   0x541030c0c0138003940235010c083a6940435010c023a010d404350a0d4283,
   0x19a5010e998043a004e000e010c0235060e5020d41030c0d40235010c083,
   0x14003940038083060c003030e66000e666004e000e010d941835060c0138003,
   0x4043000c18366010d98043008d98043030d9400380835000e580038083010d,
   0x18083010d40039400380830a0c103000d404366010c02366020d940038083,
   0x598043050c083641436010d981436010c02365000e010c24366020d94003,
   0x15010d98083000e004e060d40235028d8023004d98023048d9804366010c023,
   0x166008c023060d94003802380c35000d4003060d4003030e5010d4083000e,
   0x1801380038203000c1030c0e80c0c0130203000c1035030d40c3004d98013,
   0x6040c00366000e666004e000e040da65008e004e000e5008e998043998043,
   0x65180e66300d98c03004e000e080c403000c08365000e020d98003998003,
   0x18103080d9800399800366000c013850366000e040d94a035280c0138003,
   0x4083000e040c0030a0d4003940035000c013828358003808358003998003,
   0x140038083580039980038103100c00365000e020d5010c003940435004d4023,
   0x19800366000c0138103080c003040e830366090d804365000e020c20366120d,
   0x166020c103000d9804366020c1035000e5800358003004e020d5080c0039,
   0x15080c403000c08354103000d41035080c003040c303a5008d4043020d98043,
   0x4003060da681835000d4003020ea040d5100c00354103000c2835080d4103,
   0x18003004e020d41035080c00399800366000c0138103040c003020e8008c023,
   0x1010d9804366020c083000d9804365000d4003004e020c0835000e580035,
   0x1a004d40035000c083a5010d98083000d408366040c003020e80135008d4043,
   0x15000c08360a0e5000d5140c003020d5040c00382838023040c003694043,
   0x5983035060e060d41834243940835020c01383035020d81838183004d4003,
   0x198083802369a004da5000e8023010c083080c003040c01399060d80c368083,
   0x10c0c013650c0e004d9a008c30350c0e50c0e008da680430c0c023010d40839,
   0x168043010c043010c003060d418366004d060c02369980138043040d9830366,
   0x1000d980135004d4023008c02366004d98023008d98013668023008d9a008da,
   0x41836430364303008d98043060c023008d9802366004d9a008c043010c103,
   0x15030d40c3004d98023020d4303418350c0d060c01350c0d4303004d4023,
   0x140135004d4023008c003060d41836040d90c0d90c0c01366008c203000c103, 0x540c36020d401366008c103000d]

private def cw_15 : List ℕ :=
  [0x1004c008c043000e0023008300030c0e80c0c004c080c003008c0238010c103,
   0x4103a69a008da680430a0d9801369a008c04366802369a010c0830c0c103a,
   0x4403000da66801380236a642835004d0c0c103a80135008d0a0d40434303,
   0x15040e140da180da84038010c023020c2038083890300130083000e00430103,
   0x58403945034603684038023004d4603684039985036180da840380435020e,
   0x65100e5100e004d4403946035100c4038023010d4403946036100e008d4603,
   0x54023010d40235010c083180c2038043994083802366004d98023010c203,
   0x1140d40135008c0235010c603080e5280d4a03008d46035180c043140d4013,
   0x6004d41039410380839410399810380838023120c0435280d4a03004d4023,
   0x184838000c004e010c08366008e66010e120d94103804394103941038043,
   0x15060c223940239404382438103801366090e69a0a0e040e0023020e8083,
   0x40839402366010c1038303020e0a0d98283660a0c043a65090e040e64183,
   0x4023020c003941836140d470341836140c043940439408383035004d4023,
   0x19404384438203801369a110e694103a120e080e0023040e81038010c903,
   0x101038043140d9850366140c083a5108e5110e080e660c0d90c0c42394023,
   0x1040d440366100c203100c0839a682039a941035040c013a820381038603,
   0x666008d98043080e180c103942035080c1035100d4403080c4035080d4203,
   0x166008d98043040e280c08380235020e5040e180d40135100d4403008c103,
   0x54803008c0835008d4043040ce035100d4403008d9840366100c043040c303,
   0x10c0d41038a03020e5010d4083380d40830c0d40838a035200d4803004d4803,
   0x1010e941035008d4043040c083a040e008c90350c0d8a035020d380d4103,
   0x1020e004d9180d98603040e66180d98603040e008c50369a040e5020d4083,
   0x166180c083850369a020e240c0135280d43034a03020e50c0d8a0350c0d8a03,
   0x15280d4a03010e5180d4603020e140d9808389035280d43034a03010e64603,
   0x1004e000c0138023660a0d4043848366004d980230a0d9980838023120c043,
   0x1a5090e5120e000da6a000c043a108e020301038140c004e040e00838883,
   0x40435800358003020c48354403000d5100c003010d40035000c0830a0c223,
   0x1080e120da682035004e998023a080c10385035100d4803000d44035200c003,
   0x42035108d4443040d42430c0d44435120c203080c08399810360c0d98203,
   0x1004e040d4203a5080e802394083aa004300138203180c083848350c0d4203,
   0x1100d982039984038403008d98203998403840365120e080e69a100e100c023,
   0x1004e040da66004e080c60365100e100d4203944038403004e5080e66100e,
   0x140135008ce035008c303040d46036080ca03010e5100e5100d41035080c403,
   0x14e0350c0c2835004d380d40230c0c1035180d8203280d45036380d43030a0d,
   0x54203180c08384835040e5140d4503010d40135008c083040e020e220d4503,
   0x6000d982435010e110e5040d280d41035080ca03010e5040d4203180d4103,
   0x4083848366020e220d4a035280c043946035180c083848366020e220c013,
   0x1120d98043220c023010c0039982435010e110e5280d4a03010e5180d4603,
   0x59120d888366120d40438883004d9801366008c48366008c88366008d98043,
   0x194183a010c183a02838000c0138043020c2035090d84435090d4023110c023,
   0x1004da50c0e8083660c0e9a68303a020c0230c0e8140c004e000da680236,
   0x5a6a010c503008c083000e69a0a0e69a010da5120d140d45034603080e8043,
   0x590a0d980134283010d9850369a140c01369a004da68023140da50c0e8023,
   0x19424399848366120c013800366090e69a120da5040e8483004e000c0138023,
   0x40138023010d42435090c0235120d4483004d448366008d120c023010c003,
   0x16120d90a0da120c01380035050d824399828368483660a0da120c0138003,
   0x1448350a0d120c01350a0d120d42835010c483008c043000e5050d090e64283,
   0x1090d110c01380035088e5090d84435090d8443004e000c01380135008d4283,
   0x1a060d940038043580039980038083000ea040d40135008c00399424344435,
   0x54103000e66000d98003004e020c083000ea0023080c0035000d060e94003,
   0x1004d9802365000d4003004e010c04354083000e66000d98003004e010d4083,
   0x1100c0035010d4083000c303a5000e5000e010d980039980038083000e8303,
   0x1a060d4003a81035000d40030c0e95020c003a0c0d40235010c2035010d4083,
   0x1a0a0da9aa060e8004c0a0c04300038010c000e004e020c008c203000c01369,
   0x666040e280d9460380839a681038a03008c083000c0138083000e5060e9a,
   0x4083000d98503998503804366280d48835220c0439980838a03004d98083,
   0x4043000e5140e64503804366280d98a03004d98a035020e66040e280c023,
   0x1280d40234a03008c1035280d9280c0235004d280d9802366010ca03010c103,
   0x1008c043000c01380435140d4503020d45035140c083008d4a035280c0135,
   0x1008c003940235004d45035140c023010c0035008d45035140c0135140d4503,
   0x1020e0023010c003a000e001380830c0c0135008d430350c0c043000e940135,
   0x6010d982039a0c0e00038010c023140e0403020e01030043060380130083,
   0x6008c01350c0e5180e000e66080e683039a66010e8403998043a86038003,
   0x19a8503800369a080e6a0a0e69a8003a8080e0023a020380a0e004c000c443,
   0x150a0e5140e000d942838013645039985038023000c443998283994a038403,
   0x598023000c44394283945038003650a0e004d45039985038023000c4438023,
   0x669a080e080c083180e66004d98023140e5000e5000e008e840366000d4013,
   0x1040e040d44035100c083944035100c1038103010d981039982038203668103,
   0x408366010d9a020c20369a020da68103080c103180c083804365100d4403,
   0x18043080d9804366020c203020c60366008d98043040d9804365100e020c103,
   0x542035080c083180c08399801366008c10366008d98043040c04366008d9,
   0x6120e0023010c08380135040d4103008d42035080c043180d41035040c043,
   0x18013aa8043668003668003080eaa8020c2038603020da6a008da9aa010c103,
   0x1802366100e69a100e010c1039aa668003668003040e69a000da6a000c103,
   0x401366140d984039a140c023040e69a80236a6a8043080e180d98403998403,
   0x166040c013a820382038603020d980839a6810381038483801366120d98483,
   0x1668103820386035100d98403020e66100d98403040e040e69a81039a998103,
   0x166040e120e5100d4403010d4083120d44035100c08366040c503040e66020e,
   0x1020d41038483020e008d44835140c103998203860366040e66080e180c083,
   0x1020e66180d98603010d84435040e5080e180d410399808366040c2038603,
   0x1020d4083120e008c043020e66180d98603010d844366180d98603020d8483,
   0x1010c043802365020e008d44839448380135020d120e5010d180d40834603,
   0x18003a66004d9801366008c023000e940135008c04399802366004d98023,
   0x43035000e5000e080d4003940038403000da58003a000c303004e010d94303,
   0x18083000e004e020c303598403000d6000c30399820365000e100c003668003,
   0x540030c0d5100c00354083000c303004e010d4003a5010d4083000e5010d9,
   0x6020c023080c00366008d98043060da66004e010e040d40035000c30394003,
   0x1010da65000e004e020c303004da65000e004e020d4003a66000e6680038013,
   0x1010c18366010e040d98043666004e020c30350c0e5000d0c0d40034303004e,
   0x6000e699801380038203040c00380438023080c003008c043040e008d40235,
   0x19400396000e040d6000e66000e040c08366000e66000e080d94c035300c013,
   0x4003804399810366040c0835000e5000e080d400395100c0038203040c003,
   0x1000c303008e54103000e5020d4103000e010e0c0c01354103000e5020d4103,
   0x1080c00366060d4023a040d430350c0c02399804383035000d40030c0d40035,
   0x1004e040c023080c003004d981836810369a0c0da68303004da5020e8023,
   0x54083004e040c303004d99808366020c013810366010e66020d940038083,
   0x598103008c203000d4043418366020e040d9808366040c30366020d94083,
   0x1040c003050c0235060d408381035020d41030c0d980835040c303004d98103,
   0x1050d40c36020d9060d9060c01366008c103000d9808366004d940438023,
   0x40135020d4083008c103000d980835020d4083004d41035040c023040c003,
   0x1080c0035060d81035004d98023080c003008c023040e5030d80835060d4183,
   0x141035004d4023080c0035040d40135008c203000c0135060d81035004d4023,
   0x154103000d4003050d5004d4023040c0035000c143004d]

private def cw_16 : List ℕ :=
  [0x6040c00369a8013a01038000e00830003008c303010e0303020300030083,
   0x1840366008e69a010e100c013800394013a66004d98023008e80238080e0003,
   0x165080d4203004e000e5040e5080d98203004e000e020d98203998023998043,
   0x1002302030243004380c0c040c0130083008c1030a0e000380830403000c013,
   0x1a000e8008c203a0203080c103080c08381036a5000e998003a004e0c0e0083,
   0x15000e8023a040c203668103a5000ea810366000e942039984038003a004da6,
   0x540135008c103a66008e8103040c08366020e9a808366004d98023040e9a,
   0x1020c10369a020da5008e8103040c0830a0da68043694023a020c10369a8083,
   0x1040c04369a010da68083080da68083694023a040c203020c20366804369a,
   0x1020c10369a020da68103040c0838083830366008d98043040d9a010da68083,
   0x598103040c083080c04399802366010c10366010d98083040c04399804369a,
   0x1080d4043090d40235010c0835010d4083020c04366010d98083040d98083,
   0x1668203080c203010c103810380835008d40235010c1035010d4083040c043,
   0x40430c0d9808366040c10366040d98203080c20366020d98103040d98103,
   0x166010d98083020d9808366040c103080c0235020d4103040d408366040c103,
   0x15040c1035020d98103040c043040e0c0d40435020c0835020d98103040c203,
   0x15040c2035020d40835040c103080c023020e5020d40435020c083008d4083,
   0x1008c043004d983035020e040e5010d4083080d40435020c203004d0a0d4083,
   0x59a080d43039a080c04369a020c28350c0e6820350c0e68203020c0838083,
   0x59820366080c02366010c24366080d98203010c04399804369a020c0838283,
   0x1010e020c0135010e5020e0a0d42035080c02342835080d4203010c0838083,
   0x580838043810350a0d80839982836020e010d982836020d982835090d4203,
   0x1a8010c023804380238040c0a0e0003004e120d940438023944836020e64483,
   0x1140c004e000d4223998243804399802366008c0139a9a804350a0d4283004e,
   0x166120d98483008c0839a680136a6a008c0236a6aa008c010c08380438080c,
   0x15008e040d4023940835020c0438103008c083008c1030a0e6444366110c013,
   0x15020c0135020d98083008c043004d4103998103808366040d9a040c0136,
   0x15180c103008c083008c203120c0138003998023998043810366010d4083,
   0x15020d4083004d40835020c023010c01366020d41035040c0135040d4503,
   0x1004d4023020c023080c48366008e66010e080d980439980838203140d98043,
   0x1040c24399980438203666020e080c5035010d40135008c043004d980835,
   0x4010c02301038004c080c503001380038083080d981035040c2835004d4023,
   0x5980439450399140e020e020c043040e820369a80136a6aa008c0436aa0023,
   0x40135010d4043008c083a66010d40239980438043008d980239980438083,
   0x169a040d940835020c01380135040e5040d4103004e008c1030a0e5008d4023,
   0x1140d401366008c203120d9820366080c50366004d98023080c483004e000e,
   0x1941035040c28366040d41030a0c0138003804350a0d4103090e66080d98203,
   0x1000d4143941035040c28366040d40135008c1030a0c0138003004e090d4143,
   0x1280c01380038103100c00365090d4243004e000e65040d0a0d41034283004e,
   0x15080c023100ca0365040e100d41035040c01366080d40135008c203008c403,
   0x49035280d4403240c0138003942035080c5039984035040d4103004d4203,
   0x5945035140c0138003004e120d945035140c013800380835120e5280d4403,
   0x1000e010d980039945035140c01380038083080d980039945035140c0138003,
   0x1020c403000d980435000e580038083000c3035800396000d6000c013824366,
   0x59088d802366010c24366010c20366110d804365000e020c4835000e5000e]

private def cw_17 : List ℕ :=
  [0x400399804366020c00366010d400396000e020c003004e010e001300030083, 0x15008d4043]

private def cw_18 : List ℕ :=
  [0x180839402399804380838023010c083a00038303000c0138083818301030003,
   0x1001300830603040e004e000e040d940435020c083802366020e66020e004d9,
   0x1a6a040c603010e50a0d4503000d428364503000c043aa8040c180c020e040e,
   0x1010300838004ea040e020e0203080e0083180da6808369a040c60369a80836,
   0x1aa6aaa004c000c080c040e0023004e080e040e020e040da6a040e6a9aa0003,
   0x5a68003080c1039a6a000da6a000c2036a6a80036a6aa000c203040e008d,
   0x1940035000c2035800358003080c1038203004e66000d9a000c203668003,
   0x181039a69a004e080e5040d4103020e5080d4203040e080d41035040c083,
   0x6aa010c040e040c503010d9808399808380439982039940235008c0138203,
   0x1000d98203a6a0c0da6a100e8180c003020e50a0e68203a0303000300838013,
   0x1aa0603020c1038103040da6802369a8043020e6a9a6830366100e9a8603,
   0x5a68603008da6860369a180c043020e69a86036a6a8603010da9aa180d4013,
   0x54103942038603008d41039420386035040e5080e180c043020e020d98603,
   0x410366010e66020e040c5036460366180c01366180d98603008c043998603,
   0x65008e5180d4603010e020d46035180c0439410346035040d180c0838103,
   0x19a8083080da9a80836a5004d4023040ea8103080c103080e010c103180c103,
   0x166020c203040c203998023668043040da6804369a020c103020da680436,
   0x19810366040c083080e008d41035008d4043040c08366008d98043080d98043,
   0x1040c083040e008c0835020d4083010d41035040c083080e5020d4083010d,
   0x180135020d4083010d41035040c083040e5020d4083010d41035020d4103,
   0x542035080c103080c2038083180d40235010c103940235020d4083010c103,
   0x15020c103140c0435008d4043040d40435020c203080e5010d4083040d4083,
   0x4303020e940835040c1035040c5035008d4043020d40435020c103040d4043,
   0x15140c0839402345035010d140c08380138003940235010c3035010d4083,
   0x18003810366000e0c0c00366000e666004e000e020d99801380038183694503,
   0x10c0d40436050d980835000e0a0c003940039400380835000e060d9800399,
   0x1a0043004e180c004c010e00238140c180c004e000e0103000c023008c083,
   0x166100e68483010e008c0039982039a090da682039a8243008e000380138103,
   0x18003a5008e6424364243008e004d40235010c4835010d4083120c043998483,
   0x1940435020c28399840369a100c08369a040c50380038023008c103a010d9,
   0x180135004d98023000e65140e000e004d980235140e5020d4103140e010c003,
   0x10a0e140c023990c0d40134303020d98083090ea108d98103a58003a66000e,
   0x666008e0a0d9404380238303942439428385035020d4083090e5040d4103,
   0x6040c003650c0d4303004e000e5060e660c0da68303004e000e020d98013,
   0x4003004d6000e66000e020d946035180c013800394303946035180c0138003,
   0x598083000e004d9808365000e040c0035000e5000e020d980039980038103,
   0x58303000d40836060d9810360c0c003008c183010d404366020c003998043,
   0x580836120d981036140c203000d408366040c0030c0c0135020d060d4103,
   0x184835040d8503080c0035020d4103000c3035010d82435020d8283040d4283,
   0x154203000d40030c0d50a0c003060d404342435020d0a0c1035020d]

private def cw_19 : List ℕ :=
  [0x6060c14301038004c040c0a0c010c000c50300230043044300038020e0023,
   0x1000da9a5050d8043a004e0a0d4043a94013a69a008e80038010e0083a0013,
   0x10a038140c008c04308830c03040e8040c004c080c120c008c04308230c03,
   0x1a0143a260c180c120c0438100c110c208c000c0a0e0c83008308830e030b03,
   0x694603946038083a000c483a06038120c4030013850369a000da6a000c143a,
   0x11c0d980039980038013a82435008e5010e180e66010e66020e300e000d4043,
   0x401366000d98003008c283008ea0283100e060da68443694003a0a0c3036a,
   0x6010c0239a9aa000e00430023001380138303050d98003428366000d98003,
   0x166008c013a66000e66800369a000c01380436680039a6a000da6a000c013,
   0x15004e5008e110e5008e50a0d4283008d428350a0c023004e004e180d98023,
   0x16890368d0369a140c443200da3c0da6a0c0d4003a9a9aa000ea0c0c0138b03,
   0x12a0d40134503300d444384835090e1a0d9860368283088da68243320d98503,
   0x142439a050da68283080c18369a040da6a040c0138703a120d48235110c2836,
   0x598203080e0c0d98103a1c0c60366020d98083088da6810369a040c443100d,
   0x15088d41034443100c01385035048e898366020d98103100d982030a0d98103,
   0x546835090c403050d40835020c0138b035048d4243100e060d42235110c403,
   0x18180c300e0a03020e08030883000e8040e280e0503004d4c835108c8034f03,
   0x694003940038c03a5100d4803000ea300e8003048380130283110c010c280e,
   0x16000c283220e69a000e69a800380138283694c03a000da6a000c4839a68603,
   0x19980038023a020c1039a68003a8020e140e8a0366000d98003090d980036,
   0x1943039430350c0c013844350c0e804366004e66008d98023004e120d98003,
   0x65180e120d40435020c103a180d40435020c10399804366020c10380138c03,
   0x546039a140d430346039a140c043944834603998603808384036a110d4083,
   0x540430a0d410366040c04366080d98203020c40366020c503000e81038b03,
   0x69941038003a040ce035090d4483000e940835020c0235040d4103010c203,
   0x1a140e0603004e140d40035000c2839a320d4003a020d5220c003a888358003,
   0x5a140e694003a080e180d40035000c3039444364883000e810365010e000e,
   0x60003a0103180e8008c043300d40836220d4103380d8b035040e280e668103,
   0x141035080ce038003a020da5090e80839aa0a0d9a000ea8020e090c0c0e0083,
   0x168083694003a040c603a004d9800366000c4839941038003a0a0d408347039,
   0x1a660c0e69a0c0e004e120da9a8303a0483010c8435020d4103180e998283,
   0x580836120d9810360c0c3035040e1c0d90c0d81038603004e120c02364303,
   0x15380d0c0d2a0d8b036280e5020d120d410343030c0d87035040e180d4183,
   0x68040c080c120c01352c0d8a039430347036180d430347036180c0138483,
   0x104430043a0503a84030003010e018300838a0308830503004c210c300c103,
   0x1000d982836180e6a848394603998c038003660c0e69a180e000c143a0183,
   0x42436a66300ea80036aa00030a0c90380a0c0c0c210c010e8280e09038803,
   0x198403600da480c00366040d98203180da140da6820369a100cc036a280c003,
   0x6100d9850366004e300da84836a66020ea140c903941034c036890366080d,
   0x5a6808369a040c403000c083a020e2c0d46036090d98283120e5140e68483,
   0x1080c003020e060d9802366010c20366010d9a020c403000d9804366020c203,
   0x1000c083a020ce035080d4403000d42035100c003010e5040d4203000d41035,
   0x1000d5200c003010ea210d6000d6000c04396000d6000c083818366800369a,
   0x5260d40434583090d404380c368c435000d4003010d4083260e804354803,
   0x1004d9a000da68003020d9a000da68003040c3038040e8008c503140d4023,
   0x15220c0035120d9240c003020e808365010e000d940838003020ea120e0603,
   0x6180d40035000c0435000d4003020c28354483000d5140c003020e060d4443,
   0x54083380d8b035020e280d98083a220d418368083684839983035040e8103,
   0x582436804366060da020c603a004d42839a020ea00230a0cc035010d8843,
   0x190c0e9983039a68303801384836a80a0c143208d40435020c603a5110d80c3,
   0x1943038023120c4835160d85039983035020d0a0e5040e0c0c0138283050d,
   0x1080c203120d4b036280d4303884350c0d1c0d860350c0d1c0d8603004d4303,
   0x6945035140c883a000e8083048304238008c010c140e0303010c120c080e8,
   0x1088e8040c0c0e008c010e0c0d9800399a000e060da5120e8003a0a0d4443,
   0x1a040c2239982239a68443800366004e9aa004da998083aa008e8008c003,
   0x58103a5000e94003a0c0d6000e8103a010c043140e69a040da8303694003,
   0x15020c4239418360a0d8083684838023008d4103a660c0d8103a008d98303,
   0x1020e020c483a040d408344835020c413940836120e004d42836020d8483,
   0x59804365040e020c083140e010d98023668043010e69a80436a5000ea8083,
   0x54603008c0235008d98043010c50399860366180c02366180d98603010c043,
   0x198183010c44366004d98023010d9802365020e010c083120c103a5004d4603,
   0x6660c0d4003a040e020c0838023020cc03a080c20366060d98183008d9060d,
   0x165040e010d4103941038083020e50c0d8103943036040e010d430368103,
   0x4103004e180c083220d9802366010c0439980235040e5040e010c0438013,
   0x4083004e180d9a010da68083020e69a020da6a040c10369a80836a6a8103,
   0x18103040c023180c603010d9802366010c04399804366020c08366010d98083,
   0x1020c90366010d98083020d9804366020c083004d9808366040c10366020d9,
   0x15010d4083020d40435020c083008c603180d9802366010c04366010d98083,
   0x4083300c203a5004d4023008d4043240d40235010c0435008d4043010c013,
   0x14603008d9860366180c043020c88366004d98023008d9802365020e010c043,
   0x1300d490346035240d180c0135240d4603180d49035180c603008c043646036,
   0x150c0c2835140d43030a0c043210d9801366008c50366008d98043140c043,
   0x4043210d401366008c043300e81035140d43030a0d450350c0c283008d4503,
   0x1004d208d4023300d40235010c8435010cc03040e945035140c0235140d4503,
   0x6668023804394103a66040e80238020c004e080e8080c008c203010c6035,
   0x65000e8083a80435000d0a0e5000e8083a8010c0138103a0103004d98013,
   0x599804366010c0138103a5004e5008e010ea040da50c0e802394083a94283,
   0x19802380138083a008300230103090c023104da6810350a0d8203a6a080c203,
   0x10a0e660c0d9802399804366010c0138303004e040e8040c008c10369980239,
   0x1090d98083a50a0ea020d9824399828369980138283004e020e8020c01366,
   0x1a040c043040c243008da6808369a8103040da6a020d41836040e9aa040c103,
   0x40435008d98043020c083a66008d9a010c08366804369a020c103040e8303,
   0x402350a0d4303040e998303a040d9828366004d980230c0c103a5004d4023,
   0x1040e9984836180e8103008c103694283a020d424350a0c083a660a0e8083,
   0x169a020da5110d180e8083004da5120d180e81035110d180d401344834603, 0x59a020da68103040d9a020da68103040c243]

private def cw_20 : List ℕ :=
  [0x18103040c083020c203a0083080c203120e00038020c0038004c020c6030303,
   0x14203804366080e66080e020c10366080e66080e020d9820394023940438203,
   0x404366008d942038043040d94203804366080e66080e020c103010d42039,
   0x1020d9802366010c083008d9802366010c08366010d4103941038083020c043,
   0x666080e020d982039a682038103040c043080c0138203804366004d98023,
   0x6010d41039981038083020c0235080e5080e020d42039982038103040d4203,
   0x59420380835080e5080e040c103010c20366010d941038083020d410394103,
   0x15020c023040e66010d98083020d9804366020c083008d9808366040c103,
   0x180235040e94103a010c1035040e5080d4203004e080e5010d4043004d4083,
   0x1a68023040d9820399820380235180e941034603a010c203080d98103998103,
   0x199a040da68203080da6810369a8203080c013800380435040e66040e004d,
   0x1010d42439420344835040d4203080d4203120c01380039408366040c103,
   0x4103a008d980239980438103a0023004e8000c60301030503000c008c303,
   0x1020d4903a5004d240e8083008c203a00438403004e000d4103a66004d98023,
   0x15040e99801366008c103a008e5204e64823804369a010c01366208e66210e,
   0x169a8203004e000e0a0d99802382039a680239a5080d4203010e80438403,
   0x1004e000d4013a69a008e6a5010ea008e004e000c303020d981039a68203,
   0x1004d4103942035080c01380036994023801380030c0d4103998203668203,
   0x15020c0835020d4103040c503008c043a02030503001380038020c000c603,
   0x1000da6810369a040c283945035020d140c0135010d4083020d4103140d4043,
   0x10083044300438280c0430c030d03008e01038280c000c240c08308830403,
   0x4004c000e8d0306030a830b03048305030c030d0309030703028304030023,
   0x1080d98203140d46039a100da68403280c003220e5088e68303998083aa8203,
   0x1080c5035520d930366580c40365220e100ca03000d98203668403000cd0366,
   0x19a8003a86038100c008c040c110c010c004c120ca035290d260d92c0c20366,
   0x54003104ea668003a6a5120ea000e8013848369a000da6a000c013a85036,
   0x5a9a8503020c083a8180e0403000e8023a140c0a0c008c020c010e110d4003,
   0x14003a008e1c0d420366100c003a660c0e6a820369a140da68503010da68503,
   0x4300c340c240c1c0c100c043020c023944839448380139a5000e8023868369,
   0x1a5208e68883a000e5100e66004e108e6a8443a00038023860304830b030503,
   0x402369a85036a180daa100daa6aa850306030403010c00380238d0364443,
   0x5984436140da180da100c023000e660a0da0c0da080da682836a0c0da8203,
   0x1340c0139428343036080d4223428360c0da080c013644436140d860368403,
   0x144834503210d98883100d45036180d8403280c0035080d450346036100c003,
   0x16100ca03000d42035100c003340d44235110c20350c0d8203140d44836140d,
   0x154803000ea69a000ea380c280e100d42035080c5035210d4883100d4603,
   0x6120da66004e0c0cb03685036a300da8d0369a180da68013850389036a8703,
   0x6010e8d0369a000e6a6a000e010e8e030a030503100c02364d036180d98013,
   0x55200c0035000c9035100d4803000d5200c003240c023a69a000e69a8003,
   0x6a180d98043a870365000e010e99a000e69a800380838004e0c0e140c283,
   0x1a87035008e61c0e5010e66010e004e0a0d98043a0c0d9804365000e010c013,
   0x16a300da8d035008e5010e180d404394043801384835010e8503240d4023,
   0x1180d980138443699801382832a0da66004e0a0cb0369a1c0c48369a1c0c503,
   0x16860368703660c0e140c28369a340da380da8a036a6a8603140c40364d036,
   0x591c0c48364703140da300da340d46036120d8503240da1c0d9828368303,
   0x19a000e69a000e008e870305038043020c4235180d8443642832a0d90a0cb03,
   0x10a0da61a0d87036a140da94043a83030a0c0236987036a140e65000e004e9,
   0x40039aa8180c100c000e010ea280e100c023020d91a0d1c0da140da68303,
   0x166008e9400396000e010e8e0366110da180da840369a220da8c036a8803,
   0x18483699801383032c0da140da8c036a340d9860366004e140e240da8703,
   0x1140da300da340d46036140e240da1c0da6380da8a03840364d036180d98013,
   0x4283698d036380da8a036a5020ea180c503100c0135180d848350c0cb036,
   0x5a300da340d46036120d8503240da1c0d9828360c0da180da1c0d983038503,
   0x5a280da68603140c4035180d844350a0ca8350a0cb0364703120d91c0c503,
   0x16300d8d035120d140c90361c0d428343036180d87036140c28364d034e03,
   0x18283018302030003aa8020c0c0c040c0a0c010e008c083340d4b0344834503,
   0x42239a68103a0c0d980a39428394183814380036a5000d060eaa000c123aaa,
   0x19848368403000e8004ea040e040daa8040c283010e66020d98083084d98083,
   0x169a810381036a6a81030a0da9a80836a66004ea040c3036a99090da080d,
   0x16a66004ea020e040daa69a8003aaa040c243008e004da6808369a040c303,
   0x1008e6680436680830c0da6808381036a6a8103090da6a010da6a020c303,
   0x16010d0c0d98083810369a040c24366010d980830c0d98083810369a040c243,
   0x5aa54803000e944035200c003a004ea040e040daa8040c483010e020cc036,
   0x1a6808369a040c50369a810381036a6a8103120da9a80836a66004ea040c503,
   0x166020e040da68103110d9804366020c503668083810369a8103110c0239,
   0x1aa69a8003a6aa8000e8013a8203100c103010c0138a03010d980435020c503,
   0x5985036180e66140d860380836a6a040c40369a180e5004e66008e180e040d,
   0x5a68103100d9860399860381036a6a080c403040da680839a6a040e040c443,
   0x6020da68103100d9180e66180e040da6a080c403040c04366450346038083,
   0x199808366040c40366040da68203100c10366020e6681038103110d94603,
   0x14e036280c103100c0835140e64603820351c0d140e66180e080c083090c023,
   0x1020d46035180c103140c4035340d240d1c0d4d0349034703020d4e036280d,
   0x4243090d490347035240d1c0c0435140d4503020c2835380d280d4e034a03,
   0x15010d0a0d45035140c0838083108d982035140e646038203020d943038083,
   0x54a03020d140c4035240d1c0d49034703020d4a035380d280c103100c083,
   0x669a040e040da680839a5040e81038103010c023120ca035010d0a0d4a03,
   0x59a040c403040c023004d98083998103810366020e6681038103010d98083,
   0x440366020d98103100c10366010e66020e040c42366010d98083100d98083,
   0x1100c10366040c4235010d98083100d9808366040c403040c02366010d98083,
   0x545035140c0838083650c0e020c243008e110d40435020c4035020d98103,
   0x540435020c403020d9820366080c083088c013942836020d98083090d4283,
   0x1100c08350a0d8083104d9820366080c08366020c223088d42835140c403,
   0x1040e0603020e010e040e0603000300130503120d42835140c4035010d4083,
   0x60303010c0236a6a120e51c0d44034e03000d42035100c003140ea80830043,
   0x1468366100d8d03000d420366100c003140d420366100c003120c023a0703,
   0x1a0283830351a0d44034d03000d42035100c003140d42035100c003120d4203,
   0x40435004e94023a1c0d4023a110e66000d6000c30366000d980030c0c023,
   0x1080daa8010c008c080c0138603661c0d84439a68283830369a1c0e6a8303,
   0x59a010d44439a010c023040e69a80436a66008ea8043008da9aa80830043,
   0x166080c083080c0138603020e660c0d98303008d9830351c0e68303008c013,
   0x15010d4083040c2839404366080d98203020c20366040d98103010d98203,
   0x15004d4023040d090e5008d4043080d40235010c203004e180d40235010c103,
   0x43038000c90366180d98603010e66180d4083941035040c0138603010e008e,
   0x1010e008c0135020e642836020e010d90a0d80839982835040e020e010c023,
   0x1a0083080c040ca03020e010e0403008d403000d9404380235010e5110d4503,
   0x16800369a000c0839a6a000da9a8003020e004eaa010da6800369a000c103aa,
   0x4023a240d98023a300e0803010d98903a5080ea300e08030083040c0836a9a,
   0x410369a240da300e6aa200d40135008c883a5040d4103004d41035040c023,
   0x66a880369a300da890399800366000c10399800366000c1038023aa200c043,
   0x488366240d8c036220e6a200d989036300da220e6a8803008d98c0368903,
   0x1a010d98043a9a6848369a0c0c303a0043000301038004e0083a8083040c083,
   0x42036a6a80436a9aa8083080c083280da9a80236a5010ea010c1036a66010e,
   0x65180e880350c0d240d4603300e5180e8803010c103010da6a008da9a8043,
   0x1a200d4c036220e5180e8803008c1035300e688035300e5140e8803008d4c03,
   0x1080d9982038203020ca03020e5210e688035300d210e68803004d4c0348839,
   0x15040c8035040d4203200c1035020d4103200d410366080c803040c04366,
   0x15020d4103200c103008d9820366080c043280d9810366040c043220d4083,
   0x1080c403080c203300c103808384035200d40835040c803040d40435020c803,
   0x548035200c103080c103040d44035100c1035100d42035080c1035100d4403,
   0x542035080c0835080d4203040c103240d42035080c0835080d48035200c083,
   0x1942035080c0435080d4203020c0835100d4403020d44035100c103040cc03,
   0x18043940235010c0434c035020c9035010d4083020d40835040c103300c103,
   0x1100e080cc03020e080c503004d48835280c08394a035020c8835280c083,
   0x420381035020d4083008d41035040c043100e5040d4103010d42035080c083,
   0x19985035080e040d4403944038203300d42039420385035008d44035100c043,
   0x16020d98103300d4103380d984836020d98103300d9801366008c103380c043,
   0x15300d4023240d4035180d280d9a035300d403020d98103600c043820364483,
   0x1280d220d680d4903500d4a035a035300d403020d98103600d4a036220d9a03,
   0x1010d4083600d4083680d54035240d640d500c04366020d8035020da03008e5,
   0x15040cc034e03010e5040d4203300d45035040c1035080cc03020e080c5035,
   0x5600d680c023940835040d8035020d4103600c04382035020d300d380d4083,
   0x1140c0830483080d9810366040c28399802399804382038a035600d680d4043,
   0x18010c60300138003140d46035180c043a66180d98603020e81038180c000c,
   0x1080d9802366010c203008d9802366010c20366804369a020c203010c103,
   0x15004d4023080c6035140d81035004d4023080c603010c08380235004d4023,
   0x14603004d46035180c023020e5040d180d45036040d4203180c0235140d8103,
   0x1004da684035020e998103a100c023300c00366004d9408380230c0e5180d,
   0x6110d9810366040c283998203860369a080da68203140da6820369a080c503,
   0x69980239408394083802380138003120c04366020e66810369a040c0138003,
   0x4283090d408394103850366040d98103004d98203668203008ca03000d4013,
   0x18023a5020e5020e010e66020e5040e50c0d4103040e020e010e004e000c023,
   0x1040d9a040c01366820369a080c023180c003004da66008e66008e004e000d9,
   0x65040e0c0d9810366040c01366080d98203008c603000d408394103830366,
   0x40135080d4203008ca03000d41839402343035008d0c0c0138003120d4083,
   0x1080c403220c043008e8020e100c004e000e040c003180d9850350a0d4283,
   0x1a82036a66004ea080c103080c40369a020da9a8103040da9a81036a9aa8203,
   0x1300da6a040da6a080cc03020c103694a03a040d4a03a5280e8103020da9,
   0x1080c403220da6808369a040cc0369a020da68103300c04369a040da68203,
   0x1a040c04369a080da6a080c083080c40369a010da68083040da6808369a8103,
   0x59a040cc03008da6810369a080cc0369a040da68203300c043040da6810369,
   0x198043668083040da6808369a040c203100c883010d9808366040cc03668083,
   0x19a040d9a080cc03010c10366810369a040c04369a080da68203020c203100d,
   0x18083080c403220d9808366040cc0366020d98103300c02366040d98203300d,
   0x1040d9810366040c02366080d9a080c043080c40366008d98043040d9804366,
   0x598103300d9808366040cc03004d9810366080cc0366040d98203300c023,
   0x15040d4103010c2035020d4083010d41035040c083080c043008e8043998083,
   0x541035040c023080d40835020c0235040d4103010c203010d40835020c023,
   0x16020e100ca03004e000e66008e66010e080e5008d4023004e940835020c013,
   0x194103942035080c013800380835080d140e66100d98403280d998043840366,
   0x1280c103010c023100e81038403004e000e240c403000d945035140c0138003,
   0x1008c01364a0366280c10366280d98a03040c04366280d98a03040d98a0369a,
   0x59a040cc03008d9240d98903020da68103300d9890366240c08369a040cc03,
   0x54023100d40235010c403240e949035240c08366040cc035240d9240c083,
   0x18003280c103666020e080e69a020e69a040e100d4883a5080e808394013,
   0x59800366000c04399800366000c0838083aa0403240c043a010300238013,
   0x1000d48035440d9003000c083808399a000da68003020e88838240e02038403,
   0x1300d48035400c0035200d5003000c04366000d98003020c8835200d5003,
   0x16000d98003040e040d98003668003020e69a000da68003040e040c013a8203,
   0x166008c88399810365040e040c0238903810366020ea66000d98003020e6,
   0x184036a94043940838083aa100c90366210e68883948836020d48836020c013,
   0x4c0366210e68903940835020c01366008c88399810366040c0238a038203,
   0x54c035300c04366020c403020c043a040c023998883998903810369a8203,
   0x1004d98023100d4c035300c02366010c403020d4c035300c02366010c403,
   0x1000d9808366020c013a6940835020c023a040d40435010c023a5300d4c03,
   0x180839981038403004d9810399a080e200da681039a5020e82038803008d803,
   0x541035040c043300c0138003280d982039984038c0366020e66040e100d9,
   0x4023600c0035004d180e5020d4083008d41035040c043300d40835020c023,
   0x188835140e5100e300d984035100ca0366100d98403280c01366200d98803,
   0x54403008d403000da65008e004e000c903020d41039420366080c0138003,
   0x199801380036940439404380138003008c503120d98a035080d4203004d4403,
   0x544035100c023300c00366180d42035080c0135100d4403008cc03000c0136,
   0x1004d44035100c023500c00365180d4603004e000c90366180d42035080c013,
   0x5a66004e000c503020d4103942035080c01380038483080d98a035140d4503,
   0x1000d946035180c0138003140d986035080d4203004d44035100c023300c003,
   0x15140d40135008ca03000d98003120c04366000e110d9180d40135008cc03,
   0x448350c0d40134603000d43035004d180c003004d9800366000c0230a0c243,
   0x158003180d9800366000c603020d980038483000c3035140d4a03000d98003,
   0x1000e580038083000c6035000d40030c0d40035000c303010d4003824358003,
   0x540035000ca035300d5803000d6000ca03020d6000e220c403000d980435,
   0x54003240c0435000d4003140d40035000c503020c4835000e5000e120c843,
   0x15000d4003140c0435000e110c2035000d4003240d40135008c503110d4003,
   0x54283088d40034483008d42835000d0a0c043090d98243108d40035000c503, 0x54483]

private def cw_21 : List ℕ :=
  [0x1a02030083010e080e008c103080c2038000c004e040c503000c01380838303,
   0x1a580039980038083a080c08366000e66800380136680039a6a000e008c043,
   0x4023820399810366040c04366040d9a040c043008e5008e94043a080d98043,
   0x165010e080c20380836682039a5010e820380135010d4043004e5020d4083,
   0x198103998103801366040e65010e040e008c083040d9810366080c203998103,
   0x4100c020e84038004c080c403010c403008c203000e65020d4103040e010d,
   0x6040d9a040da68203080da6810369a080c203010e96000d6000c103aa0203,
   0x1080d98203020c0239a6840369a100c10369a84036a6a100c103010e100c403,
   0x54203020d44035100c2035100d4403080c083008e080d9820366080c08366,
   0x10083010e100e008c203100da68203694083a100c403940435010c01394203,
   0x54203944038003040e5080e5100e000d42039984038003040e008c043a0403,
   0x1a100c08366000d98003040e65100e000d944038003040e004d944038003,
   0x1010c02394023a66010e840366010e96000d6000c20399800366000c2038083,
   0x54043004e5020d44035100c083008e100e66080d98203010d9a080da68203,
   0x440399402382035008e5010e100c403810369a100e694043a100e004d4043,
   0x666000d98003080e010c083a080e010e080e008c103080c02366080d98403,
   0x540235010c083180e5000d4003080e5800358003080e008d9800366000c203,
   0x166004e66008e080e66040e66040e008e5180e5010e8203940135008c043,
   0x166040d98203080e66040d940438203080e020da682039a5080e82038013,
   0x166080c203808366080e66080e004d98203940239404382038023040c203,
   0x1100e5008d4043040d40435020c203100e008c203100c023100d4203998103,
   0x6040d40835040c4039408366040c40380135004d4023040d40235010c203,
   0x1100e5040d4203100e008c203100d4403940835040c2035040d4203100c403,
   0x65020d4103080e008c103080c01366040d940835040c40380135040d4203,
   0x166020d9801366008c103080d9808365010d4083080e004d40835040c203,
   0x1801366008c083040d98083666080e004d982039982038023040c203100c013,
   0x1040d40435004d98023020c10366020d9801366008c103080c40366010d9,
   0x540435020c1035010d4083040c0135020d4103080d40835040c203008c203,
   0x6a8008c1038080e0023040c008c203a00030023180c103040d40835040c203,
   0x1004ea040e020e020380136a99801366008c043aa004d980039980038083,
   0x16020e5080e66080e040e080e69a040e6a66020d98083010d9808366020c043,
   0x6942035080c04399808365010e020c0138203a008c0838040c080e020c0136,
   0x18083810365040e020e66080e66820381038203080e6998203a004d98203,
   0x1040e040d9802366010c10399804366020c2038203080e020d98043994103,
   0x6080e008c103080c2038000c01366040d941038203080e5020e5008d98043,
   0x1940435010c0235020d4083010c103940835020c0435040d98103020c203,
   0x1080d98203180c08366080e5020e5040e080e004d4103940235010c2038203,
   0x1801366040e66040e008c083040d9810366080c20366080c60366040d98203,
   0x1300c1030403100c01380035040d4103140d41035040c503010d98103998103,
   0x5aa5020ea80238100c000c0838100e210c100c240c010c008c1038080c100c,
   0x1040e100e69a80139a9aa008d4083aa0023004e100daa5020ea80238200c003,
   0x440308830023004d9840366200c00366100d98803000c083998003668003,
   0x5a94203a8003010c023040c283a80438843a002300030083802380130843,
   0x6040d9800366000c02366000d9a000c023004d9a000da68003010da68003,
   0x5880399a200e008da9a8043240e50a0ea5800366000c01399800366000c023,
   0x166000c01399800365500e000c0238203a80839103a0043000c083998823,
   0x169a89039aa220e802366410d90039a6900380436a6a020d20394203a998003,
   0x65010e420e999003a6a480e6aa420e8023000d40235010c903940438883a,
   0x1020e69a000da68003020e008e66210e99240e68843a004d40235010d203,
   0x1020e5010e66020e000d980839981038003020e010c4038823668003668003,
   0x400366100d941035040c0138803000c043802365010e000d40439980838003,
   0x56000c0838023100e66100d98803000d9840366200c003010e66100d98803,
   0x19a010da6a020c003040e008e004e100c883008d980135000d4003020e58003,
   0x1000c103802399801366008c00366008d9a010c003040e66802369a010c0036,
   0x488366100e9a68013840366004d941038023100e940035000c10399800366,
   0x18403300d440394403882366004d98023210c40369402399802380138403,
   0x1668203008e69a080da68203010e040e6a9a68013a84036aa0403010e0203,
   0x180136a6aa000daa0003100e0023008e8c03100c08382038403100d98203,
   0x1100da998013a8a0369a004e9a6800369a8003100e6a6a80036a6aa000c403,
   0x1008e8a03100c0439a688836a280d98013998023890366004d98023008e8c03,
   0x420366240d98a03080c04381039988436890366220da280c40369a240da5,
   0x182035208d220d48434903080d9220d9240c203008e5210d89035220d8a03,
   0x15100c9035100d4403280c2035100d4403240d44035100ca03080c0438103,
   0x141035040c0238083948835100d240c2035100d220d44034903080c02394403,
   0x18003040e004ea240d9800366000c103aa300e0023020382038008c103080d9,
   0x1801369a240da300e69a89036a300e008c1039aa66000d98003040e66800366,
   0x15000c0838043a09030c03020381038203801366220d8c039a6888368c03,
   0x1008c08366008d98043020c023a240d9808366020c023a300c2039408394003,
   0x16240da300c103808394023a5010e88835010e8c035010d4043004e99801366,
   0x65080e5300d4c03080e040e080e66210d8c0366220d8c03040e66220d8c036,
   0x198083080e080c20366008d98043040e66010d98083080e080ca03020d98083,
   0x18203280d40135008c08399802366010c103810366008d98043040e66010d,
   0x1100c103100e008c203100c40365020e040d4083941038203080d408394103,
   0x15240d280d9280c103020d4a034c0364c03080d4a036300d98c03080c103,
   0x54a035280c083010d4c035300c1035300d4c03040c083100d4a035280c103,
   0x540835020c043080d40835020c0435040d4a035280c103020c203020d4083,
   0x15040c043100d41035040c0435080d4203020c403040c403940435010c023,
   0x59820366080c083100e004d42035008d4043080c0835020d4083008d4103,
   0x15100c103100cc03040d41035040c0435080d4203020c403941035040c043,
   0x540435080d4203020c2035080d4203020d44035100c103100c4035020d4403,
   0x1080e008c103080d40235010c2035010d4083100c4035010d4083100cc03,
   0x1010c203940235010c20380135010d4083080e5040d4103010d42035080c083,
   0x1080e5080d4203280d40235010c1035010d4083080c2035080ca03020d40235,
   0x4403000c6035010d40135008c083040d46035180c08366004d98023040c203,
   0x199a000d9a000c2038203004ea100e02038403100e010300430403008c023,
   0x1a080e040e5040ea5800358003040e66000d98003080e080d9800366000c103,
   0x4020c4035040e66040e020e66080e66100e66100e080e040e080d9a080e69,
   0x59800366000c08399800365100e000c1038203aa0023080e04038008c203,
   0x1010c013a820381038100e004daa66004d940035000c0838023040ea8013,
   0x166040e66100e66100e080e100e69a82039a99820366080c04366080d98203,
   0x1100c04399404380835008e5010e020c0138403a008c1038080c100e040c043,
   0x166080e040e66100e69a100e080e100c40394403a66100e801366100e944035,
   0x1080e66010d9a020c4038403100e040d9808394203998203810382035080e,
   0x15040e5080e100c403940135008c10399802366010c203820366008d98043,
   0x1998043a802369a020ea0043100c080c4038010c203020c403004d941038203,
   0x18080c103100e008da6801369a8023080da9a80236a66020ea010c203040da,
   0x666000e020c01366000e668003810369a000e6a6a000e040c023040e8403,
   0x15020e940135008c103a100e080d9804366020c083a5000e66000e020d98003,
   0x666100e080c103100e66080e66080e040d9a080e69a080e040c08369a100e,
   0x440369a020da6a040c403040c4038023080d9810366040c08366080d4403,
   0x166020c403040c40399802366010c20366010d9a020c203020d9a010da68083,
   0x59820366080c083100e004d42035008d4043080c0835008d98043100d98043,
   0x4203100c4038103010d41035040c0435080d4203020c403941035040c043,
   0x540235010c20366010d98083080c10366010d98083100d9808366040c403,
   0x15080c103100c403941035040c0835008d4043080d9804366020c203040c203,
   0x1040c403100e040d40835020c0435040d4103020c2035040d4103020d4203,
   0x1020c4035008d4043080d40435020c403100e5010d4083080d40835100d4403,
   0x166010d98083080c10366010d98083100d98083668103100c203100e010c203,
   0x1100e008d42035080c1035100d40435020c403080c40399802366010c203,
   0x4103100e008c2035020d42035080c103100e5040d4103020d42035080c103,
   0x54083100e5010d4083100e004d40835040c403942035080c0835100d4403,
   0x42035020d4103100c403940835040c2035040d4203100c4038103010d4043,
   0x166020c20382038043040c043080e004d4403942035100c40381035010d4083,
   0x410366080e5020e5040e080e008d410394203820399802366010c103998043,
   0x198203080e66040d98203080e020c02366080e66080e004d982039982038023,
   0x198023040d9802365080e010c103010c20394203941035080c203808366040d,
   0x15004d4023040d9802366010c103010c203004e080d9808366020c02366004d,
   0x1080c0035004d4023040e5020d4083008d41035040c043080d408366020c023,
   0x16004d98023080c4035300d44034c03040d9801366008c203100c043100c023,
   0x166008c103080d4a035280c08366004d98023040c203008d4c035300c1036,
   0x1100d4c035300c10366004d98023080c403008c4035280d4a03020d98013,
   0x4403004d40835040c2035020d40135008c103080c0135040d40135008c203,
   0x540435020c1035020d4103080c4035010d4083040d40835004d4023040c203,
   0x1020380138003008c603020d42035040d4103004d42035080c023080c103,
   0x4203945035180c203a6450366004d98023180c203a004e0103020380830043,
   0x1a8008c020c080e010c103020c20394083a5040e810366040e99a080e8203,
   0x169a008c08369a008da9a8043040c203940135008c0435008d4043020c603,
   0x54203942038083080e5040e66040e010d9820399a080e020c2038023668013,
   0x54043020c20399802366010c04366010d98083020c2038023040d941038043,
   0x42038083010d402366010c20399802366010c20380135004d4023010d4023,
   0x1080e5004d4023010d40235010c083040d40235010c0835010d98083040c203,
   0x1940235010c1035010d4083080c20380835008d98043040d9804366020c203,
   0x15008c08366008d98043020c043040e940135008c1035008d4043080c203,
   0x1998203802366080e66080e010c103010c203801380035010d4043008d4013,
   0x1802366010c103010c20399808365080e020c02366004d942038023040d4203,
   0x16008c103080c403004e000c0135040e99808366020c02366004d98023040d9,
   0x1040c203100d49035240c04366004d98023020c1035280d4a03020d980136,
   0x1100c01380035020d4103080e5010d4083040d4a035280c08366004d98023,
   0x1180d4203940435020c1035020d4103080c4035010d4083040d40835040c203,
   0x1010d41035040c083080d40835020c0435040d4103020c203008c023080c003,
   0x40135100d4403008c103000d9810365040e004d42035080c0135020d4083,
   0x14203080d9810366080c203004e000c01380830a0d42035080c0835100d4403,
   0x54203004d42035080c023040c00394103942035080c01380035040e5040d,
   0x15020c2039980435004d4023020c20380138003008c303020c0835020d4203,
   0x401380035040e5080d41035080c203004e000c013699420380138003694043,
   0x15080c023040c0035040d980135004d4023008c203000c3035040e5080d4203,
   0x6000c013666004e000d9980138003008c303010d40835080d4203004d4203,
   0x1004e040c503000d40435020c0035020d4103000c30366000d942035080c013,
   0x1008c603040c1035040d4203000e65100d4403004e000d944035100c0138003,
   0x165100d4403004e000d944035100c0138003004d998013800369980138003,
   0x166000c01366000d98003008c603020d41035080c0035080d4403000c603,
   0x15000e5800358003004e020c2835020d4103000d41035080c003180d98003,
   0x40230c0c0435000d40030c0d6000d6000c0135800358003008c303020c083,
   0x140134603020c08366020c483000e5000d40030c0d40035000c0135000d4003,
   0x4023020c6035008d4043010d4043090d400346035004d180c0435000d180d,
   0x54203a66080e8083140c08381038020e0023080c10300038040c103000c023,
   0x166010c483010e69a040da68103008da68043140da68103694203a040c043,
   0x19a8483010e020e0043801366020d98083004d98023120d9808366020c023,
   0x166008d98043020e020e010e66110d980439a110c02399a020e6a120da68083,
   0x6020d40439404380239980839980838043820365010e020e5004d4023010e,
   0x4023a0023000e002300138103a0023008c5038010e008e020305038000c013,
   0x1801399804366010c013a69a010e80136998503a020d98503a69a140e8083,
   0x1020d4083050ea004d4103a69980138103a004d942038003941039982038003,
   0x4280c004e000d984236140e66010e6844366020d98083004e140e010e6a5,
   0x1a100d98c03998a03a200c003801381030a0ea00230a03008c020e010e0403,
   0x4003a66100d98403004d40239404388035300e68803008c0039460394503,
   0x4003a5004d50035400c023000e5200d52036400c003801381035100d4803,
   0x66681039a8183aa00430023a00230003802300138203a0023008ca0355003,
   0x1004e5010d98043004e998043a004da6808369a020c023a6a6a8083a008c003,
   0x166040c283a801366080e9a66004e080e801365100e000e5080e66100e000e,
   0x166040c0138a0366020e6888366810369a040c0138a03008c0839a998103,
   0x18203140e66210d8a0366210d408366020c0138a03004d980839a220d98103,
   0x1100ca03008c103000e66008e65020e010e080d940838043941039981038083,
   0x18083804366080e66080e040e66820394013941035040c023820381038083,
   0x1998103808399810399810380838043100d4103941038083998103998103,
   0x598103942039420381038043100ca0366010e5020e66020e010e008d4103,
   0x18403280c01366010e66010e004d980839980838023100d980839980838023,
   0x1080c503020d9980438403666020e100ca0366008e66010e100d98043998083,
   0x1080c0138003004e020c08366080d98203140d9801366008c20366008d98043,
   0x1040e820365020e020e99801399802380839a680239a5080e804381038103a,
   0x1080c023040c00399810399a080da68203004e000d9810394083a5008d4043,
   0x1004e010d41035040c0835080d98203004d9801366008c20366008d98043,
   0x15140d42034503004e000d428399820366080c50366080d98203140c0138003,
   0x6000c0138103040c0035010d45035140c0135140d4503008c083000e50a0e,
   0x15100d4403008c203000e5080e5100d98403004e000d420399840366100c013,
   0x14a035280c01380035140e5280d4a03004e000c01380835040d44035100c013,
   0x198003004e010d40835040c00399800366000c0138083020d40835040c00399,
   0x1000e66000d944035100c0138003004e040c103000c01354083000e66000d,
   0x196000d6000c0138083020d40835040c00399800366000c01380835040d4203,
   0x408366020d400396000d6000c0138103040c00365000d4003004e010d4003,
   0x54083020c00399802366010c04366010d98083020c003801366010d98083,
   0x15180c0835180d40134603040c10366040c503000c0230c0c0435010d4043,
   0x540835020c2835020d4103040d4103140c0035010d4083020d40830a0d4603,
   0x15004d280c103040d98103240c403000d408366020d98103040c003180c013,
   0x1080d49035240c04344835240d4903020c08366020c8835280d4a03020d4a03,
   0x4903100c0035020d4103000c6035010d4043110d40435020c0835020c483,
   0x43035010d4043110d40835020c483080d40835020c8835020d4103040d4103,
   0x15080d448348435020d220c403000d5020c003180d42435020d120c003]

private def cw_22 : List ℕ :=
  [0x10c0d9804381835000e540834483000d42435020d120c003004e010e8103,
   0x15060d4183008d980135004d40035000c023008c043]

private def cw_23 : List ℕ :=
  [0x1004300c301238000e020300030303008e0303020300030043080c0138013,
   0x4283000e8030c004e014301c300838028c040c070c004e044c028c0a0e00a3,
   0x1028d40c39a8043680c3050d9030d81439a80436a050d981839aa020daa8183,
   0x181236a050c20366801382c366050e681c36aa040e024daa0e0d40a39a008da,
   0x1004e000e80030c0d42c350a0c0835020c343641c3024d981c3028d981036,
   0x66a66040d98103010ea004e0003008381038008c3038010e8080e00438603,
   0x10a0c013a0103a80c0c008c1030003004300238083801369a000da6a000c043,
   0x1a0c0e0283004d981036060d981030a0d99800381036060d980039980038103,
   0x15020ea01838000c010c008c013818369a0c0e6a82835060d8083a668103,
   0x669a060e6a6a830380036a6a81838000c0435020ea6aa81838000c010c023,
   0x5986039a84835040ea850366040d98203180ea05030603080c003008c013,
   0x184836a140da9a85036a8603080c00350c0e682436a0a0da6a0a0daa0c0c103,
   0x16a140da6a140daa180c203000c02366090da0a0da682836a0c0c1035180e6,
   0x1120da140da685036a180c203000d9824368283660a0da0c0c1035180e68483,
   0x1080c0035040d40435020c203000c043808399090d8283660a0da0c0c10366,
   0x55080c003008e5800358003010d6000d6000c043004e060d41035008d4043,
   0x1a6a020da941035040c013a8083008c5038080c140e00430503080d5080c003,
   0x15180c40350c0d9180c403010d90c0d9180c403660c0d98603100c043004d,
   0x43039a6801369a008c02369a008da5010e8043010c083a040e0043120d4303,
   0x598303008e66004e66008e010e040c48380235004d4023010d40235010c083,
   0x150c0e68103120e643034483643034483004e66140d98503008e040d98303,
   0x1140c2035008d4043080e5010d40235010c083080e010e180d4483945038103,
   0x4203940135020d4083008c0835020d4083008d41035040c043040c2038083,
   0x1008d4043020c2035008d4043020d40435020c103080c503804366010d98083,
   0x140435020c1038043120d40235010c2035010d4083080c503940135008c0435,
   0x15008d40430a0c10360c0e5120e5008d4043040d120e008d40235010c1039,
   0x186035080d180c883004e000e100c003650c0d4303004e000e940135008c243,
   0x15110d4443004d4023220c003944439420346035180c8835120d4503080d,
   0x1004e000e800380238004c000c010c30354443000e66000e080d42234443,
   0x1008e8000c060e00038043818301030003008d9a000e58003a650c0d4303,
   0x54003060e66000d980030c0e000e5048e5010e050d9801365030e008c143,
   0x1000e8003801366000e9428399140d98503004e000e80038008c0430c0d4003,
   0x10c0d4183940035000c3038003060c02369a000e58003a65120d4483004e,
   0x166000c30366000c18366040d40034483940035000c5038203000da68003,
   0x1001380030503060380030c0c008c180c0c0c0130203000d9810366080c003,
   0x100030a038103090384030a0300130e0300438040c008c1038008e02030603,
   0x1120c10368d03a8380c0135004d4023100d40235010c2030a0ea8008c303,
   0x1004ea300c003280e5040d340ea66080ea380d9880366100c44366200d98403,
   0x1998e0360a0da68303140da6700da140da68603280c0036a6a180daa65100e,
   0x1180e54603000d6000c6038103180d4003a58003a140d5180c003a180c883,
   0x1940035000c90380835000d4003140e120d400396000e040c5035000d4003,
   0x4004c120c180c2c0c220e04030a030e03010c0c0c083004d44835140c903,
   0x16120d98e036140d8903200e9a68013a8e0308438380c004e00030d038083,
   0x40035110e998883a000c4836a6a0c0daa69a8013a8603000cd03991c0d8283,
   0x54443a0a0d5c036410e69c035380d88839a380c30366004d4023220e8503,
   0x1998303660c0c01399860369a180c02380038103a380d98e035110e61c0c183,
   0x54603008e000e040d946038003a140e8100ca0350a0d0c0d45036180c003,
   0x19980038203380d98003a240e100d43035140d180c00366000c503994603,
   0x5940038103180d9810360c0cb0369a180c88395280c003998003810358003,
   0x1a68003a008da68003a6a8000e80430c0c4838080c0430c0d94d03808368483,
   0x16000e666008e000e040d9a000e69a004e69a802380038103008c30366000e9,
   0x19980438003140e020c01366000d980030c0e6680036680030c0e008c2836,
   0x166000c503808366000d980030a0d9800366000c303140e666008e000d4023,
   0x1120e5180e5180e040da140e080d6000d40030a0d6000d40030c0c503998003,
   0x1040c043a100ca0366020d98083008e8e03008d9808360a0d981030c0d98303,
   0x166020c02366010c48366040d98103010c503940039400381035000e5000e,
   0x144834603210e66020d98083008d410366040c043380d98043220e100d98083,
   0x14103a100ca035020e8e035010d4043004d110d4023120d4023180d2c0d4023,
   0x15140e5008d4043180e080c0830c0c0835210e5020d380d220e100d45039,
   0x1668403280da380d488394903840369a100ca0368e03010d4503946038203,
   0x16380d9840366100ca0368e03008d9820365140e080c0430c0d949038403,
   0x180030c0e66004e5040e66040e008e040d941038023830399840366100ca03,
   0x166040d0c0c0138003694023998023801380030a0d410399820366080c013,
   0x598a03010e080d9860366180c0438603004e000e8003180d4183941034303,
   0x14903008e5280d9280c04382035180d4603010e180d9890366240c023998a03,
   0x1040e100c0138003280e100c003650c0d4303004e000e99810360c0e5240d,
   0x166080e5280d4a03020e5300d9300c103840366280d98a03020e66300d98c03,
   0x54a035280c083008e64a0364a03020d98a0366280c083008e004e000c903,
   0x1860366080d8603004d984036300d984035040e300c023600c0035004e94083,
   0x14203004d42035080c023008c903000c9039410343039420346038c0366080d,
   0x15010d4043004d40435010c023008c903000c88366120d42035080c0135080d,
   0x140135008c023220d46035180c0235004d4023010c903500c00366120d98013,
   0x18003120d942035080c0138003140e080d9844366120ca0350c0d4303004d,
   0x1110d42435004d120c003120e66180d430350c0c0135008cc03000d998013,
   0x60003004c0a0c0c0c0430003804383035140d44434a03000d42435120c003,
   0x168003a004e030daa008300038020e8020c183a048c010c090e004300830183,
   0x1030d98083060c123a66010e96000e9a6801369a8023000e801380435000e9a,
   0x1800366010d80c366020d8183040d9808366040c1030a0d980830e0d980436,
   0x1a0013818302030423050307030243a0243004c020c120e0083010303030013,
   0x1a040e8483100c02366020e9a68083a090e108e048306830303a03038003,
   0x198103a120c40366020d98083110e66020e824369a040e9a68003a6a9aa8003,
   0x180c0c004e020d9090d0d0d4183060e998183a060e5020d110e6824366040e9,
   0x168503140e6aa8e035120e682836940135008c203a140c403a0503a140e000e,
   0x16800381030c0e51c0d0a0e6870364283a0a0e51c0e51c0e220da320da380da,
   0x18040e8040c303a090d5040c0035000c68399800380835040d98203000e6,
   0x10183090da9aa66040e681836681039a8183008eaa004e040daa8080c003,
   0x181836a694143a004e020d4243a9a68283a00138103000e00130083a0083,
   0x69940038083a66000e9a6801369a8023000e8013808358003a69a000e8013,
   0x19980138203080c50366040c70366020d818366020d8183090d981030c0c243,
   0x19980836060d9810360c0c20366020d8183666004e040d8303080c42366040d,
   0x16004e010d408360a0e5060e5060e004e020c0835020d060e69a004e020c183,
   0x1998103802380236a6aa008e0043040e8040c20300130103000c3035090e6,
   0x1a00138103008c103020d9801366008c083a69a80238004e020d98013998103,
   0x6020c103699a004e020da69a80138083004da69a80138103668103a5010e,
   0x16080d8283a6a8283010e0023010c0838004c040c0030a0d980436998013,
   0x18023660a0d98283008e69a0a0da68283008e004d42034283a6a0a0d4303,
   0x1010c083004e020d40135008c08399090d9090c023660a0d98283010c083,
   0x1801365060e008c043020d40839408380235060e5060e004d41839981838023,
   0x1a9aa004e040c0430c0c023020c00366004d40135008c023010e65020e008d9,
   0x65010e5020e0c0e004e040c043040d410360c0e69a004e040d98103683039,
   0x6020c0235040d850394303943038013810350a0d4303040d43038503998303,
   0x6004e040c0230c0d40834483994283801380835020d848394283942838013,
   0x1004e040d4103450399408380138103008c10350c0e66004e040d4303994083,
   0x150a0e66004e020c303004d448399801380835120e66004e020c0135140e66,
   0x404366010d98083040d980830c0d444399801380435120e66004e020c103,
   0x54043020d060d9804366010c01366020d98083008c0835020d4083008c183,
   0x59980138003008c50366000d944035100c0138003008c603010c00394023,
   0x54103000c5035020d4103000c60366000d946035180c0138003004d98003,
   0x158003004d40035000c0230a0d40035000c0230c0c0235010d4083000d4083,
   0x6180c0138003004e020c0038008c043180d40035000c2835000c30358003,
   0x166080d8603004e000d9810360c0e66080d860366010e66020e080d98083,
   0x54303020d46035180c0135180d42034603008c103000e50c0e66080d8603,
   0x6010c00380135010d4083000e66000d9430350c0c0138003004e010d4303,
   0x4023020c00394303946035180c013800350c0e5180d42034603004e000c013,
   0x6010c00395010c00399800366000c01380235010d46035180c0135180d4603,
   0x54003180d40135008c5035008c603020c0030c0c02366008d940035000c013,
   0x4083100c00366010d98083000c60350a0d0c0d42834303010d40035000c503,
   0x15004d220d4023240c0435000d4003240d4003280d40135008c9035008ca03,
   0x1000c3035120d4483008d448345035120d140c043080d400348835000c903,
   0x18023a040d40135008c2035008d4043100c0035008d4043000c6035008d4043,
   0x143034183004d9801365000e008c0230c0d4003940038023818358003998003,
   0x10403000d420366100c00366000c303a69a000e830302030003010c2035060d,
   0x666000e200c00358003a65300d280d4c034a03004e000e8003180e8180c013,
   0x1010c003180e99802365000d4003004e010c003a180d400396000e100d98003,
   0x4000c0430c0da6830358003a82035004d4023100d40235010c803000d40235,
   0x15000e5800358003004e010c003a8008c023000d4003a9a5000e8003a8023,
   0x4023280c043000ea0023080c003008da6a004d4003a99a000ea004d98023,
   0x140035000c5035004d4023140c0235000d4003280d40035000c0135000d4003,
   0x180039a66000e8003801386035000d40030c0e5000d4003180e000e8303004d,
   0x1000e004e180d5010c003a0c0d9820366100c00366000c60366000c3039a6,
   0x1080c003660c0da060d4003a81035000d180d40030c0e54043000e5008d4043,
   0x10c0e66004e180da0c0d4603430399801386035000e8303004da998003a8023,
   0x19810394003940035000c01381038023100c003010c2039983036060da81035,
   0x598303682035180d4603020e66040e180d46035180c0839981038603004d,
   0x1010c003010c303643036820366180d98603004d40839980838023100c003,
   0x59801365010e008c023000d9404380235020e5020e004d980839980838023,
   0x1010d180d83035010d4083180d8303004d4083940838023080c003008d98013,
   0x541836040d460360c0d460360c0c01366008c203000d43034183681035]

private def cw_24 : List ℕ :=
  [0x5850366120d86036140c01380038083000e0083a0003020c1030023010c087,
   0x180838004e000d6000e66000e010d944835120c01380039428399120d8603,
   0x1120c0136450366140c023a8004c080c140c120c008c043000e002300830003,
   0x5401366008c02399802366010c0438043a0023080c48364503a8080c140c,
   0x16a6a080da94023940438043a8203140d98023a69a008e6a6a802380138013,
   0x169a680138023008da69a004e008da9a998043a80138043010c103090c023,
   0x6008c103090da6801369a8023040da6802369a8043040c28369980138013,
   0x4023100c903004e000c0138043020c00399a040d9a040c28366004d998013,
   0x1280d41035080c6035004d4023040d4203180c01366080d401366008c203,
   0x5180c0135080d4203008c403240d40835040c60366040e100d9982038403,
   0x180035080d4203140d4203120e5020d180d840366100ca035040d180d4103,
   0x198403280d40135008c403240d46036100d98403280d40135008c403240c013,
   0x144034a0349035100d280d4403240c023020c0039420345034483946036100d,
   0x54403220c0138003004e008d44835120c0435280d240d44034a034903004d,
   0x14a0348835280d220c01380035110e5240d280d4403220d440349035100ca03,
   0x1004e000c0138023010d40235220d4883004d48835220c023010c003944439,
   0x18043a54023000e66000d98003004e004d40235010c00399800365120d4483,
   0x166010e66020e140d9a020e180c01380038483000e008380138003010d94003,
   0x540839980838023300c00380836428360c0e66010e66020e140d980838603,
   0x5404349036140d40834603180d40435020c9036140d40835040c603180c013,
   0x166180d450346035140d4503180c01366008cc03000e50a0d43030c0e68603,
   0x1180c003990c0d430350c0c0135008c603000e010d9430350c0c01380038243,
   0x1940235010c0835010c28366010d98083040d98083140c0038083943035004d,
   0x6998043940039400380438013800366010e9404342435020d4043120c003,
   0x180138003008da69a801380036a5000ea668003a80138003010c103004d4023,
   0x18003666004e000c023666004e000da66004e000c043040da668013800369a6,
   0x181036a650c0e004ea004e8000e0203000ea040c000c083040c0138047008d9,
   0x100038020c203000ea0023080c0035000ea699a004e000e6a6a6a80138003,
   0x18000c004e010d9090d98243008e66090d98243008e004e8008e04030083,
   0x4803008c083000e6a6a008e5180d4603010d46035180c043004ea00438403,
   0x1010e008d45034c035140d300c0835140d300d45034c03020c013a8020e0043,
   0x54083008c083a020e008c8036a66004ea010e50a0d180d42834603010ea8,
   0x15008c043a010e004da5004d4023020e8083998043a5010d4043004d4083,
   0x6008c403010d9802399a010e200da680239a6a010e200c01369a010e694013,
   0x6010c013a8100c004e000c0138043040d98403666008e004d98043998043,
   0x1004e000da68203990a0e660a0e010d40839a0a0e5060d0a0d80839a8283,
   0x598023100d98023668043100c023020c0039982039a6a100da94083a8403,
   0x666100d9a100c0138003004e008d42035080c04366100d98403004d98013,
   0x544035100c0135100d4403008c043000e5080e66100d98403004e000d4203,
   0x1a81035000ea50a0d808366040c20366140d810366080c403000ea004d4023,
   0x4023a008380130023020c0038010c203000ea00130043000c083060da94003,
   0x5418350c0c003580030c0e5060d90c0c00366000c3038013a0303020e0043,
   0x1a020e660c0da68303020e69a0c0d4013a66008e8303020e010da94303a8303,
   0x1010e804380135010d4043008e99801366008c08366008d943038043020c043,
   0x600138003004e008da66010e66010e004e010da6804394023a66004d98023,
   0x15060d180d41834603010e66060d90c0c60366060d98303180c0438013a0043,
   0x1008e004d9801366008c023010c00394023a66010e69a010e004e000d98023a,
   0x14023008c043000e69a68013800369a6a004e000c0138023040d980235008e5,
   0x6a008d40135008c00399980138003666004e000c01380135008d980135004d,
   0x19aa040d98023aa0103008e00038020c000ea008c023000da9408366040c003,
   0x4103000c04369a80136a5020d4103000ea004d40835010d98083040c003a9a,
   0x600130483000c0c0c1035004e6414364143008e008eaa000383030003a8023,
   0x5a50a0e8003004e5030eaa8000c008e0c0c040e03038020c010c008e8503,
   0x166140c043008c01366020d98083010d98083668083010c023120e9a68003,
   0x1660a0e6a82435140d4503010d45035140c043008d9140d9140c04364503,
   0x1088d9120e66120e004da6a008c443000d4013a66008e69a008e004e000c283,
   0x541035010c3035140d4503010d46035180c083080d4083180c003a942439a,
   0x60c0d5080c0035000c303a5040d4203000e5040d98203000e004e0c0c013,
   0x168083660c0da66004e0c0c0136a6a008c103000d981839a808369940038013,
   0x6004d980839980838023008c003100c403000ea008c203000c083040d9060e,
   0x59801365010e008c023000c203699404380138003694043a004d408394083,
   0x4003040d9800366004d9801366008c023000c203080d9980138003668013,
   0x18023080c00369a81036a6a004d42035100c003a9980035004d40135008c023,
   0x16802369a80136a5040d4203000ea008c043000c083060da6810369a004da9a,
   0x1020d98303660c0c01369a8023040c003010d9801366801369a008c023000da,
   0x1a008c403000c083080c00799a020d90c0d90c0c01369a008c103000d41839a,
   0x1a080d9860366180c01369a008c403000d983036820369a180da68603004da6,
   0x59801366004d9a008c023000d9802366801369a008c043000c0830c0d90c0d,
   0x166008c203000d4183681036460360c0d9180d8303004d9a008c203000c043,
   0x59a004da68023010c003020c107040d41836040d460343035180d0c0c013,
   0x168007008da68043081c203000c04366004d98013668023008c003668023,
   0x15041d800766001c3035041d800766001c303004d98023041d42076001d4207,
   0x15081d80076041c02366010c207080c0035060d80875041d80079a041c103,
   0x15041d8007408743035041d800740874303004d98023041d42076001d8107,
   0x1008c00366008d9801366008c043000c043021d41836021d40876041c103,
   0x15041d8007008c04366008d98043020c107000c043060d9801366004d98023,
   0x16010c043041c0035001d4007008d021d41076001d41076001c0135041d8007,
   0x166010c107040c003008d401340875021d4087004d40875021c023008d40236,
   0x1430350c0c023081d430350c0c023021d41076001d41076001c02366010c207,
   0x198043041c103000d41076011d400741076021c0835001d060d40074183004d,
   0x15041d80475041d8087020d401342075008c0875021d4087008d4043081d,
   0x166040d9801366008c203000d9810366004d9a008c203000c043040c0138047,
   0x4103000c0235004d40135008c023000d402366004d98023010c003010c183,
   0x1080c003010c10366020d40135008c103000d9808350c0d4303004d98023,
   0x154023000d5010c003010c18366040d40135008c203000d9810366004d98023,
   0x1000c043080c007940835004d4023040c0035020d40135008c103000c023,
   0x14043000c0430c0d43036080d40135008c403000d43036080d401366008c403,
   0x1041c1035040d40135008c203000d41035004d4023080c003008d5008c0035,
   0x4203000d41035004d041d40234207080c003008d5008c00354043000c043,
   0x154107000c023060d5008c00354043000c023021d41035004d041d40234207, 0x154103000d5021d4107040c003004d4003]

private def cw_25 : List ℕ :=
  [0x1000e080c0039a9aa010e8010e8000e010300038043020e0c0c080c000c043,
   0x199820394013940235008c0138203808380438080c008c020c080e008c203,
   0x1008c043aa010d98043aa0083040c020e010c023040c2039982039982038083,
   0x18083040c083804369a008da68043040da6a010da9aa020c103020e6a940135,
   0x401366004d98023040d9802366010c103020e66008d9a010c10369a010da6,
   0x65020d98083010e008d9808366020c0439980835040e66040e020c0438023,
   0x54103020c2035020d4083010d41035040c083080c023020d40835020c043,
   0x1040e004d40235010c2035008d40835020c043080c0135020d4083010d4103,
   0x6010d4043a66010e801366004d98023020e9a6802369a010c083a008c083,
   0x1040e040d9804365008e004d4043940438023020c1039981039940838103,
   0x1040e008c103000e5008d4043020e5010d40235008c0135010d4043008c083,
   0x1040c003810366020d4083940235010c08380135010d4083040e5010d4083,
   0x6040d98003999801380038203000e008d40435020c0039408366004d98023,
   0x15000e5000e080c0030c0c023010e66040d4003940038203000e5000e58003,
   0x198203000c30350a0d808366040c20366140d810365000e080c403000d98103,
   0x5410366080c0030c0c0135020d4103080d45036040d98203100c0035040d,
   0x541035080c403000d41035080c0030c0d40835040c2035040d98203100c003,
   0x4043090e80c0e0003810304030003020c180c0438180c0130403000d4203,
   0x15008d4023004d42435020c0435080d4203020d090d42035080c083010c023,
   0x4003a8010e004e01038010e0013801383038000c004e140d40135008c023,
   0x18003940234243a65040e010e9a68013694003a008c0439980436642838083,
   0x5a66004e004e140d4443a6a180da5010e6460364603010e004e004e140c013,
   0x4103008e8010c004c080c5038000e080c200c003660c0d9801382839a68603,
   0x1a8103a000e8013a0023020c010c603642836820368303a0083004304030603,
   0x18000e8008c503a020c010c4036a942835140c003aa004da68003a66020e9a9,
   0x198103a000e80135040e5040e004d982039982038023000e8008c40369a040e,
   0x1a800300138008c080c0c0e140e010c0235120d840368503a668003a5020e9,
   0x54023000e9402366010c003a008c20366000e9a68003a008c2839a9a68023,
   0x180435090d820368283942836080d40238303850396000e998003a004d4013,
   0x5420342839420343038503942035008c28399802366010c2035010c3038503,
   0x1a81038008c000e8023080d4103a69a080e8003a00230c0e80830043040c423,
   0x1008d42836080da0c0e998003a69a000e801366004d4203942038023000e9a9,
   0x1040da5080d0a0e80435080d8283a69a004da68023080da680230a0e8043,
   0x10603a0103010c4036a94003aa004d4003a66000e8013a0023040c010c603,
   0x19402366010c003a008c40366000e99a000e8023180e81036a8000e05030403,
   0x680230c0e8083008d45036100da180e94003a66000e80135004d4023000e,
   0x1a5080d40230c0e808350a0d820360c0e9a68013694003a008c203694003,
   0x1a66008e8023020da9aa008d9a004e9a9aa000e8008e8043020c023180d4303,
   0x15100d8503a66801369a008c40369a008c503a020c023100da6a004d4013,
   0x6010d9850394203428394203430385038043004d4503a5100d4023140e8083,
   0x4300c240e050308030023010308430043008c120e010e080d98503998503,
   0x19a880366300e6a8803100d023000da9a84235280ea6aa210c003180e0e03,
   0x1140e684035180e68403080c8135280e688035480d300e5500e8803100d4a03,
   0x1000da68003300ea8280c80300230103010d45039a100d46039a100c2035,
   0x16300da89039aa85035208d88035210d8803100d50436400d9420da400c803,
   0x15100d4403080d9880366200c403000d9a000c603aa8010c103210d98e03,
   0x59840366100c20366200d4c039a200c403000da6a000c603004ea8140c023,
   0x1008c1036a6a85035100d4403080d48236200d48436200c403000d9a000c603,
   0x66a6a000e6a8000e008e380daa6aa100d98843aaa0803000e00238c03a0803,
   0x1410d99083200d9908369980139103200c403000d984439988838003180c013,
   0x1000d44439988436220e000c6036482366210c40366210d98883100c20366,
   0x15208d408d410d9410d420c8035210d90435220d08366420d9103200c403,
   0x1200c01364e036300e95200c00358003300eaa200d44035210d4883100c203,
   0x5a240e6a850354803000d6000cc035100d4803000d98003300c023aa0a03,
   0x18080c403040c043008c023120e5300d89039a85036a6a8a03200d9380d8c03,
   0x19401394023850380836a66004ea040c4036a66004ea040d440366200c003aa,
   0x169a81036a66004ea080c403040da680839a998013a81038103110d98503,
   0x1681035040e940135008c203a080c403040c0435140e64503808369a040c403,
   0x59a040da68203100c10366020e69a040e040c44365140e020da68103100da,
   0x444366020da68103100da6810369a8203100c103010c01366020d9a040c403,
   0x1100c103010d9808366040c40366040da68203100c10366020e6681038103,
   0x16040d98203100c10366020e66040e040c44366020d98103100d98103668203,
   0x1020d98103200c1035140e6840369a100c103110c023004d9808366040c4036,
   0x1840369a100c10369a040c443110d9804366020c50366020d98103280c80366,
   0x5140d980834a03200d9808366040c803040d98043450366020e040c82366,
   0x44435140d4a03200d9808366040c803040d98403668403040c443008d98043,
   0x15280c8035020d4103200c1035140d8103208d9840366100c10366040c443,
   0x15020c0435110d46035180c0435180d4603020c083010c0138443802394503,
   0x100830023080c5038000c004e280d40135008c6036110e5008d4043180d4443,
   0x1a68103010c2039a680836a6a020c0236a66004ea040daa8040c043080e004e,
   0x19a682035000e828380238004c040e8008c043004d98083668083008d9a040d,
   0x166040e9a680439a5080d0c0e80838103a004d9820366080c02366010c283,
   0x666008d41035040c0135040d4103008c043120e010e080d4103a5040e8043,
   0x18023020c023080c903004e000e5180d110e5180d844380239980135008c483,
   0x6300d9880366200c04366200d9a200c083080e69a020da68103100e300c043,
   0x1100e300c04399880366200c02366200d98803010c20399804366020c403,
   0x1300d98c03008e004d98c035200d4803008d48035200c043080e66010d98083,
   0x15300e66300e008c043004d401399300d9300c023808366300d98c03008e66,
   0x1820369a010e5004e5008e020e100cc035300e5300e010d4c0394c038013,
   0x6020d9801365010e008c083008c203240d948438023948839402348838043,
   0x18023998043820366010e66020e100cc0366010d9801366008c043004d94023,
   0x600038203100d9810366080c6035008d4023004d40435010c023040c48399,
   0x404366008e66804382036680439a6a020e080c043008e00138023080c503,
   0x16a694023a004e004d40435010c013a5004e5008e080d980239980438203,
   0x169a100cc03666004e004da66004e008c203240c01380039a5004d120e8203,
   0x1180d40135008c103120e668203668403300d9801366008c203240da68203,
   0x15004d4023080c50366080d9801366008c203140c0138003810366040d4203,
   0x450366080d9801366008c203140c0138003004e140d41035040c283998203,
   0x166080d40135008c203140c01380035040d41030a0e66080d401366008c203,
   0x18403000c103180d42439460344835180d120c013800394283942035080c503,
   0x1940835010d4083040c803940435020c0835020d4103040c803804380138003,
   0x1100c00366000e666004e000e080da5008e5008e004e000e5008e9948038043,
   0x1000c08358003998003820365100d4403004e000e5100e5200d4803004e000e,
   0x6080d4903952035600d480c013800399280e66500d99403004e000e100c803,
   0x40138003004e280d45035180ca035280d4a03004d4c035300c023500c003,
   0x6040d980039980038203100d49035004d4023480c00399800365280d4a03,
   0x15480c01380038403200c00354903000e5800358003004e140d45035280c003,
   0x15440c00399800366000c0138a035240d40135203000e080d98003995203,
   0x60203100c003040e020e180d985035000e040d40039980038203100d4883,
   0x1a020ea200c003a010c008c083040e008e0013004301038008c040e02030003,
   0x5a200c003a69a180d4043a840366010e99a020e8c0366004ea694003a008e,
   0x19a8c036a9aa8c03040daa8080c803010c003a008c0135180da100d98c03,
   0x5a9aa040c403008d49039a300da5040e8c03040da998103a8203200d98903,
   0x1a080c803008c003a66180da68603020da6a040c4035120e6860369a180c083,
   0x1180d4603020d98103100c0135300d9300c10366080c80366300d98c03040d9,
   0x1000e940835040c4035040d4203200c003a008d46035180c08366040c4035,
   0x6040c0139400394003810354203000e5100d4803000e040c023804354803,
   0x181035040e66040e010da6801369a008c083040e5000e5000e040d400394003,
   0x166008e69a010e020c103802366010e99a020e80838004c010c103a00030013,
   0x18040c2038010c080c023008c203000e66010d9a020c1039980139980238043,
   0x1820394013940235008c01382038083a020da940035000c083a81038020e,
   0x1010d98083a69a040e81038004c020c2035080e5020d4103080e010e9998013,
   0x4203004d9808369a040c20399801399802380836680239a680438103080e,
   0x16010c103040e69a008da5040e8043020da6a010da9aa020c103040e008c083,
   0x4103940839408380435040e5040e020c103801366004d98023020d980236,
   0x1008d4043020c0835008d4043020d40435020c103040c203804366010d98083,
   0x540435020c103040e008c083080d40835010d4083040c203940135008c0435,
   0x666010d98083040e004d40135008c0835008d4043040c103940235010c083,
   0x5980839980838023010c10380135020d4103080e5020d4103080e010d4103,
   0x165020e008c043040e5010d4083040e5010d4083040e008d40839980838013,
   0x140235004d4023010c10366008d9801366008c043040c013810366008d98013,
   0x1040c203a0043001300830203a02038004e000c0138103080d40135008c0839,
   0x1040e004e080e004e000da66004e040e94203998203808369a004da68023,
   0x1998103a699410380138203940835040c203a5020d4103040e66020d98103,
   0x166040e66040e004d9820366080c01366080d9980138203008c023080c003,
   0x4103000e69410399810380138003699810399810380138003004e020d98103,
   0x1020380830203080300138003004e040c403000d408366004d40135008c023,
   0x408384030103aa001300431003200c0038100c80309038080e8008c0830023,
   0x6000da9a8003440d99803962039ac00e000d9280ea694003a500ea000d103,
   0x5003040eaa0043400d9800366000d08366000d9a000d083010e6580399b003,
   0x1aa6aa008d44035008d4043200d0035100d1035480d5403100d40435020c803,
   0x48036a6a80136a9a6820369a080c083aa008c0235040ea8008c010c803100d,
   0x5a68023200c403000e6a6a100d5803a9aa8803000e080da9a80136a6a8023,
   0x18008e08030a0300138203a004d9a100d9801366008c403080da68803668013,
   0x1000e69a100da9a8803000e010c203240e5300ea6aa100da69803a8200c003,
   0x19801366008c403080da6880366004d98023200c403000e008d9a100da68803,
   0x1100c80366100d40135008c403080d9880366004d98023200c403000e66100d,
   0x1200d9804366020d003000e66010d98083200d9a020da68103400c0038043,
   0x18083400d9801366008c08366008d98043040d003200c003802366008d98043,
   0x14043020d003200c003940235010c8035010d40235010c083200c40366010d9,
   0x40038023080d40135008c8035008d4043200c4035008d4043400d40435008d,
   0x15100c20366200d40135008c803100c00380135100d98803000e66100d98803,
   0x14203240e66200d8a0366200d8a03004e080e942035200d4803100c00394403,
   0x16020e010c01366040e668103808369a040e694a03a040e020c023080e5200d,
   0x19402380135010e5040d4103010e008c103080c4039408394083804366020e6,
   0x4403200c013800366010d98013668023020c10365008d4043080e020d4023,
   0x18103008e004da9aa004daa66004eaa008c2036aa8008c080c0438008c203,
   0x15010d98043004ea080e5000d4003020e55003000d5400c003020e010ea0203,
   0x1020c203010c403810366040d42039982038103008e69a080e69a820381036a,
   0x1008c403940135008c10366008d98043040c02366008d98043080d9804366,
   0x15020e80135040e99802366010c103a008c103080d40835020c0135040d4103,
   0x54203020d42035080c083010e008c203100c80366080e66080e020d4083a,
   0x65010e008c103080d4403940235010c40381035008e5008e004d404394203,
   0x4003940435020c1035020d40135008c103080c40399808365008e004d4043,
   0x166040d9801366008c203100d9810366004d98023080c403010c803008c203,
   0x4203100c023200d40835004d4023040c20366020d9801366008c103080c023,
   0x4803004d40835040c2035020d4103080c0135040d4203100d41035004d4023,
   0x54403040d40435020c1035020d4103080c8035010d4083040d40835040c203,
   0x166008c083040d9808366004d98023040c203100c0138003004e020d4403,
   0x540835040c203940435020c1035020d40135008c103080c40366010d98013,
   0x15020c1035020d4103080c4035010d4083040d40835040c203100c0138003,
   0x18083080d42035080c0835100d4403004d44035100c023040c0039420394043,
   0x6010d40835040c0039944035100c01380035080e5100d4403004e000c013,
   0x18003004e040c403000c103940435020c00399800365080d4203004e000c013,
   0x1000c0138083080d5040c00399800366000c01380835040d4203000e66000d9,
   0x165000d4003004e010d400396000d6000c0138083100c00366010d940035,
   0x400366020d98103080d9810366080c403000c103180c04399802366010c203,
   0x1040ca0366040c20366040d98203100c803000c0835080d9808366040c403,
   0x166040c403200c0035140d4083040d9808366040c203100d980835004d4023,
   0x40035080d4403000c103180d41035080c40366010d280d98083080d98083,
   0x44035080d4403200c0035040d4203100d42035100c803000c0835080d4403,
   0x1000d5080c003020e5040d4203000d41035080c003020e010e82035040d4203, 0x5430350c0c0239940838043830354203]

private def cw_26 : List ℕ :=
  [0x1a80136a8008c043a010c2830083010300038103000e0043010e008c000c043,
   0x1004d4023008e66008d98043010d9802366010c043004e090e008d98023a6a6,
   0x4083a010da6a020e8010c0138503020c0838180c103008c103000e66090e5,
   0x1a68023004e140da6802366004d4083940838023010c60394083a5008d98043,
   0x6140d9120d860399410380138503010d980135004d4023008c60399a008d,
   0x1020c50369a010d40235008c013a5010d4043008e8083020e180d4603998013,
   0x18083040e180c10366120d98483008d9848366120c043010d9a010da68083,
   0x1008d408345035020d140c043020e66010d40135008c103940235010c103,
   0x1020c0135004d4023010d40235010c083140d402366010c08386035140d4503,
   0x1980838603020d9802366010c48366804386035120e6448380439a680838603,
   0x1660c0c04350a0d8303660c0c083020d980235010c48366010e180d980439,
   0x10a0d808350a0d8083004d43036040d43036040c023040c00380835090d8303,
   0x18103000e008d40435010d4043004d40835020c023020c003940435020c0835,
   0x1000e66000e020d940835020c013800394083945036040d45036040c0138003,
   0x1801354103000e5020d4103000e008c0439980835000e54103000e040c00396,
   0x10503001306030103040c000e01030203000c08380438008c023000d94003,
   0x408366008d98043010d9a010da68083020c1030c0e010e00130083120e0023,
   0x166004d98023020d402366010c1030c0e66004d98023008d9802366010c043,
   0x54083180c0035010d0c0d40835040c603000c0438013a8083004e180c043,
   0x160c0e84436a66004ea020daa50c0d4603000d43035180c003010e50c0d4043,
   0x408366008e6842365020e010d4083940838043004e180d90c0e660c0e010e6,
   0x18023004d4083a5010d98083020e804369a8083a0043008c083120e008e0603,
   0x169a008d980135020e5020e008c043180c04369a008d4043a5020d4083010e,
   0x59110d8603010d9801365020e008c083120e66801366004d98023008c603,
   0x6008c48366010e5008d4023004e5010d4043008e010e008e180d44234603,
   0x4004e040c1035008d4043110e5180d4603008d4043110e004d4043998043,
   0x140435010c0135020d98083008c0830a0e66804369a020c083a0c0c040e0003,
   0x1020e84438083a8043008305038180c0230203008c203000e5008d4043010d,
   0x1a108e50c0d4603000d43035180c003020e9430366180c0036430366180c003,
   0x1040d98103008c103140e69a020da68103040e860366020ea6940035000c043,
   0x5a5080e8203010c103080c603a008c2035010d98083020d408366020c01366,
   0x410366040d9a040c01366810369a040c023020d9a080da68203008da68203,
   0x1a180c0135010d4083040d4203180e99808366020c04366040d9a040c083,
   0x68103004d45039a180d40835040c503940835020c0435040d4103020c103,
   0x1004da68023040c10366140d4503a040d44839a140d40435020c0835040c503,
   0x6a00130083120e050306030103004e000c013808350a0da020d90c0d98303,
   0x18013860364303a6a6a80138603010d9801366008c08366008d98043040c303,
   0x16180c043020d98013668023010d9a008da68043020c103140e8180c10369a6,
   0x15010d4083120e5020e850366008d98043020ea180d9180d98603008d986036,
   0x1040d44839a140da86035140e9a8603040c0138003660a0da0c0da68303020e,
   0x166020c603040c023040c0039428360c0d98303020e66140da180da68603,
   0x15140c01366008c60366008d98043180c1035140d4503008d98043180d98043,
   0x1000d40435020c0835120d180d9180c0835120d860366180c083004d4503,
   0x18000e0c0c080e00238040e0083004e140e00838080c1038000c004e040c203,
   0x1000e8203010c0439aaa0003a0013020300430083810380836a6a80039aa,
   0x5a080d90c0da080c023660c0da080d40039400383035008d40235010c043,
   0x6008c083180d40135008c023942035080c0235080d4203010c043810394303,
   0x1808381039a6a010e5008d98043000e99a008da6a010c003a004e00838103,
   0x1808394043a120c0435008e5010e040e66008e66010e040e004d98043994023,
   0x144436100c603000eaa8008c0830023050380830603080d980839a120d94043,
   0x19aa54603000e50c0d4603000e004eaa004d44136100d42030c0d48236200d,
   0x181038083004d981039a68103808369a040e6a66004ea040e020c023008c503,
   0x59848366120c04366120d980839a120c043004d98103998103808366040e66,
   0x46035020d40235010c083004e120e010d4043a66004d9a008c083a020c503,
   0x18040c0138a038040e00430403080c023080c0039402346036120e5010d4083,
   0x669a040e66080ea8080e000d98103aa01038000c083860304038008e0203,
   0x68004c100c010c020e080e040d9808399a040e000d980839a6a040e000c043,
   0x19980438003020e004ea100ca03a8100e000da998013a8203aa02038000c103,
   0x1010e69a82039a998013a84036a99a000da68003020e5004e5008e000d4023,
   0x1040e180d40235008d4043010c0035010d40435020c083000c103a100c043,
   0x6080e5180da100d9860368403008d98603684035000d4003020e5000d4003,
   0x1008c103300d40135008c023944035100c0235100d9804366020c403010c043,
   0x18043000d98203998203804369a100e69a100e020c003040e80138020e080e,
   0x1a9a80439402366010c00366010d98083000c103a666080e008d98403998403,
   0x1008e66010e080e66008e65008e010e080e004d980439401394023808382039,
   0x100230a0381030c030043100d981039a240d402394043810394043a240c0835,
   0x5410d9840390036480d4403488366200e200d8c03300c003020eaa8008c103,
   0x16480d48436200d8c03300c0035208d88036240d44436100d8603180d4203,
   0x54c03000c0438013aa80135204d88036240d44236100d180c6035408d9003,
   0x6a080e040c023008ca039aa54c03000d5300c003010e5180d4c03000d4603,
   0x666080e040d982039a682038103004d9a080e69a080e040da682039a998013,
   0x10a03008d989035040e68903020d981039a240d981039a240c083004d98203,
   0x598443140ea004d9884369a220c40366120c503a8008c0830c0309038083,
   0x166040e66040e020d9810399a040e020c013890394503a99882366210c403,
   0x1040e8103280d9888366220c043666040e004d981039981038023020cc03,
   0x1300d40235010c10366008d98043040c0138903808366020e99a004da68023,
   0x4403080d40435020cc035020d4083004e240e5004d4023020d40135008c103,
   0x1668023008da6802369a010c043040e100e0203001301030043300e02038043,
   0x1000e9a68003a220e020e02038280c040c083008d9801366008c083998013,
   0x1240e040e080e66000ea0103a280c1035000e96000e8843948035500d9003,
   0x16020e080e668083a280d484399220e020e66004d98023220e69a008da68043,
   0x19a008da68043240e080e080e66000ea6a6a000ea080e8a03040c08366010e6,
   0x410366020e66040e080e668103a280d484399220e040e66004d98023220e6,
   0x4043080c043300e080e65020e080e5020e8a035020e5040e080e66040e8a03,
   0x1008da68083694203a040c4035040e94103a020d98203a668203a040c403,
   0x1a010da5080e8083100c023080d9a010da68083100da68043694103a020c403,
   0x4103008d98023668043100d9a008da68043100c01366804369a020c40369,
   0x16004d98023080d9802366010c203040d9802366010c20366804369a020c203,
   0x166080d98203008c10366080d98203008d9820366080c043040c023300e6,
   0x1280e040e008d41035040c0835040d4a0364a03040c083004d42035080c013,
   0x166802369a010c203004d9a010da68083080da6804369a020c203008c103,
   0x420366010d9a010c02366808369a020c043080c103300d9802366010c203,
   0x199801366008c10366008d98043040c08366008d98023004d9804366010c023,
   0x140835020c0435040d4103020cc035040d4103004d9810366040c023020ca03,
   0x4023100d4c035020ca03941035040c0835040cc035004d4023040ca0381039,
   0x4203040da680236a6a010c2036a6a80436a9aa8083080c103020e080cc03,
   0x16040d98103020d9810366040c083010e69a004da68023080da6802369a8043,
   0x166020c203008d9808366040c20366020d9a040c203010c103020ca0381036,
   0x401366010d98083080d9804366020c203008c10366010d98083080d98043,
   0x598043040d9804366020c103020c04366008d98043080d9802366010c203,
   0x541035040c043020c043280e5004d4023040d9802366010c103020d98023,
   0x40435020d4083010c0235040d4103004d41035040c023020d41035040c023,
   0x15010ca0381035008e5080d4203040d42035080c103010e080cc035020d4083,
   0x194c035020c90380836941035040c083a040ca03004d40135008ca0394023,
   0x1010ca0381038403040c0135240e5300d240e020da68103280d4c035010c903,
   0x59a008da68043080c01366804369a020c20369a010da5040e8083080c023,
   0x1040c023008ca0399801366008c10366008d98043040c02366008d9a010c203,
   0x16240e5020d4103300d89038083940835020c0135040d4103004d9810366,
   0x140135008c903940235010c90380835008e5040d4103010e040ca03100d4c03,
   0x6020e5280e5008d4043280e040e100c1035220e5300d220e010da68083240d,
   0x166040e010c203040c10366010d98083240d9808365010e040ca03100d94903,
   0x1004d980835040c60366020d98103180c023080d98083998083802366040e,
   0x1004e020d44835010d140c20366080c0835010d4083140d980435020c503,
   0x4503a008c004e220e010da50c0e8083aa0083240c080c300c040c0138003,
   0x1040e5010d40435020c083000d40835020d4103040c003040e020e080c043,
   0x180438203008d98023998043820365000d4003020e010e54043000d5020c003,
   0x1a5004e94023a180e8023004e280d40135008c503a666008e080d9802399,
   0x188839a5140e801369a004da5140e8023008cc035180e998603a008d98603,
   0x18103008e010e8040e0403300c10366210d8c0366004e280d4083940838013,
   0x4023280e0103820366040d98103004e5010e5020e040d4043946035180c083,
   0x4083020e080e6a5000ea010e0203802369a000e8010c020e02038010c083,
   0x19a80839a9aa000e8004e010382038023020d40235010c043940435008d4043,
   0x401366080e5010e66020e080e004d40235010c083940435020c10382039a,
   0x666020e890366020e66040e080d980839401399802381038203004e300c043,
   0x18203004e300c04366040e6890366080d940838203004e300d4043940838103,
   0x490380839981039a240d9820366080c0138c0366040e6890366080d94103,
   0x16008c01366010d98043008c083280d9802366008c01366010d98043008c083,
   0x1801366008c043240e66004d4023300d980235004d4023010cc03010d980236,
   0x1008ea8043004c020c008e040e100cc035300d4c03008d40135008c043280d9,
   0x199810366040c0438043004e6a6a010daa5180d4c03000e5180d98c03000e,
   0x420366008e940135008c043a020e5008e5040d4103010e010d41035040c023,
   0x166010d941038043008e66004d9a008c08366802369a010c083010e040ca03,
   0x5404366010c023020d404366010c02366020d98083010c083010c9038083,
   0x4023240e5300d40234c03010d40234c035010d300c043008d40235008c013,
   0x68083240d4c035300c0235300d4c03008c0135004d4023010d40235010c043,
   0x181038203180c08394a035008c88394a035010c88380436940135008c043,
   0x1010d98083140c10366010e66020e080c60366010e66020e040d98083994023,
   0x1010c013940435010c023802382038403300c103004e000d980235010c48366,
   0x65004d4023280e5300d4c03008d4043280e040e080da68103998013940435,
   0x1940438103280c203668083940139402381038403300d490394a0349038083,
   0x16040e5004e5008e080e100cc03040d9804366020c9035240e5240e020d4023,
   0x1240d9808366040ca03080d980839981038403300d98083994a03810382036,
   0x1008c103000e5120d4503040d98203180d9810366080c603020e66010d98083,
   0x1010d98083100cc0366010d9981038083080d98083666080e040c403300c103,
   0x1010d98083100cc03040d49035010d240c0235020d280d40834a03010c20366,
   0x1240d4903004d4a035280c023080d9802366010c403300d9802366010c20366,
   0x166080d98403300c0835220d4903080d98403300d9820366100cc03020c0135,
   0x40138003004e020c1035010d46035180c083020d48835240c2035100cc03,
   0x541035040c0839450364603080d98203040d9850366180c20369a080c103,
   0x400394083945035180c20366080c1035140d4603080d98203040c0138003,
   0x546035180c083004e000c01380435020d40835020c0135040d4103008c103,
   0x1000c0138103080c003020e5010d4083000e65020d4083004e000d404394083,
   0x54103000e66000d98003004e020d41035080c00399800365080d4203004e,
   0x18083080c00365000d4003004e010d400396000d6000c0138083040d4083,
   0x59802366010c1035000e5800358003004e010d5040c00399800366000c013,
   0x1980038203000d400396000e040d98003999801380038203000c08380438013,
   0x1000c083804399810366080c00366040d98203000c0839940038103580039,
   0x166008e65010e008e004d40035000c083941035080c0035040d4203]

private def cw_27 : List ℕ :=
  [0x194083802380138243a8040c000e0103140c000e020c0838008c203000c023,
   0x1020c023010c483210e8004c080c240c300c0038040c1035004e99802394083,
   0x1010c02369a020da9a8083004da9a80835040ea5000e5000e0c0d4003a040ea,
   0x4043008c02366020d9a020c02369a020da68083010c043140c48366804369a,
   0x1300d460364603010d9180d98603010c0136460366180c04366180d98603,
   0x1280c023004d9804366010c023240d9804366010c01366010da68043008c023,
   0x1000e8023a808300138303a00138103120daa0203180d4a035280c0235280d9,
   0x1110e66140d86035004d0c0c283660a0c4438013810364283a9a680439a9a5,
   0x1108e69a0c0e6a090e0c0e048306030003004e020d42434423a50a0d4283,
   0x18240c300c120c210e0603004c240c300c003644836180d4283090d98243,
   0x1882394023a5800358003010e82035800358003010ea180e044300138603,
   0x6008d940438043180e5008e66010e010e120e180d4d036040d8903998103,
   0x140135008c9035008cc035008d140c4835180d4603008d4043120c843994023,
   0x169a004da9a8023010c203300c003944239424383039a6a0c0e120daa180d,
   0x5a6801369a008c6035140e99140e80236a6a8043180c043040c88369a8023,
   0x1944835120c8438023644839984838043180c023040da6860369a180c023,
   0x1180d986035208e5110e180c01365210e004d4483944838023180d44834843,
   0x66430366004d980230c0c083660c0d9801366008c303020c44369980138103,
   0x166008c01366010d98043008c043240e020e00130403000c0138103280c003,
   0x1020e82035220d4883004d9801366008c023240e66004d98023008d98023,
   0x6010c0138a03010c1038023100c00366010e945035140c0135140d9140c023,
   0x1008d9801399802366008c0138a0366008e5080e66080e010d98203998203,
   0x1004d40434a035010d4083280c023040e5240e66004e280d49039980138a03,
   0x41038023010c403100c0039a6820366020e5240e64903808380135280d4a03,
   0x166004d98023008c2035020e5020e008d980135010d4083040e5010d4083,
   0x181038023500c003004e040c20366040d9980138203080d4043940438013,
   0x1a000d42035080c0839981038603aa0003020e8100ea0043080c020c0138a03,
   0x19aa6aa000daa8000c08380238403a80236a944035100c0839981038c03a,
   0x598403a99800366000c04399a000d9a000c04380139a6a000da9aa000c083,
   0x180238010c100c023a010da6800369a000c103a004304030023a0083080c083,
   0x1180e998c03a000c083998603a69a280e6a300e800366140e6a180e8000c083,
   0x18603080e8020e00138023a00230003010380438083100d4603a5300e80035,
   0x185035000d4003008e5800354023000c04366000d401366008c003010c013,
   0x1008e8403a02038004e010e8010c003040e69a020e94013940235008c013,
   0x1040ea6a668003a8203a0103a80138023694403a080e94013a5000d5008c003,
   0x1a69a80039a9aa800380138c03100e8040ea004e008c00369980138023a66,
   0x1004e004da66004e008e99a040ea58003a66000e66000e004e280d948038003,
   0x1000c08380238043668003668003040e69a000da68003040e008e66004e9a6a,
   0x59980138043000c08399802369980138043000d998013804369980138083,
   0x1100c013a5800358003020e66000d98003020e004e66004d98023000d98023,
   0x19402380435008e66010e020c403a8043080d9802366010c40366008d98043,
   0x1a5008e80235008e944035100c043a010c103010e6a5100ea008d4403a94013,
   0x6040c04365080e040d42039982038103010c0138a039a6801369a8023040d,
   0x65010d4083280e040e66240d98903020d9890366240c083008e66040d94203,
   0x11803a1803000e8200ea004302030083020e008c2038010c803600d40234a03,
   0x5a69103080da68403600da6820369a100d803020e66000ea8040e480e1403,
   0x4203694003a200ea00430203010d98a0368c03a694083a004ea300d99083,
   0x1004e66008e200ea020c203020c08394803a9940238803a802369a200ea0043,
   0x180236a6a010c203010da6a008da94803a8043080da998803a804366200ea66,
   0x166080e66080e040d982039982038103010c043801369a004da6a008c20369a,
   0x59810366040c02366040d98103010c04399420381035080e66080e040c023,
   0x666020d98083008e9a6801369a008c10369a008da6a010c103010e81038023,
   0x166004eaa020d4003aaa0103100c023040cc03008c2038010c403480da68103,
   0x169a8083100da9a80436a6a8083100c0136a6a020da998083a8103100daa,
   0x16a020c403008c103300d9a008da68043080da6804369a020c203020da68043,
   0x1020d98023668043100d9a008da68043100c01366804369a020c40369a010da,
   0x16080c01366080d98203008c083300c01366004d98023080d9802366010c203,
   0x1004d9820366080c023020cc035280d9280c10364a0366280c103010d982036,
   0x166010c20366008d9a010c203004e280e040e008d41035040c0435080d4203,
   0x54a03940434a03810394083941035040c0138a0399801366008c103998023,
   0x1080c01366020d98103100d9808366040c403008cc03280c043040e008c403,
   0x166010d98083080d9804366020c203004e600d9804366020c20366010d98083,
   0x15100d40435020c403008cc03280d9802366010c10399804366020c2039403,
   0x1300ca03008d41039420394035080d4203004e600d42035008d4043080c013,
   0x1004d4023300ca0366500d41035040c01398035040d4103004d42035080c023,
   0x1808380135280d4a03004d58034a035500d600d280c023040e66500d98035,
   0x1240d98083a5004d4023040e8403300d98083a280d9808394903958034903,
   0x5981039981038023500c0036940135008c083a080da5004d4023040e8203,
   0x1100d20366040e66040e008d40135008c20399802366010c2038043200d803,
   0x1810399810380235004d4023080e5300d9300c02366300d98c03010c2038043,
   0x1a100cc0368a035020e66020e004d40135008c103940235010c1038023100d9,
   0x1600d408394083802366004d98023010c403500c0039a6820369a080c90369,
   0x598023010c4035040e5040e010d9801365010d4083080e008c083200c803,
   0x1080d410394103804366004d98023020c403100d1035020e5020e008d98013,
   0x1020e5020e008d9801366008c043100c4035020e5020e008d9801366008c043,
   0x59820366100c403300d98203280d404394043801366004d98023008c2035,
   0x598c0366300c023480c003004e020d9810366080c20366040d98203080c883,
   0x18c035040e5080e300c043080d1035020e5020e008d4103941038043100d803,
   0x1300d9180e240d98c0366300c01366300d98c03008c20366300d98c03008d9,
   0x580366300d98c03008d203000d460364603040d460364603040c883668203,
   0x164c0366300c02366300d98c03010c203440d9408380235040e5040e010c403,
   0x15180c103220d98203300d4603890364c0366300c01366300d98c03008c203,
   0x1100d8035300d4c03008d4c035300c043080d203000e5180d4603040d4603,
   0x54c03020c203080d08366008d40135008c043080d980435004d4023020c403,
   0x54c03010c203080d4c035300c0235300d4c03010c1035300d4c03010d4c03,
   0x54203300d4103240d4c035300c0135300d4c03008c1035300d4c03008d4c03,
   0x59a008c203000c0138083140d46035180c0835180d4603040c1035040c843,
   0x1000c0138083040d41035080c0039410366004d98023080c00366040d98013,
   0x59801366008c20366008d98043080c90366008d98043100cc0366008ca03,
   0x1240d9802366010c403300d98023280c00366040d4103120d98203180d8503,
   0x4a03000e5040d4103120d4203180d850366004d98023080d9802366010c203,
   0x1300d4023240c003004e010d4443460345035080d4203220d4403300d4203,
   0x1000d40834443460344835180d4603004d46035180c023040d4103220d4203,
   0x15120d48434c034903000e5110d180d120d41035040c8835080cc035008c903,
   0x540135008c023080c0039a66004e000da66004e000c0138103280c0038043,
   0x400366240d8c0366004d98023480d98023600c003004e040c2035040d98013,
   0x4c035080d4203440d4403600c0039989036300d9801366008d20366008d803,
   0x148836300d4c035300c0135008d10366008d803000c01380835040d220d4203,
   0x54c035040d420d4203600c00399220d8c035004d4023440d4023600c0036,
   0x1000d46035240d300c003004e020c10354103000e66000d98003004e020c503,
   0x1280c0039400395300c00354c03000c013804354c03000e5180d49034c03,
   0x1400395480c00355203000c0138083080d400395080c00354203000c0138083,
   0x40038020c0838303004d9802366010c10366010c50365000d4003004e010d,
   0x180230c0ea0043802369a000ea8020e0043040e020e008c020e020300038603,
   0x1010e008c1039a94303a80439a680039a6a000e004da6a000e6a9aaa8003,
   0x181038083940835020c023940835020c02380135040d4103010e66040d98103,
   0x16004ea080cc03080c043008e00130083040e001304030c03000e080d410399,
   0x1810369a080cc03080d9300e66300e020da68103300d98c03998c0381036a6,
   0x4c0365300e040da68203300c203010d94c03808369a040cc035300e64c03,
   0x4203020c0438903010d9808366040cc0366040d98203300c20366020d98103,
   0x5a68043080da6804369a020c203020da6804369a8083080da6a020da9a8103,
   0x1020c20369a300da68c03020da68c0369a300c103080c083010c103668023,
   0x166300c04366300da68c03020c203020d98c0369a300c04369a300da68c03,
   0x16300d98c03020c203010c02366300d98c03008d98c0366300c043080d98c03,
   0x1300c043080c04366300d98c03008d98c0366300c043080d98c0366300c0436,
   0x4043008e240d4c0364c03004d9300d9300c023080d9300d9300c02364c0366,
   0x15300d4c03080d4c035300c203010c023040d42035080c04366080d98203,
   0x6020e8103080c083010e8023020c10386035008d4023004d42035080c043,
   0x1804369a8083080c08369a010da5010e8083080da66010e808366010e994103,
   0x408366008d98043080d9804366020c203020c043a69a008da68043080da6,
   0x1820366040e66040e010d4023a5010d42035080c043008e80135080d4203,
   0x1140c04366008d940438023004d9408380435020e5020e010c023020c103,
   0x166004d98023010c083941035040c01366008c50366040d98103008d98043,
   0x54023020c10399804366004d98023020c1038023280c003944835120c023,
   0x65240d4903010d40435010c0135020d4083008c083040e008c2035010d4013,
   0x185035008d4043020e5008d40135008c043020e004d40435004d4023020c103,
   0x1000e040d9810365020e004d41039981038023080c003830365020e040d4083,
   0x1004d98023040d4023140c00399810360c0d9801365040e008c20366008c603,
   0x19801380039a66004e000e080da65040e004e000e180c00380435020d828366,
   0x15000e54a03000e080d5080c0038603000e58003998003810366000e0c0d9,
   0x18483001300238180c10300038080c0038020c023020c60366040d40038303,
   0x699a000da68003010e8243aa8040e000c060e001300830023a010e01030013,
   0x19418399801380835060e65000e004e020c013a69a808399800366000c023,
   0x1004da5040e808366040e99801366004d98023008c103a020c023080c603,
   0x18023668043140d442394443804381036a6a040c42369a010da5020e8043,
   0x1110e66110e004e5040e940235008c0135010d4043008c103a008e180d94423,
   0x1010e66080d98203020d98203668203020c0138503008e8023080c003810366,
   0x1004e94043942035080c0835080d98203020c01385035180d82035180d8203,
   0x1460366180c01366180d98603008c103000e69a040da94483a80135140d4503,
   0x199848394023940435010c01384838023a00038203000e020d430350c0c0836,
   0x669a680138003810366180e66008e66010e300d9802399a010e300c0138003,
   0x15040d4203000e5080d9801366008c403000e080c0039946035180c0138003,
   0x1010e66300d98c03010e004e000e080c0038043004d400395080c0038103,
   0x19980039998013800381035180e64c0366300c013800394023a5300d4c03,
   0x180038203000e010d40039400381035020d4103000e5040d4203000e080c003,
   0x1000e080d6000e180c0030c0c043010d9810366080c00399400381035800399,
   0x15000e280c403000d981035000e5000e080c003180d981035000e0c0d400396,
   0x6120d981035000e140c20366140d400381035000e240d400395600c0038203,
   0x1810366080c003180d9810360c0d982035000e180c0030c0d982836020d4003,
   0x580836120d981036140c20366140d81036240d982035000e280c403000d9,
   0x18a03100c0035040d98203000c6035040d830366080d8603000c303008d4283,
   0x143035080d8603000c3035020d84835040d8503080d45036040d890366080d,
   0x5120d41034503080d41036240d42036280c403000d41035080c003180d4103,
   0x15040c1035040c30366040d98203080d98203180c0038083020e0c0d4083,
   0x1000e5040d0c0d42035040c603000e010d410343035080d4103180c00394083,
   0x1000e5020d98103040d9810366080c203000e020c023020c603542034603,
   0x1004d41035080c003941035040d4203080c00380835040d408366040c203,
   0x1010c04354203000e5040d4203000e010d41035080c003941035080c0038043,
   0x10c0d42035040d240d42034a03100c00354203000c603542034603000c303,
   0x5400346035000c3035000d4003180d40030c0c02354403000d4003180d4003,
   0x540135010d4043008c0430c0d40235010c043818366008d98043010e8103,
   0x58a03000d41036140d982036280c003020e010e008c203000d40135008c023,
   0x65020e010e5140d42034a03000d45035080d280c003020e5040d140d4203,
   0x546034303008d9801365020e008c043180d40839408380438303004d4083,
   0x1060d98023a040d430350c0c02366004d98023010c60366010e0c0d46034303, 0x540135008c3036]

private def cw_28 : List ℕ :=
  [0x1808354203000e66000d98003004e040c403000e010e0023100c003008c203,
   0x598043080d9804366020c403000e66010d98083080d400396000d6000c013,
   0x666080d98403000e65000e080d6000e66000e100c00380438603004d98023,
   0x54403000c6035040d4203100d42035100c803000d42035100c003180c023,
   0x1180c02395100c003942035100c003804386035100d42035100c803000d4203,
   0x1020e8023100c0035004e5008e0c0d98023a080d40035000c6035000d4003,
   0x1008c303660c0da820369a180da5020e8603004d4083a54403000d5100c003,
   0x165000e080c0039400394003810366000e66000e080c00380438023010c003,
   0x5a6802366008e654203000e008e004d5080c003941035080c0038043998103,
   0x401366010e66010e008c203000c01366801369a004da5010e8023008c003,
   0x1000d90c0d81836810366180d404383035008e5010d4043004e180d40438303,
   0x150c0d060da040d9860360c0d9860360c0c01369a008c203]

private def cw_29 : List ℕ :=
  [0x1a00838203008e8010e004e000e100c0038083040e008c203000c283040c013,
   0x1300d4a039a200d9500e6a400c0035280e6a200d994039aa400c003020e8403,
   0x1400c0036460364c03200d98c0366600d003000c043a69a000da6a000c083a,
   0x16100e99801366008cc03668023100e804399180d9300c80366300d99803,
   0x6694403a010e64c036100e99801366008cc0366008c403a020e080d98c03,
   0x19a66004e000e080da5008e5008e004e000e66008e9a5010d4043008e8043,
   0x196000e100c00380435000e58003820366000e66000e100c00399980138003,
   0x1010d42035100c003942035100c0038083040e66080d98403000e66080d4003,
   0x1010c083a040d402366010c08399802365000e010c08380135000e54403000e,
   0x1080c0838303004d9840366100c08399840366100c0838023080c0036940235,
   0x598183681035100d4403010e5080d4203020e0c0d44035100c0439420366,
   0x400380435040d4203000e5040d98203000e020c0838023010c003060c183,
   0x6008d40235010c08399802366010c083801366010d98083020e5000e54203,
   0x1942035080c04380135080d4203010e5080d98203010e008c023000d94043,
   0x10c0c0135010d4083020e5010d98083020e008c103000c24365008e004d4043,
   0x6008d40839980838043180c103000d41839a020d40435020c3035010d4083,
   0x581835008d40430c0d8183004d98303660c0c023180d4043944035100c043,
   0x18023080c0030a0c1035060d030d41830c0d4023940438303020d40234303,
   0x598303660c0c0135100e5100e008c203000da6810365008e004d404394043,
   0x19801366008c023000d9802366004d940438023010c003060c1836418368103,
   0x59802366010c603040c00366020d430350c0c01366008c103000c24366004d,
   0x15030d41830c0d98303020d4303418350c0d060c0136430364303008c603]

private def cw_30 : List ℕ :=
  [0x1100c00350c0da080d9860366180c0135080e5080e008c403000c023080c203,
   0x166008d9801366008c043000c0230c0d43036080d9180d98603004d98023,
   0x15180d0c0d46034303004d98023080c003004d401366004d98023008c003,
   0x198023080c0030a0c1035060d810350c0d4303004d98023080c0035060d8103,
   0x15008c00354043000c183060d41836040d401366008c203000d981035004d,
   0x54303020d401346035008d180c103000d40835004d4023040c003090d4013, 0x54303]

private def cw_31 : List ℕ :=
  [0x59860366180c0135040e5010d4083040e008c403000c043080c023080c013,
   0x1010c003010c30350c0d820366180d98603004d98023100c0036430368203,
   0x401366008c203000c02366004d9801366008c023000d9802366004d98023,
   0x15060d810350c0d4303004d98023080c0035060d81035180d0c0d46034303,
   0x14603004d98023100c00350c0d82036460364603004d98023100c003008c203,
   0x540135008c023000d402366004d98023010c003008c30350c0d82035180d,
   0x15060d81035004d4023080c0035060d81035004d98023080c003004d4013,
   0x15060d81035004d98023080c00366040d401366008c203000c283040c013,
   0x4003540135008c103000c2435004d40135008c023000d5010c003060c183,
   0x55004d4023080c0030a0c10350c0d4303020d401346035008d4043180c103,
   0x400354103000c24354023000d4003060c1835060d81035004d4023080c003,
   0x1100c0035080d40135008c403000c023080c2035020d46035008d180c103,
   0x1000d5004d4023080c003004d5008c00354043000c0230c0d42035004d4023,
   0x5400342435000d060c18354203000d40030a0c103540135008c203]

private def cw_32 : List ℕ :=
  [0x18003004da66801380036940239402380138003008c103040c023008c047,
   0x4303000d98003050d9980138003666004e000c183020d99801380036998013,
   0x4183020d9800366000c01366000d9980138003008c103040d41835004d4023,
   0x56000c01366000d98003008c103040c01354303000d4003050d9800358003,
   0x15000d4003004d40035000c023040c1035000d050d6000d4003060c08358003,
   0x400366040d9801366008c203000c043040c023040c027004d41435060c083,
   0x540135008c103000c02354023000d5010c003010c18366040d40135008c203,
   0x4203000d41035004d4023080c003008c1035020d40135008c103000d4083,
   0x1020c01354103000d5004d4023040c003004d40035000c023060d5004d4023,
   0x4007040d40035000c0c35000c08354083000d4003030d5004d4023040c003,
   0x40235000d4003010c303540135008c403000d5004d4023100c003010c203,
   0x1000d5080c003008d40035000c043041c10354203000d5004d4023080c003,
   0x50a0c103001d40035000c0135000d4003008c1835000d4003008c08754203,
   0x541235030c0c35050c0475000d050d4183021c0835000d090d4183060d4003,
   0x1000c083004d401341835008c1035008d060d40035000c043040c023040c027,
   0x5060d021d40234107040d402343035010c203001c1035030d4003020d40c35, 0x15011d4087020d418350a0c103001d4013]

private def cw_33 : List ℕ :=
  [0x5a65000e004e008c023021c1435009d80475008d4023004e001da021c183,
   0x18013800766011d98013808765010d4043004e004e001c023020d9980138013,
   0x4143021d40276011d80075009d80475040d4103004e001c013640476021d9,
   0x4083641236050d9050da060c083011d9048d40135008c123004d9980138023,
   0x16001c1235041d048d40134143011d40135008c243001d404766004e001c143, 0x15041d044d4123009d40134223001d4027]

private def cw_34 : List ℕ :=
  [0x5011d028d4047030d40075001c08340476021e020d980839a6808380138087, 0x54027]

private def cw_35 : List ℕ :=
  [0x166004e021d41235021c1835011d021d810781035040e66040e004e041c003, 0x15030d8083]

private def cw_36 : List ℕ :=
  [0x1040c14300130183024302830103000e8040c004e01038103000c047008c023,
   0x196000e020e8020c0830023a0043a0043004e010c000c103002300038020c,
   0x598013668023020c043a8004e010d98043a5000e95008c003a004e010d4003,
   0x102030043010c080e0043004c008c043000da69a004e008e69a010e998083,
   0x4113668003668003088c203994023800365010e000c1238243a8020e0383,
   0x54003940038103a668003a00138103040e080c02365140e000d943038003,
   0x1010d90e0d980138083020e69980138083838366020e94003a5000e80138083,
   0x18103a008300138203001380435020e60e0d9808366040c1038203643436,
   0x1008c083080e660e0d410382035020e6838366040e080c043998013998023,
   0x6004d42035080c0235080d4203010c04366010d9a010c01369a020da68083,
   0x1080e660e0d41038203a66004d98023060d980238103a0013820300138023,
   0x401380235080e66080d98203004e008e5080e5080e008d9801369a008c043,
   0x100030303040c20366004e65040d4103004e008d4103941035040c0138023,
   0x15110d120d1c0da140e8013800350a0ea0003004e010daa008300038020c203,
   0x4004e020c0030a0d9804369a004d9801365140e008c023020c0039a94503a,
   0x680438008c023040c003942234283a65040e004d9410380230a0e8023a0003,
   0x15140d4503010e80438013644436140e942039420380135080e5080e008c503,
   0x5a69a004e000c0138043699980238013808366008e69a008e004da680439a,
   0x18003004e020c403000d404366004d40135008c023020c0039a6680138003,
   0x15004d98023008c103000e69408394083801380035010e9980839980838013,
   0x4103000e699801380036940839408380138003004e020c60366020d98013,
   0x1004e000d470394e035380c0138003004e010d408366004d40135008c023,
   0x1000e666004e000d9980138003004e010c2035010d4083000e65380d4e03,
   0x199800366000c013802354083000e66000d98003004e010c3035010d4083,
   0x1004e000c013666004e000da66004e000c023080c083000c183020d5010c003,
   0x16000d6000c023040c0435020d4103000d41035080c003080d9980138003666,
   0x1000c01366000d98003008c403020c203000d40035000c1035800358003004d,
   0x1004d6000d6000c023100c0435020d4103000d41035080c003100d9800366,
   0x540035000c023080c043040d40035000c403540134c03000d5004d300c003,
   0x541035040c0235080d4203010c003050d42035080c0235080d40035000c013,
   0x54203008c1035100d4403008d42035080c0430c0d44035100c043080c003,
   0x15000e808380838004ea004e00238000e80038020e050c060c0835060d4203,
   0x16004e000e80038103040e65008d4023004e000e998113a6414368043998183,
   0x540035000c0c3a66000e80c3050d980039942038003808369a000e58003a66,
   0x15000e580038083020c0a3694003a020c0c365000e010e66000ea030c123,
   0x16040e681236a060e020e5028d40c3010d400341435000d060c083040d98043,
   0x16010e5004e5008e020e020d41035040c08366020c11366020c143681836,
   0x15060d4183010c04366010d98083020c103010c003aa020c0138107000d40c3,
   0x15008c0835008d4043020c0235008d9802366010c043040d41835060c023,
   0x15010c04399a010da68043004e008c103041c10369a808366060da020e94013,
   0x40875004d4023010c007808365040d4103008d41035040c023004e004d4023,
   0x5980135001e5011d021d80078023020c1835011d4023001e5008d041d4043,
   0x15060d050d061c0435050d4143004d060d414341835004d060c023020c087,
   0x40c366010d40135008c083021c08366010d98043004e021d412341434187,
   0x166010c0138107000d980835050d80439980838103000c0475008d011d4043,
   0x140235008c01380875008d021d4043060d40875021c0435020c107040d98043,
   0x1040d980138107000d40c36020d9060da040c003011c0135030d4087020d,
   0x1041c0035020d41836040c003011d40c35021c0836021d41436060d40874107, 0x540836021d41835041c10366004e]

private def cw_37 : List ℕ :=
  [0x6040c0835010d41035040c043004d9808366020c023040c107000e008c043,
   0x15010c023020c0875008d021d40434107040d41835060c043941075041c083,
   0x58103020d401366008c103041c003940475021c08366020c0435004d4043,
   0x5410366040c083000c047004d40835020c0435020c0875021d4107040d4183,
   0x15020d4083008d021d41035060d4107040c0435004d4023020c107000d4043,
   0x540875040d4103010d041c00354083000c047]

private def cw_38 : List ℕ :=
  [0x54003009c0135011d40834087000d4043404766020d8087000c023008c013,
   0x540279400380235000d4003009d5020d021c003]

-- Section 9. The step proof: the top of the search tree is replayed, the subtrees are checked by `chk`.

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2.H2 := by
  refine ⟨127, fun n hn hS he h4 h1202 _ _ hforced _ h19 h11 _ _ _ => ?_⟩
  exfalso
  obtain ⟨P, m, C, hP, h5P, E, h5d, h313P, h157P, h79P, h313lock, hin, hout⟩ :=
    base hn hS he h4 (by omega)
  have h3P := hin 3 (by norm_num) (by norm_num) (by norm_num) (hforced 3 (by simp))
  have h7P := hin 7 (by norm_num) (by norm_num) (by norm_num) (hforced 7 (by simp))
  have h19P := hin 19 (by norm_num) (by norm_num) (by norm_num) h19
  have h11P := hin 11 (by norm_num) (by norm_num) (by norm_num) h11
  have hf := frame_holds hP h5P E h5d h313lock [19, 11, 7, 3, 313, 157, 79] [5] [19, 11, 7] 2 1
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl <;> assumption)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hf := extend_holds C hf [] 9 (by decide +kernel)
  have hf := extend_holds C hf [] 13 (by decide +kernel)
  by_cases h_13 : 13 ∈ P
  · have hf := incl_holds hf 13 h_13 (by decide +kernel) (by decide +kernel)
    have hf := extend_holds C hf [] 25 (by decide +kernel)
    have hf := extend_holds C hf [] 31 (by decide +kernel)
    by_cases h_31 : 31 ∈ P
    · have hf := incl_holds hf 31 h_31 (by decide +kernel) (by decide +kernel)
      have hf := extend_holds C hf [] 37 (by decide +kernel)
      by_cases h_37 : 37 ∈ P
      · have hf := incl_holds hf 37 h_37 (by decide +kernel) (by decide +kernel)
        exact up_kill C hf (by decide +kernel)
      · have hf := excl_holds hf 37 h_37
        have hf := extend_holds C hf [] 43 (by decide +kernel)
        by_cases h_43 : 43 ∈ P
        · have hf := incl_holds hf 43 h_43 (by decide +kernel) (by decide +kernel)
          exact up_kill C hf (by decide +kernel)
        · have hf := excl_holds hf 43 h_43
          have hf := extend_holds C hf [] 61 (by decide +kernel)
          by_cases h_61 : 61 ∈ P
          · have hf := incl_holds hf 61 h_61 (by decide +kernel) (by decide +kernel)
            exact up_kill C hf (by decide +kernel)
          · have hf := excl_holds hf 61 h_61
            have hf := extend_holds C hf [] 103 (by decide +kernel)
            by_cases h_103 : 103 ∈ P
            · have hf := incl_holds hf 103 h_103 (by decide +kernel) (by decide +kernel)
              exact up_kill C hf (by decide +kernel)
            · have hf := excl_holds hf 103 h_103
              have hf := extend_holds C hf [] 109 (by decide +kernel)
              by_cases h_109 : 109 ∈ P
              · have hf := incl_holds hf 109 h_109 (by decide +kernel) (by decide +kernel)
                exact up_kill C hf (by decide +kernel)
              · have hf := excl_holds hf 109 h_109
                have hf := extend_holds C hf [] 127 (by decide +kernel)
                by_cases h_127 : 127 ∈ P
                · have hf := incl_holds hf 127 h_127 (by decide +kernel) (by decide +kernel)
                  exact up_kill C hf (by decide +kernel)
                · have hf := excl_holds hf 127 h_127
                  have hf := extend_holds C hf [] 151 (by decide +kernel)
                  by_cases h_151 : 151 ∈ P
                  · have hf := incl_holds hf 151 h_151 (by decide +kernel) (by decide +kernel)
                    exact up_kill C hf (by decide +kernel)
                  · have hf := excl_holds hf 151 h_151
                    have hf := extend_holds C hf [] 301 (by decide +kernel)
                    have hf := extend_holds C hf [] 379 (by decide +kernel)
                    by_cases h_379 : 379 ∈ P
                    · have hf := incl_holds hf 379 h_379 (by decide +kernel) (by decide +kernel)
                      exact close_chunk C 60 cw_0 hf (by decide +kernel)
                    · have hf := excl_holds hf 379 h_379
                      have hf := extend_holds C hf [] 439 (by decide +kernel)
                      by_cases h_439 : 439 ∈ P
                      · have hf := incl_holds hf 439 h_439 (by decide +kernel) (by decide +kernel)
                        exact close_chunk C 118 cw_1 hf (by decide +kernel)
                      · have hf := excl_holds hf 439 h_439
                        have hf := extend_holds C hf [] 571 (by decide +kernel)
                        by_cases h_571 : 571 ∈ P
                        · have hf := incl_holds hf 571 h_571 (by decide +kernel) (by decide +kernel)
                          have hf := extend_holds C hf [] 607 (by decide +kernel)
                          by_cases h_607 : 607 ∈ P
                          · have hf := incl_holds hf 607 h_607 (by decide +kernel) (by decide +kernel)
                            exact close_chunk C 120 cw_2 hf (by decide +kernel)
                          · have hf := excl_holds hf 607 h_607
                            exact close_chunk C 108 cw_3 hf (by decide +kernel)
                        · have hf := excl_holds hf 571 h_571
                          have hf := extend_holds C hf [] 607 (by decide +kernel)
                          by_cases h_607 : 607 ∈ P
                          · have hf := incl_holds hf 607 h_607 (by decide +kernel) (by decide +kernel)
                            have hf := extend_holds C hf [] 619 (by decide +kernel)
                            by_cases h_619 : 619 ∈ P
                            · have hf := incl_holds hf 619 h_619 (by decide +kernel) (by decide +kernel)
                              exact close_chunk C 110 cw_4 hf (by decide +kernel)
                            · have hf := excl_holds hf 619 h_619
                              have hf := extend_holds C hf [] 991 (by decide +kernel)
                              by_cases h_991 : 991 ∈ P
                              · have hf := incl_holds hf 991 h_991 (by decide +kernel) (by decide +kernel)
                                exact close_chunk C 104 cw_5 hf (by decide +kernel)
                              · have hf := excl_holds hf 991 h_991
                                have hf := extend_holds C hf [] 1039 (by decide +kernel)
                                by_cases h_1039 : 1039 ∈ P
                                · have hf := incl_holds hf 1039 h_1039 (by decide +kernel) (by decide +kernel)
                                  exact close_chunk C 84 cw_6 hf (by decide +kernel)
                                · have hf := excl_holds hf 1039 h_1039
                                  have hf := extend_holds C hf [] 1213 (by decide +kernel)
                                  by_cases h_1213 : 1213 ∈ P
                                  · have hf := incl_holds hf 1213 h_1213 (by decide +kernel) (by decide +kernel)
                                    have hf := extend_holds C hf [] 1279 (by decide +kernel)
                                    by_cases h_1279 : 1279 ∈ P
                                    · have hf := incl_holds hf 1279 h_1279 (by decide +kernel) (by decide +kernel)
                                      exact close_chunk C 118 cw_7 hf (by decide +kernel)
                                    · have hf := excl_holds hf 1279 h_1279
                                      exact close_chunk C 108 cw_8 hf (by decide +kernel)
                                  · have hf := excl_holds hf 1213 h_1213
                                    exact close_chunk C 116 cw_9 hf (by decide +kernel)
                          · have hf := excl_holds hf 607 h_607
                            exact close_chunk C 34 cw_10 hf (by decide +kernel)
    · have hf := excl_holds hf 31 h_31
      have hf := extend_holds C hf [] 37 (by decide +kernel)
      by_cases h_37 : 37 ∈ P
      · have hf := incl_holds hf 37 h_37 (by decide +kernel) (by decide +kernel)
        exact close_chunk C 128 cw_11 hf (by decide +kernel)
      · have hf := excl_holds hf 37 h_37
        exact close_chunk C 122 cw_12 hf (by decide +kernel)
  · have hf := excl_holds hf 13 h_13
    have hf := extend_holds C hf [] 25 (by decide +kernel)
    have hf := extend_holds C hf [] 31 (by decide +kernel)
    by_cases h_31 : 31 ∈ P
    · have hf := incl_holds hf 31 h_31 (by decide +kernel) (by decide +kernel)
      have hf := extend_holds C hf [] 37 (by decide +kernel)
      by_cases h_37 : 37 ∈ P
      · have hf := incl_holds hf 37 h_37 (by decide +kernel) (by decide +kernel)
        have hf := extend_holds C hf [] 43 (by decide +kernel)
        by_cases h_43 : 43 ∈ P
        · have hf := incl_holds hf 43 h_43 (by decide +kernel) (by decide +kernel)
          have hf := extend_holds C hf [] 61 (by decide +kernel)
          by_cases h_61 : 61 ∈ P
          · have hf := incl_holds hf 61 h_61 (by decide +kernel) (by decide +kernel)
            exact close_chunk C 134 cw_13 hf (by decide +kernel)
          · have hf := excl_holds hf 61 h_61
            have hf := extend_holds C hf [] 73 (by decide +kernel)
            by_cases h_73 : 73 ∈ P
            · have hf := incl_holds hf 73 h_73 (by decide +kernel) (by decide +kernel)
              have hf := extend_holds C hf [] 127 (by decide +kernel)
              by_cases h_127 : 127 ∈ P
              · have hf := incl_holds hf 127 h_127 (by decide +kernel) (by decide +kernel)
                have hf := extend_holds C hf [] 139 (by decide +kernel)
                by_cases h_139 : 139 ∈ P
                · have hf := incl_holds hf 139 h_139 (by decide +kernel) (by decide +kernel)
                  exact up_kill C hf (by decide +kernel)
                · have hf := excl_holds hf 139 h_139
                  have hf := extend_holds C hf [] 223 (by decide +kernel)
                  by_cases h_223 : 223 ∈ P
                  · have hf := incl_holds hf 223 h_223 (by decide +kernel) (by decide +kernel)
                    have hf := extend_holds C hf [] 445 (by decide +kernel)
                    have hf := extend_holds C hf [] 619 (by decide +kernel)
                    by_cases h_619 : 619 ∈ P
                    · have hf := incl_holds hf 619 h_619 (by decide +kernel) (by decide +kernel)
                      exact close_chunk C 94 cw_14 hf (by decide +kernel)
                    · have hf := excl_holds hf 619 h_619
                      have hf := extend_holds C hf [] 859 (by decide +kernel)
                      by_cases h_859 : 859 ∈ P
                      · have hf := incl_holds hf 859 h_859 (by decide +kernel) (by decide +kernel)
                        exact close_chunk C 116 cw_15 hf (by decide +kernel)
                      · have hf := excl_holds hf 859 h_859
                        have hf := extend_holds C hf [] 991 (by decide +kernel)
                        by_cases h_991 : 991 ∈ P
                        · have hf := incl_holds hf 991 h_991 (by decide +kernel) (by decide +kernel)
                          have hf := extend_holds C hf [] 1279 (by decide +kernel)
                          by_cases h_1279 : 1279 ∈ P
                          · have hf := incl_holds hf 1279 h_1279 (by decide +kernel) (by decide +kernel)
                            have hf := extend_holds C hf [] 1783 (by decide +kernel)
                            by_cases h_1783 : 1783 ∈ P
                            · have hf := incl_holds hf 1783 h_1783 (by decide +kernel) (by decide +kernel)
                              have hf := extend_holds C hf [] 2557 (by decide +kernel)
                              by_cases h_2557 : 2557 ∈ P
                              · have hf := incl_holds hf 2557 h_2557 (by decide +kernel) (by decide +kernel)
                                exact up_kill C hf (by decide +kernel)
                              · have hf := excl_holds hf 2557 h_2557
                                have hf := extend_holds C hf [] 5113 (by decide +kernel)
                                have hf := extend_holds C hf [] 5503 (by decide +kernel)
                                by_cases h_5503 : 5503 ∈ P
                                · have hf := incl_holds hf 5503 h_5503 (by decide +kernel) (by decide +kernel)
                                  exact close_chunk C 80 cw_16 hf (by decide +kernel)
                                · have hf := excl_holds hf 5503 h_5503
                                  have hf := extend_holds C hf [] 6277 (by decide +kernel)
                                  by_cases h_6277 : 6277 ∈ P
                                  · have hf := incl_holds hf 6277 h_6277 (by decide +kernel) (by decide +kernel)
                                    exact close_chunk C 32 cw_17 hf (by decide +kernel)
                                  · have hf := excl_holds hf 6277 h_6277
                                    have hf := extend_holds C hf [] 7927 (by decide +kernel)
                                    by_cases h_7927 : 7927 ∈ P
                                    · have hf := incl_holds hf 7927 h_7927 (by decide +kernel) (by decide +kernel)
                                      exact close_chunk C 92 cw_18 hf (by decide +kernel)
                                    · have hf := excl_holds hf 7927 h_7927
                                      have hf := extend_holds C hf [] 8191 (by decide +kernel)
                                      by_cases h_8191 : 8191 ∈ P
                                      · have hf := incl_holds hf 8191 h_8191 (by decide +kernel) (by decide +kernel)
                                        have hf := extend_holds C hf [] 9343 (by decide +kernel)
                                        by_cases h_9343 : 9343 ∈ P
                                        · have hf := incl_holds hf 9343 h_9343 (by decide +kernel) (by decide +kernel)
                                          exact close_chunk C 132 cw_19 hf (by decide +kernel)
                                        · have hf := excl_holds hf 9343 h_9343
                                          have hf := extend_holds C hf [] 16381 (by decide +kernel)
                                          by_cases h_16381 : 16381 ∈ P
                                          · have hf := incl_holds hf 16381 h_16381 (by decide +kernel) (by decide +kernel)
                                            exact close_chunk C 110 cw_20 hf (by decide +kernel)
                                          · have hf := excl_holds hf 16381 h_16381
                                            exact close_chunk C 110 cw_21 hf (by decide +kernel)
                                      · have hf := excl_holds hf 8191 h_8191
                                        exact close_chunk C 26 cw_22 hf (by decide +kernel)
                            · have hf := excl_holds hf 1783 h_1783
                              exact close_chunk C 138 cw_23 hf (by decide +kernel)
                          · have hf := excl_holds hf 1279 h_1279
                            exact close_chunk C 94 cw_24 hf (by decide +kernel)
                        · have hf := excl_holds hf 991 h_991
                          have hf := extend_holds C hf [] 1279 (by decide +kernel)
                          by_cases h_1279 : 1279 ∈ P
                          · have hf := incl_holds hf 1279 h_1279 (by decide +kernel) (by decide +kernel)
                            have hf := extend_holds C hf [] 1783 (by decide +kernel)
                            by_cases h_1783 : 1783 ∈ P
                            · have hf := incl_holds hf 1783 h_1783 (by decide +kernel) (by decide +kernel)
                              have hf := extend_holds C hf [] 2557 (by decide +kernel)
                              by_cases h_2557 : 2557 ∈ P
                              · have hf := incl_holds hf 2557 h_2557 (by decide +kernel) (by decide +kernel)
                                have hf := extend_holds C hf [] 3967 (by decide +kernel)
                                by_cases h_3967 : 3967 ∈ P
                                · have hf := incl_holds hf 3967 h_3967 (by decide +kernel) (by decide +kernel)
                                  have hf := extend_holds C hf [] 5113 (by decide +kernel)
                                  by_cases h_5113 : 5113 ∈ P
                                  · have hf := incl_holds hf 5113 h_5113 (by decide +kernel) (by decide +kernel)
                                    have hf := extend_holds C hf [] 5503 (by decide +kernel)
                                    by_cases h_5503 : 5503 ∈ P
                                    · have hf := incl_holds hf 5503 h_5503 (by decide +kernel) (by decide +kernel)
                                      exact close_chunk C 118 cw_25 hf (by decide +kernel)
                                    · have hf := excl_holds hf 5503 h_5503
                                      have hf := extend_holds C hf [] 6277 (by decide +kernel)
                                      by_cases h_6277 : 6277 ∈ P
                                      · have hf := incl_holds hf 6277 h_6277 (by decide +kernel) (by decide +kernel)
                                        exact close_chunk C 114 cw_26 hf (by decide +kernel)
                                      · have hf := excl_holds hf 6277 h_6277
                                        exact close_chunk C 120 cw_27 hf (by decide +kernel)
                                  · have hf := excl_holds hf 5113 h_5113
                                    exact close_chunk C 38 cw_28 hf (by decide +kernel)
                                · have hf := excl_holds hf 3967 h_3967
                                  exact close_chunk C 80 cw_29 hf (by decide +kernel)
                              · have hf := excl_holds hf 2557 h_2557
                                exact close_chunk C 26 cw_30 hf (by decide +kernel)
                            · have hf := excl_holds hf 1783 h_1783
                              exact close_chunk C 30 cw_31 hf (by decide +kernel)
                          · have hf := excl_holds hf 1279 h_1279
                            exact close_chunk C 30 cw_32 hf (by decide +kernel)
                  · have hf := excl_holds hf 223 h_223
                    exact close_chunk C 30 cw_33 hf (by decide +kernel)
              · have hf := excl_holds hf 127 h_127
                exact close_chunk C 22 cw_34 hf (by decide +kernel)
            · have hf := excl_holds hf 73 h_73
              exact close_chunk C 22 cw_35 hf (by decide +kernel)
        · have hf := excl_holds hf 43 h_43
          exact close_chunk C 104 cw_36 hf (by decide +kernel)
      · have hf := excl_holds hf 37 h_37
        exact close_chunk C 28 cw_37 hf (by decide +kernel)
    · have hf := excl_holds hf 31 h_31
      exact close_chunk C 22 cw_38 hf (by decide +kernel)

end OMA.S3_Erdos1052_z5_e4_H2_R2_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R2.H2 := by
  exact OMA.S3_Erdos1052_z5_e4_H2_R2_H2.step_proof
