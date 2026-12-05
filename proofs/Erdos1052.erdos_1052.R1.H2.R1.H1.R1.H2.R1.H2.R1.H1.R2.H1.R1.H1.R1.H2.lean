import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2

Under sum_{q in Q} (q+1).factorization 5 = 2 and (Q.filter (5 | q+1)).card = 2,
no q in Q can satisfy 25 | q + 1 (otherwise the two 5-suppliers in Q contribute at least 2 + 1 = 3).
Assuming for contradiction that 19 notin Q, re-attaching {79, 157, 313} restores the 5^4 kernel
balance equation on P = Q union {79, 157, 313} with 5, 19, 199, 3049 excluded from P, and the
certified frontier checker derives False.
-/

-- Credit: @7fff-zip
namespace OMA.P_Erdos1052_z5_e4_two5suppliers_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le
  B_step B_anti B_nonneg one_add_le_B two_pow_of_no_odd_prime five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four kill_v5)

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


-- Section 7. Certified search tree for H2.

open T in
set_option maxRecDepth 200000 in
private def tree_H2 : T :=
  (s 3 (e (s 7 (s 11 (s 13 (e (s 31 (s 43 (s 61 (s 103 (s 127 u (e (s 487 (s 823 (s 859 (s 1279 (e (s 2557 (e (s
  5113 (s 6871 (s 8191 (s 15583 (s 16381 (e (s 40903 (e l) (e l))) (e (s 40903 l l))) (s 16381 (e (s 40903 l l))
  (e l))) (s 15583 (e l) (e l))) (s 8191 (s 15583 (s 16381 (s 27487 l l) (s 27487 l l)) (s 16381 (s 27487 l l)
  (s 27487 l l))) (s 15583 l l))) (s 6871 (s 8191 (s 15583 (s 16381 (e l) (e l)) (s 16381 (e l) (e l))) (s 15583
  l l)) (s 8191 (s 15583 l l) (s 15583 l l))))) (e (s 6871 (s 8191 (s 15583 l l) l) (s 8191 (s 15583 l l) l)))))
  (e (e (s 5119 (s 6871 l l) (s 6871 l l))))) (s 1279 (e (s 2557 (e (s 5113 (s 5119 (s 5503 (s 8191 l l) (s 8191
  l l)) (s 5503 (s 8191 l l) (s 8191 l l))) (s 5119 (s 5503 (s 8191 l l) (s 8191 l l)) (s 5503 (s 8191 l l) (s
  8191 l l))))) (e (s 5119 (s 5503 l l) (s 5503 l l))))) (e (e l)))) (s 859 (s 1279 (e (s 2557 (e (s 5113 (s
  6871 l l) (s 6871 l l))) (e l))) (e (e l))) (s 1279 (e (s 2557 (e l) (e l))) (e (e l))))) (s 823 (s 859 (s
  1279 (s 1951 (s 2557 (e l) (e l)) (s 2557 (e l) (e l))) (s 1951 (e l) (e l))) (s 1279 (s 1951 (s 2557 (e l) (e
  l)) (s 2557 l l)) (s 1951 (e l) (e l)))) (s 859 (s 1279 (s 1951 l l) (s 1951 l l)) (s 1279 (s 1951 l l) (s
  1951 l l))))))) (s 127 (e (s 487 (s 859 (s 1039 (e (e l)) (s 1279 (s 1663 (s 2557 (e l) (e l)) (s 2557 (s 3301
  l l) (s 3301 l l))) (s 1663 (s 2539 l l) (s 2539 l l)))) (s 1039 (s 1279 (e l) (s 2539 l l)) (s 1117 (s 1279
  (s 2539 l l) (s 2539 l l)) (s 1279 (s 1663 (s 2539 l (s 2557 (e l) (e l))) (s 2539 l l)) (s 1663 (s 2539 l l)
  (s 2539 l l)))))) (s 859 (s 1039 (s 1951 l l) (s 1279 (s 1663 l l) (s 1663 l l))) (s 1039 (s 1279 (s 1951 l l)
  (s 1951 l l)) (s 1117 (s 1279 (s 1951 l l) (s 1951 l l)) (s 1279 (s 1663 l l) (s 1663 l l))))))) (e (s 487 (s
  859 l l) (s 859 l l))))) (s 103 (s 127 (e (e (s 619 (s 823 l l) (s 823 (s 859 l l) (s 859 l l))))) (e (e l)))
  (s 127 (e (e l)) (e (e l))))) (s 61 (s 103 (s 109 (s 127 (e (s 487 (s 823 (s 1279 l l) (s 1279 l l)) (s 823 (s
  1279 l l) (s 1279 l l)))) (e (s 487 l l))) (s 127 (e (s 439 (s 487 l l) (s 487 (s 823 l l) (s 823 l l)))) (e
  (s 439 l l)))) (s 109 (s 127 (e (s 487 l l)) (e (s 487 l l))) (s 127 (e (s 439 l l)) (e (s 439 l l))))) (s 103
  (s 109 (s 127 (e (e l)) (e l)) (s 127 (e (s 439 l l)) (e l))) (s 109 (s 127 (e (e l)) (e l)) (s 127 (e (s 439
  l l)) (e l)))))) (s 43 (e (s 103 (s 127 (e l) (e l)) (s 127 (e l) l))) (e (s 103 (s 109 (s 127 l l) (s 127 l
  l)) (s 109 l (s 127 l l))))))) (e (s 31 (s 43 (s 61 (e (s 127 (s 139 l l) l)) (e (s 127 l l))) (s 61 (s 109 l
  (s 127 l l)) (s 109 l l))) (s 43 (e l) (e l))))) (s 13 (s 23 (s 31 (e (s 61 (s 103 (s 127 (s 229 l l) l) (s
  127 (s 229 l l) l)) (s 103 (s 127 l l) (s 127 l l)))) (e (s 103 l l))) (s 29 (s 31 (e (s 61 (s 103 (s 127 l l)
  (s 127 l l)) (s 103 (s 127 l l) (s 127 l l)))) (e l)) (s 31 (s 47 (s 61 (s 103 (s 127 l l) (s 127 l l)) (s 103
  (s 127 l l) (s 127 l l))) (s 59 (s 61 (s 103 l l) (s 103 l l)) (s 61 (s 103 l l) (s 103 l l)))) (s 47 (e l) (s
  59 l l))))) (s 23 (s 31 (e (s 61 (e l) (e l))) (e l)) (s 29 (s 31 (e l) l) (s 31 (s 41 l (s 47 (s 61 l l) (s
  59 l l))) (s 41 l l)))))) (s 11 (e (s 31 l l)) (e (s 23 (s 31 l l) (s 29 l l)))))) (e (s 7 (e (s 13 (e l) (e
  l))) l)))

set_option maxHeartbeats 400000000 in
private theorem ok_H2 : chk tree_H2 (Frame.mk [313, 157, 79] [5, 19, 199, 3049] [] 3968960 3882139 2 3) = true := by
  decide +kernel

-- Section 8. Step proof.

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

private theorem not_mem_of_25_dvd {Q : Finset ℕ}
    (hcount : (∑ q ∈ Q, (q + 1).factorization 5) = 2)
    (hcard : (Q.filter (fun q => 5 ∣ q + 1)).card = 2)
    {y : ℕ} (hyF : y ∉ ({79, 157, 313} : Finset ℕ))
    (h25 : 25 ∣ y + 1) :
    y ∉ Q ∪ ({79, 157, 313} : Finset ℕ) := by
  intro hyP
  rcases Finset.mem_union.mp hyP with hyQ | hyF'
  · have hy5 : 5 ∣ y + 1 := dvd_trans (by decide : 5 ∣ 25) h25
    have hyfil : y ∈ Q.filter (fun q => 5 ∣ q + 1) := Finset.mem_filter.mpr ⟨hyQ, hy5⟩
    have hpos : 0 < ((Q.filter (fun q => 5 ∣ q + 1)).erase y).card := by
      rw [Finset.card_erase_of_mem hyfil, hcard]
      decide
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hzy : z ≠ y := Finset.ne_of_mem_erase hz
    obtain ⟨hzQ, hz5⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)
    have hp5 : Nat.Prime 5 := by decide
    have hv_y : 2 ≤ (y + 1).factorization 5 :=
      (hp5.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h25)
    have hv_z : 1 ≤ (z + 1).factorization 5 :=
      hp5.factorization_pos_of_dvd (by omega) hz5
    have hsub : ({z, y} : Finset ℕ) ⊆ Q := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => (q + 1).factorization 5) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hzy] at hle
    omega
  · exact hyF hyF'

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro a Q ha4 ha128 _ hQ bal hcount hcard
  by_contra h19not
  let F : Finset ℕ := {79, 157, 313}
  let P : Finset ℕ := Q ∪ F
  have hdisj : Disjoint Q F := Finset.disjoint_left.mpr fun q hq hF => (hQ q hq).2.2.2 hF
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpQ | hpF
    · exact ⟨(hQ p hpQ).1, (hQ p hpQ).2.1⟩
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hpF
      rcases hpF with rfl | rfl | rfl <;> norm_num
  have h5P : 5 ∉ P := by
    intro hp
    rcases Finset.mem_union.mp hp with hpQ | hpF
    · exact (hQ 5 hpQ).2.2.1 rfl
    · revert hpF; decide
  have h19P : 19 ∉ P := by
    intro hp
    rcases Finset.mem_union.mp hp with hpQ | hpF
    · exact h19not hpQ
    · revert hpF; decide
  have E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p := by
    have hp1 : ∏ p ∈ P, (p + 1) = (∏ q ∈ Q, (q + 1)) * 3968960 := by
      rw [Finset.prod_union hdisj, show (∏ p ∈ F, (p + 1)) = 3968960 by decide]
    have hp0 : ∏ p ∈ P, p = (∏ q ∈ Q, q) * 3882139 := by
      rw [Finset.prod_union hdisj, show (∏ p ∈ F, p) = 3882139 by decide]
    rw [hp1, hp0, show 1 + 5 ^ 4 = 626 by norm_num, show 5 ^ 4 = 625 by norm_num]
    calc (2 ^ a + 1) * 626 * ((∏ q ∈ Q, (q + 1)) * 3968960)
        = ((2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1)) * 19410695 := by ring
      _ = (2 ^ (a + 1) * 125 * ∏ q ∈ Q, q) * 19410695 := by rw [bal]
      _ = 2 ^ (a + 1) * 625 * ((∏ q ∈ Q, q) * 3882139) := by ring
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, -, S6, _, S8⟩ := facts hP (hK5 4) E
  have h313d : 313 ∣ 1 + 5 ^ 4 := by norm_num
  have h313lock : ∀ p ∈ P, ¬ 313 ∣ p + 1 := S8 313 (by norm_num) (by norm_num) (hn5 (by norm_num)) h313d
  have C : Ctx P a :=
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
      hm := ha128
    }
  have h5d : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_add_one ha4
  have hX0 : ∀ x ∈ ([313, 157, 79] : List ℕ), x ∈ P := by
    intro x hx
    apply Finset.mem_union_right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hbase : (Frame.mk [313, 157, 79] [5, 19, 199, 3049] [] 3968960 3882139 2 3).Holds P := by
    refine ⟨hX0, by decide, ?_, ?_, by decide, by decide, ?_, by decide, by decide, ?_⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact h5P
      · exact h19P
      · exact not_mem_of_25_dvd hcount hcard (by decide) (by norm_num)
      · exact not_mem_of_25_dvd hcount hcard (by decide) (by norm_num)
    · intro p hp hp3
      change p < 3 at hp3
      have hpp := (hP p hp).1
      have hp2 := (hP p hp).2
      have hge2 := hpp.two_le
      omega
    · intro c hc hno hex
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · obtain ⟨p, hp, hd⟩ := hex; exact absurd hd (h313lock p hp)
      · exact absurd (by norm_num : 157 ∣ 313 + 1) (hno 313 (by simp))
      · exact absurd (by norm_num : 79 ∣ 157 + 1) (hno 157 (by simp))
    · exact led_of_sub hP h5P E h5d (r := 1) (k := 1) (by norm_num) hX0 (by decide) (by decide) (by omega)
  exact chk_sound C tree_H2 _ ok_H2 hbase

end OMA.P_Erdos1052_z5_e4_two5suppliers_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  exact OMA.P_Erdos1052_z5_e4_two5suppliers_H2.step_proof
