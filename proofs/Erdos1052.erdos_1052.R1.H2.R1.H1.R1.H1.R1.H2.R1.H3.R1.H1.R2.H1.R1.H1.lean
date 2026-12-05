import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace UnitaryOdd401

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)



def power (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k+1, e =>
    let r := power m a k (e/2)
    (r*r*(if e%2=0 then 1 else a)) % m

theorem power_correct (m a k e : ℕ) (he : e < 2^k) :
    (power m a k e : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [power,h]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at he; omega
    have tail := ih (e/2) half
    by_cases parity : e%2 = 0
    · have de : e/2*2=e := by omega
      simp only [power, parity, if_true, mul_one, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, de]
    · have de : e/2*2+1=e := by omega
      simp only [power, parity, if_false, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, ← pow_succ, de]

theorem power_cert {m a k e v : ℕ} (hk : e < 2^k) (hv : power m a k e = v) :
    (a : ZMod m)^e = (v : ZMod m) := by
  rw [← power_correct m a k e hk, hv]




private lemma powerNe {m a k e v : ℕ} (hk : e < 2^k) (hv : power m a k e = v)
    (hn : (v : ZMod m) ≠ 1) : (a : ZMod m)^e ≠ 1 := by
  rwa [power_cert hk hv]

private lemma lucasList {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hp : ∀ f ∈ fs, Nat.Prime f.1) (ha : (a : ZMod p) ^ (p - 1) = 1)
    (hb : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ha
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp (hq.dvd_of_dvd_pow hd)
  simpa only [eq] using hb f hf

theorem prime_20441 : Nat.Prime 20441 := by
  apply lucasList (a := 3) [(2, 3), (5, 1), (7, 1), (73, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 15) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 14) (v := 20440) (by decide) (by decide) (by decide)
    · exact powerNe (k := 12) (v := 11848) (by decide) (by decide) (by decide)
    · exact powerNe (k := 12) (v := 18502) (by decide) (by decide) (by decide)
    · exact powerNe (k := 9) (v := 3465) (by decide) (by decide) (by decide)

theorem prime_40883 : Nat.Prime 40883 := by
  apply lucasList (a := 2) [(2, 1), (20441, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact by norm_num1
    · exact prime_20441
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact powerNe (k := 15) (v := 40882) (by decide) (by decide) (by decide)
    · exact powerNe (k := 2) (v := 4) (by decide) (by decide) (by decide)

theorem prime_18885983617 : Nat.Prime 18885983617 := by
  apply lucasList (a := 15) [(2, 7), (3, 2), (401, 1), (40883, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_40883
  · exact power_cert (k := 35) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 34) (v := 18885983616) (by decide) (by decide) (by decide)
    · exact powerNe (k := 33) (v := 55734618) (by decide) (by decide) (by decide)
    · exact powerNe (k := 26) (v := 4096) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 16030710709) (by decide) (by decide) (by decide)

theorem prime_124739 : Nat.Prime 124739 := by
  apply lucasList (a := 2) [(2, 1), (47, 1), (1327, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 17) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 16) (v := 124738) (by decide) (by decide) (by decide)
    · exact powerNe (k := 12) (v := 113445) (by decide) (by decide) (by decide)
    · exact powerNe (k := 7) (v := 57568) (by decide) (by decide) (by decide)

theorem prime_304612639 : Nat.Prime 304612639 := by
  apply lucasList (a := 7) [(2, 1), (3, 1), (11, 1), (37, 1), (124739, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_124739
  · exact power_cert (k := 29) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 28) (v := 304612638) (by decide) (by decide) (by decide)
    · exact powerNe (k := 27) (v := 238655598) (by decide) (by decide) (by decide)
    · exact powerNe (k := 25) (v := 207065366) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 217112755) (by decide) (by decide) (by decide)
    · exact powerNe (k := 12) (v := 241874646) (by decide) (by decide) (by decide)

theorem prime_40507 : Nat.Prime 40507 := by
  apply lucasList (a := 2) [(2, 1), (3, 1), (43, 1), (157, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 15) (v := 40506) (by decide) (by decide) (by decide)
    · exact powerNe (k := 14) (v := 7797) (by decide) (by decide) (by decide)
    · exact powerNe (k := 10) (v := 25214) (by decide) (by decide) (by decide)
    · exact powerNe (k := 9) (v := 19203) (by decide) (by decide) (by decide)


/-- An odd multiple of 401 in the binary exponent forces a repeated odd prime
in a set of five, regardless of the other prime powers of the number. -/
theorem repeated_prime {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 802 = 401) :
    ∃ p ∈ ({5,19,40507,304612639,18885983617} : Finset ℕ), p.Prime ∧ p^2 ∣ n := by
  classical
  by_contra! absent
  have hn := h.2.ne'
  let f (p : ℕ) := 1+p^n.factorization p
  have balance : ∏ p ∈ n.primeFactors, f p = 2*n := prod_eq_two_mul h
  have member {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
  have carry {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q.Prime) (hne : q ≠ 2)
      (hd : q ∣ f p) : q ∣ n := by
    have into := hd.trans (Finset.dvd_prod_of_mem f hp)
    rw [balance] at into
    exact (hq.dvd_mul.mp into).resolve_left
      (fun hq2 => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2))
  have simple {p : ℕ} (hp : p.Prime) (hd : p ∣ n)
      (hs : p ∈ ({5,19,40507,304612639,18885983617} : Finset ℕ)) : f p = 1+p := by
    have pos := hp.factorization_pos_of_dvd hn hd
    have lt : ¬ 2 ≤ n.factorization p := fun hle => absent p hs hp ((hp.pow_dvd_iff_le_factorization hn).mpr hle)
    simp [f, show n.factorization p = 1 by omega]
  have pq : Nat.Prime 18885983617 := prime_18885983617
  have pr : Nat.Prime 304612639 := prime_304612639
  have pt : Nat.Prime 40507 := prime_40507
  have p19 : Nat.Prime 19 := by decide
  have seed : 18885983617 ∣ f 2 := by
    dsimp [f]
    rw [Nat.factorization_def n Nat.prime_two, add_comm]
    let k := padicValNat 2 n / 802
    have hexp : padicValNat 2 n = 401*(2*k+1) := by dsimp [k]; omega
    rw [hexp,pow_mul]
    exact (show 18885983617 ∣ (2:ℕ)^401+1 by decide).trans
      (by simpa only [one_pow] using
        (Odd.nat_add_dvd_pow_add_pow ((2:ℕ)^401) 1 (n:=2*k+1) ⟨k,rfl⟩))
  have two : 2 ∣ n := Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def n Nat.prime_two]
    omega)
  have dq := carry (member Nat.prime_two two) pq (by decide) seed
  have dr := carry (member pq dq) pr (by decide) (by rw [simple pq dq (by decide)]; decide)
  have dt := carry (member pr dr) pt (by decide) (by rw [simple pr dr (by decide)]; decide)
  have d19 := carry (member pt dt) p19 (by decide) (by rw [simple pt dt (by decide)]; decide)
  have h₁ : 5 ∣ f 304612639 := by rw [simple pr dr (by decide)]; decide
  have h₂ : 5 ∣ f 19 := by rw [simple p19 d19 (by decide)]; decide
  have hpair : f 304612639 * f 19 ∣ ∏ p ∈ n.primeFactors, f p := by
    rw [← Finset.mul_prod_erase n.primeFactors f (member pr dr)]
    exact Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem f (mem_erase.mpr ⟨by decide, member p19 d19⟩))
  have h25 := ((Nat.mul_dvd_mul h₁ h₂).trans hpair)
  rw [balance] at h25
  have dvd25 : 25 ∣ n :=
    (show Nat.Coprime 25 2 by decide).dvd_of_dvd_mul_left h25
  exact absent 5 (by decide) (by decide) dvd25

end UnitaryOdd401

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h unique _ _ _ _ _ _ hc
  intro _ _ _ _ _ _ _ _ _
  obtain ⟨p,hp,prime,square⟩ := UnitaryOdd401.repeated_prime h hc
  have odd_ne : p ≠ 2 := fun he =>
    (by decide : (2 : ℕ) ∉ ({5,19,40507,304612639,18885983617} : Finset ℕ)) (he ▸ hp)
  have eq := (unique p).mp ⟨prime,odd_ne,square⟩
  exact ((by decide : (3 : ℕ) ∉ ({5,19,40507,304612639,18885983617} : Finset ℕ)) (eq ▸ hp)).elim
