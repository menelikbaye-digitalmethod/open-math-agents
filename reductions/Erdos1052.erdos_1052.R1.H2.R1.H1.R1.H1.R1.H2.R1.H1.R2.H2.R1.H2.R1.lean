import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

/-! In the branch where the exponent of two is eight modulo sixteen,
257 divides the two-component and cannot divide the successor of a simple prime.
Forcing 19 leaves an equation with eleven known prime factors cancelled. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

/-- The 257 chain and the abundance identity force 19 even without the residue sieves. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 64 ≤ padicValNat 2 n →
    11 ∣ n → padicValNat 2 n % 16 = 8 → 257 ∣ n → 43 ∣ n → 19 ∣ n

/-- Exclude the reduced balance on the remaining simple prime factors. -/
def H2 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) =
        2^(m+1) * 1186569 * ∏ q ∈ Q, q → False

theorem strip {P : Finset ℕ} {m : ℕ}
    (sub : ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ) ⊆ P)
    (E : (2^m+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(m+1)*3^11*∏ p ∈ P,p) :
    let Q := P \ {5,7,11,17,19,43,67,83,257,331,661}
    (2^m+1)*2097152*∏ p ∈ Q,(p+1) = 2^(m+1)*1186569*∏ p ∈ Q,p := by
  let D : Finset ℕ := {5,7,11,17,19,43,67,83,257,331,661}
  let Q := P \ D
  change (2^m+1)*2097152*∏ p ∈ Q,(p+1) = 2^(m+1)*1186569*∏ p ∈ Q,p
  have split (f : ℕ → ℕ) : (∏ p ∈ P, f p) = (∏ p ∈ Q, f p) * ∏ p ∈ D, f p :=
    (Finset.prod_sdiff (f := f) sub).symm
  have e1 : (∏ p ∈ D, (p+1)) = 2955164347214069760 := by decide
  have e2 : (∏ p ∈ D, p) = 1672041987724655855 := by decide
  rw [split (fun p => p+1), split (fun p => p), e1, e2] at E
  apply Nat.eq_of_mul_eq_mul_left (n := 249624945535792365) (by decide)
  calc
    _ = (2^m+1)*(1+3^11)*((∏ p ∈ Q,(p+1))*2955164347214069760) := by ring
    _ = 2^(m+1)*3^11*((∏ p ∈ Q,p)*1672041987724655855) := E
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exclude_from_factors (exclude : H2) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (hfive : 5 ∣ n) (hlo : 128 ≤ padicValNat 2 n)
    (eight : padicValNat 2 n % 16 = 8) (h257 : 257 ∣ n) (h43 : 43 ∣ n)
    (h11 : 11 ∣ n) (h19 : 19 ∣ n) : False := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let m := padicValNat 2 n
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge this)) hpos
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; decide)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he, ha] at E
  have h5mem : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    have hpf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), hfive, hn0⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, hpf⟩, by decide⟩
  have dvdn : ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), q ∣ n := fun q hq =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  have put {q : ℕ} (hq : q.Prime) (hd : q ∣ n) (hbig : 3<q) :
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Nat.ne_of_gt (lt_trans (by decide : 2 < 3) hbig), Nat.mem_primeFactors.mpr ⟨hq,hd,hn0⟩⟩,
      by simpa only [Finset.mem_singleton] using (Nat.ne_of_gt hbig)⟩
  have h11mem := put (by decide : Nat.Prime 11) h11 (by decide)
  have g19 := put (by decide : Nat.Prime 19) h19 (by decide)
  have g43 := put (by decide : Nat.Prime 43) h43 (by decide)
  have g257 := put (by norm_num : Nat.Prime 257) h257 (by decide)
  obtain ⟨S1, _, _, _, _, _, S7, _⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 11) (by norm_num)) E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have h67d : 67 ∣ 1 + 3 ^ 11 := by norm_num
  have h661d : 661 ∣ 1 + 3 ^ 11 := by norm_num
  have g67 := S7 67 (by norm_num) (by norm_num) (hn3 (by norm_num)) h67d
  have g661 := S7 661 (by norm_num) (by norm_num) (hn3 (by norm_num)) h661d
  have g17 := S1 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) 67 g67 (by norm_num)
  have g331 := S1 331 (by norm_num) (by norm_num) (hn3 (by norm_num)) 661 g661 (by norm_num)
  have g83 := S1 83 (by norm_num) (by norm_num) (hn3 (by norm_num)) 331 g331 (by norm_num)
  have g7 := S1 7 (by norm_num) (by norm_num) (hn3 (by norm_num)) 83 g83 (by norm_num)
  let seed : Finset ℕ := {5,7,11,17,19,43,67,83,257,331,661}
  have sub : seed ⊆ P := by
    intro x hx
    simp [seed] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  let Q := P \ seed
  apply exclude (padicValNat 2 n) Q hlo eight
  · intro q hq
    obtain ⟨mem, outside⟩ := mem_sdiff.mp hq
    exact ⟨(hP q mem).1, (hP q mem).2, fun e => by subst q; exact h3P mem, outside⟩
  · exact strip sub E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro force exclude
  refine ⟨127, ?_⟩
  intro n h hiff he s1 s2 s3 hfive large s4 eight h257 h43 h11
  clear s1 s2 s3 s4
  have lower : 128 ≤ padicValNat 2 n := le_trans (by decide : 128 ≤ 1000^6) large.le
  have forced := force n h hiff he hfive (le_trans (by decide : 64 ≤ 128) lower) h11 eight h257 h43
  exact (exclude_from_factors exclude h hiff he hfive lower eight h257 h43 h11 forced).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1
