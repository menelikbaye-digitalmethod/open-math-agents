import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3

/-!
The binary source excludes the listed indices: a divisor coprime to 5 that is 2 modulo 3 has a forbidden prime factor. For the other indices we propagate a prime divisor along divisors of successive p+1 until it collides with 23 as a supplier of 3. The 3-divisible branch has an additional index 849 and a forced 13 to 7 edge. The initial binary-source and odd-index lemmas are from PR 44002.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3_H2_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    let a := padicValNat 2 n
    128 ≤ a → a % 4 = 2 → 23 ∣ n →
    (∀ d : ℕ, d ∣ a → d % 2 = 1 → d % 8 = 1 ∨ d % 8 = 3) →
    ¬ 3 ∣ a → (∀ p : ℕ, p.Prime → p ∣ a → p ≤ 282 → p = 2) → a ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    let a := padicValNat 2 n
    128 ≤ a → a % 4 = 2 → 23 ∣ n →
    (∀ d : ℕ, d ∣ a → d % 2 = 1 → d % 8 = 1 ∨ d % 8 = 3) →
    3 ∣ a → ¬ 9 ∣ a → 13 ∣ 2^a + 1 → 7 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ a → p ≤ 306 → p = 2 ∨ p = 3) → a ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3.SmallFiveSources (source_seed_of_class)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK54 mod_of_dvd_two_mod_four)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3.H2 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs he
  dsimp only
  intro h128 hm hodd hsmall h9 h23
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  obtain ⟨hP, _, E⟩ := setup hn hs
  rw [he] at E
  obtain ⟨child, seed, unique, _⟩ := facts hP hK54 E
  have mem23 : 23 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide, h23, hn.2.ne'⟩⟩, by decide⟩
  have index (d : ℕ) (hd : d ∣ a) (ho : d % 2 = 1) : 1+2^(2*d) ∣ 2^a+1 := by
    rw [Nat.add_comm (2^a)]
    exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four hd ho hm)
  have binary := source_seed_of_class hn hs (q := 23) (by decide) (by decide) (by decide)
    (by decide) h23 hm (Or.inl (by decide))
  have block (d C : ℕ) (hd : d ∣ a) (ho : d % 2 = 1) (hc : C ∣ 1+2^(2*d))
      (h3 : C % 3 = 2) (h5 : ¬ 5 ∣ C) : False := by
    obtain ⟨p,hp,hpc,hp3⟩ := exists_prime_mod3 C h3
    exact h5 (binary p hp (hpc.trans (hc.trans (index d hd ho))) hp3 ▸ hpc)
  have collide (q : ℕ) (hq : q ∈ P) (hd : 3 ∣ q+1) (hne : q ≠ 23) : False :=
    hne (unique 3 (by decide) (by decide) (by decide) q hq 23 mem23 hd (by decide))
  have no89 (hd : 89 ∣ a) : False := by
    have h1069 := seed 1069 (by norm_num) (by decide) (by decide) ((by decide : 1069 ∣ 1+2^(2*89)).trans (index 89 hd (by decide)))
    have h107 := child 107 (by norm_num) (by decide) (by decide) 1069 h1069 (by decide)
    exact collide 107 h107 (by decide) (by decide)
  have no113 (hd : 113 ∣ a) : False := by
    have h58309 := seed 58309 (by norm_num) (by decide) (by decide) ((by decide : 58309 ∣ 1+2^(2*113)).trans (index 113 hd (by decide)))
    have h17 := child 17 (by norm_num) (by decide) (by decide) 58309 h58309 (by decide)
    exact collide 17 h17 (by decide) (by decide)
  have no137 (hd : 137 ∣ a) : False := by
    have h189061 := seed 189061 (by norm_num) (by decide) (by decide) ((by decide : 189061 ∣ 1+2^(2*137)).trans (index 137 hd (by decide)))
    have h94531 := child 94531 (by norm_num) (by decide) (by decide) 189061 h189061 (by decide)
    have h23633 := child 23633 (by norm_num) (by decide) (by decide) 94531 h94531 (by decide)
    exact collide 23633 h23633 (by decide) (by decide)
  have no257 (hd : 257 ∣ a) : False := by
    have h28564009 := seed 28564009 (by norm_num) (by decide) (by decide) ((by decide : 28564009 ∣ 1+2^(2*257)).trans (index 257 hd (by decide)))
    have h71 := child 71 (by norm_num) (by decide) (by decide) 28564009 h28564009 (by decide)
    exact collide 71 h71 (by decide) (by decide)
  have no281 (hd : 281 ∣ a) : False := by
    have h3373 := seed 3373 (by norm_num) (by decide) (by decide) ((by decide : 3373 ∣ 1+2^(2*281)).trans (index 281 hd (by decide)))
    have h241 := child 241 (by norm_num) (by decide) (by decide) 3373 h3373 (by decide)
    have h11 := child 11 (by norm_num) (by decide) (by decide) 241 h241 (by decide)
    exact collide 11 h11 (by decide) (by decide)
  have no849 (hd : 849 ∣ a) : False := by
    have h526381 := seed 526381 (by norm_num) (by decide) (by decide) ((by decide : 526381 ∣ 1+2^(2*849)).trans (index 849 hd (by decide)))
    have h263191 := child 263191 (by norm_num) (by decide) (by decide) 526381 h526381 (by decide)
    have h167 := child 167 (by norm_num) (by decide) (by decide) 263191 h263191 (by decide)
    exact collide 167 h167 (by decide) (by decide)
  have rough (p : ℕ) (hp : p.Prime) (hd : p ∣ a) (hl : p ≤ 282) : p=2 ∨ p=3 := by
    by_cases h79 : p ≤ 79
    · exact hsmall p hp hd h79
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    have hc := hodd p hd ho
    have table : ∀ i : Fin 283, 79 < i.val → i.val.Prime → (i.val%8=1 ∨ i.val%8=3) →
        i.val ∈ ({83,89,97,107,113,131,137,139,163,179,193,211,227,233,241,251,257,281} : Finset ℕ) := by decide +kernel
    have ht : p ∈ ({83,89,97,107,113,131,137,139,163,179,193,211,227,233,241,251,257,281} : Finset ℕ) :=
      table ⟨p, Nat.lt_succ_of_le hl⟩ (Nat.lt_of_not_ge h79) hp hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    exfalso
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact block 83 46202197673 hd (by decide) (by decide) (by decide) (by decide)
    · exact no89 hd
    · exact block 97 389 hd (by decide) (by decide) (by decide) (by decide)
    · exact block 107 857 hd (by decide) (by decide) (by decide) (by decide)
    · exact no113 hd
    · exact block 131 269665073 hd (by decide) (by decide) (by decide) (by decide)
    · exact no137 hd
    · exact block 139 557 hd (by decide) (by decide) (by decide) (by decide)
    · exact block 163 653 hd (by decide) (by decide) (by decide) (by decide)
    · exact block 179 31815461 hd (by decide) (by decide) (by decide) (by decide)
    · exact block 193 773 hd (by decide) (by decide) (by decide) (by decide)
    · exact block 211 95110361 hd (by decide) (by decide) (by decide) (by decide)
    · exact block 227 83132849 hd (by decide) (by decide) (by decide) (by decide)
    · exact block 233 3108221 hd (by decide) (by decide) (by decide) (by decide)
    · exact block 241 15594629 hd (by decide) (by decide) (by decide) (by decide)
    · exact block 251 5021 hd (by decide) (by decide) (by decide) (by decide)
    · exact no257 hd
    · exact no281 hd
  by_cases h3 : 3 ∣ a
  · have seed13 := (by decide : 13 ∣ 1+2^(2*3)).trans (index 3 h3 (by decide))
    have h13 := seed 13 (by decide) (by decide) (by decide) seed13
    have h7 := child 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
    have hn7 : 7 ∣ n := Nat.dvd_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp h7).1)
    apply le_trans (hb n hn hs he h128 hm h23 hodd h3 h9 seed13 hn7 ?_) (le_max_right _ _)
    intro p hp hd hl
    by_cases h282 : p ≤ 282
    · exact rough p hp hd h282
    have hc := hodd p hd (hp.eq_two_or_odd.resolve_left (by omega))
    have table : ∀ i : Fin 307, 282 < i.val → i.val.Prime → (i.val%8=1 ∨ i.val%8=3) →
        i.val=283 := by decide +kernel
    have eq : p=283 :=
      table ⟨p, Nat.lt_succ_of_le hl⟩ (Nat.lt_of_not_ge h282) hp hc
    subst p
    exact (no849 ((by decide : Nat.Coprime 3 283).mul_dvd_of_dvd_of_dvd h3 hd)).elim
  · apply le_trans (ha n hn hs he h128 hm h23 hodd h3 ?_) (le_max_left _ _)
    intro p hp hd hl
    exact (rough p hp hd hl).resolve_right (fun e => h3 (e ▸ hd))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3_H2_R1
