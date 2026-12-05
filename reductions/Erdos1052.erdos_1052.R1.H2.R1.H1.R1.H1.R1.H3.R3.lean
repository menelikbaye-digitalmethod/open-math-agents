import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

-- Credit: @drdedge
-- Bound the number of simple primes p with p+1 supported on 2 and 3, and the length
-- of increasing simple-prime chains where each prime divides its successor plus one.
-- The unique-supplier identity of @adammcarter makes every simple prime reachable from
-- one of those terminal primes by iterating a single-valued map. Subbarao and Warren's
-- fixed-prime-count finiteness theorem, formalized in the merged root reduction, then applies.
-- Uses the simple-prime component description in note #191818.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow facts)

-- The joint 5 and 7 divisibility question builds on @Masselorc's note #214628.
-- The disjunction from @strantalis in PR #40833 is a precursor.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    10≤n.factorization 3 → 10≤n.factorization 2 → 35∣n

-- Count the other terminal primes on the family containing 5 and 7.
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    35∣n →
    let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    ((P.filter (fun (p : ℕ) => (p+1).primeFactors ⊆ ({2,3} : Finset ℕ))) \ ({5,7}:Finset ℕ)).card ≤ L

def H3 : Prop :=
  ∃ H : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    35∣n →
    let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    ∀ (k : ℕ) (c : ℕ → ℕ), (∀ i≤k, c i ∈ P) →
      (∀ i<k, c i < c (i+1) ∧ c i ∣ c (i+1)+1) →
      (c 0+1).primeFactors ⊆ ({2,3} : Finset ℕ) → k≤H

theorem chain_cover {P : Finset ℕ}
    (uniq : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    {H : ℕ} (height : ∀ (k : ℕ) (c : ℕ → ℕ), (∀ i≤k, c i ∈ P) →
      (∀ i<k, c i < c (i+1) ∧ c i ∣ c (i+1)+1) →
      (∀ r∈P, r<c 0 → ¬r∣c 0+1) → k≤H) :
    P.card ≤ (P.filter (fun p => ∀ r ∈ P, r < p → ¬r ∣ p+1)).card * (H+1) := by
  classical
  let L := P.filter (fun p => ∀ r ∈ P, r < p → ¬r ∣ p+1)
  let f := fun r : ℕ => if h : ∃ p∈P, r < p ∧ r ∣ p+1 then h.choose else r
  have step (r p) (hr : r∈P) (hp : p∈P) (hlt : r<p) (hd : r∣p+1) : f r=p := by
    have ex : ∃ p∈P, r<p ∧ r∣p+1 := ⟨p,hp,hlt,hd⟩
    dsimp only [f]
    rw [dif_pos ex]
    exact uniq r hr _ ex.choose_spec.1 _ hp ex.choose_spec.2.2 hd
  have reach (p : ℕ) (hp : p∈P) : ∃ l∈L, ∃ k : ℕ, f^[k] l = p ∧
      (∀ i≤k, f^[i] l ∈ P) ∧ (∀ i<k, f^[i] l < f^[i+1] l ∧ f^[i] l ∣ f^[i+1] l+1) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases leaf : ∀ r ∈ P, r < p → ¬r ∣ p+1
      · exact ⟨p,Finset.mem_filter.mpr ⟨hp,leaf⟩,0,rfl,
          fun i hi => by simpa [show i=0 by omega] using hp,
          fun i hi => by omega⟩
      · push Not at leaf
        obtain ⟨r,hr,hrp,hd⟩ := leaf
        obtain ⟨l,hl,k,hk,hm,he⟩ := ih r hrp hr
        have hk1 : f^[k+1] l=p := by rw [Function.iterate_succ_apply',hk,step r p hr hp hrp hd]
        refine ⟨l,hl,k+1,hk1,?_,?_⟩
        · intro i hi
          rcases le_or_gt i k with hh|hh
          · exact hm i hh
          · simpa only [show i=k+1 by omega,hk1] using hp
        · intro i hi
          rcases lt_or_ge i k with hh|hh
          · exact he i hh
          · simpa only [show i=k by omega,hk,hk1] using And.intro hrp hd
  have cover : P ⊆ (L ×ˢ Finset.range (H+1)).image (fun t : ℕ×ℕ => f^[t.2] t.1) := by
    intro p hp
    obtain ⟨l,hl,k,hk,hm,he⟩ := reach p hp
    have kh := height k (fun i => f^[i] l) hm he (Finset.mem_filter.mp hl).2
    exact Finset.mem_image.mpr ⟨(l,k), Finset.mem_product.mpr ⟨hl,Finset.mem_range.mpr (by omega)⟩,hk⟩
  exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans (by simp [L]))

theorem closure_and_uniqueness {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) :
    let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    (∀ q, q.Prime → q≠2 → q≠3 → ∀ p∈P, q ∣ p+1 → q∈P) ∧
    (∀ r∈P, ∀ p∈P, ∀ q∈P, r ∣ p+1 → r ∣ q+1 → p=q) := by
  let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
  have h3s := ((h3 3).mpr rfl).2.2
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,(dvd_pow_self 3 (by decide : 2≠0)).trans h3s,h.2.ne'⟩
  have hs (p) (hp : p∈n.primeFactors) (h2 : p≠2) (hne : p≠3) : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have hd := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have lo : ¬2≤n.factorization p := fun hh => hne ((h3 p).mp ⟨pp,h2,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr hh⟩)
    omega
  obtain ⟨hP,E⟩ := kernel_balance_one h h3pf (by decide) hs
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^n.factorization 3 → c∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨closed,_,unique,_⟩ := facts hP hK E
  simp only [Finset.mem_singleton] at hP closed unique
  refine ⟨closed,fun r hr p hp q hq hpr hqr => ?_⟩
  exact unique r (hP r hr).1 (hP r hr).2 (Finset.mem_filter.mp hr).2 p hp q hq hpr hqr

theorem bound_of_card (K : ℕ) : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → padicValNat 2 n ≤ A := by
  let F := ⋃ k ∈ Set.Iic K, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=k}
  have fin : F.Finite := (Set.finite_Iic K).biUnion (fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)
  obtain ⟨A,hA⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A,fun n hn hk => hA ?_⟩
  exact ⟨n,Set.mem_biUnion (x:=n.primeFactors.card) hk ⟨hn,rfl⟩,rfl⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.H3 := by
  rintro force ⟨L,hL⟩ ⟨H,hH⟩
  obtain ⟨A,hA⟩ := bound_of_card ((L+2)*(H+1)+2)
  refine ⟨max A 10,fun n h h3 he hes has => ?_⟩
  have ha := Nat.factorization_def n Nat.prime_two
  by_cases hlarge : 10≤n.factorization 2
  swap
  · omega
  have h35 := force n h h3 (by omega) hlarge
  let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
  have ⟨cl,un⟩ := closure_and_uniqueness h h3
  have hp (p) (hP : p∈P) := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hP).1)
  have lt_of_shift {p q : ℕ} (hpP : p∈P) (hqP : q∈P) (hd : q∣p+1) : q<p := by
    have p2 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hpP).1
    have q2 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hqP).1
    have pa := (hp _ hpP).odd_of_ne_two p2
    have qa := (hp _ hqP).odd_of_ne_two q2
    have qle := Nat.le_of_dvd (by omega : 0<p+1) hd
    have qp : q≠p := by
      rintro rfl
      have hh := (Nat.dvd_add_right (dvd_refl q)).mp hd
      exact (hp _ hqP).not_dvd_one hh
    obtain ⟨i,hi⟩ := pa
    obtain ⟨j,hj⟩ := qa
    omega
  have incl : (P.filter (fun p => ∀ r∈P, r<p → ¬r∣p+1)) ⊆
      (P.filter (fun (p : ℕ) => (p+1).primeFactors ⊆ ({2,3} : Finset ℕ))) := by
    intro p hm
    obtain ⟨hpP,hleaf⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hpP,fun q hqpf => ?_⟩
    have hq := Nat.prime_of_mem_primeFactors hqpf
    have hd := Nat.dvd_of_mem_primeFactors hqpf
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra! hh
    have hqP := cl q hq hh.1 hh.2 p hpP hd
    exact hleaf q hqP (lt_of_shift hpP hqP hd) hd
  have count := chain_cover (P:=P) un (fun k c hm hed ht =>
    hH n h h3 he hes has h35 k c hm hed
      (Finset.mem_filter.mp (incl (Finset.mem_filter.mpr ⟨hm 0 (Nat.zero_le _),ht⟩))).2)
  let T := P.filter (fun (p : ℕ) => (p+1).primeFactors ⊆ ({2,3}:Finset ℕ))
  have hsmall : (T \ ({5,7}:Finset ℕ)).card≤L := hL n h h3 he hes has h35
  have hboth := Finset.card_le_card_sdiff_add_card (s:=T) (t:=({5,7}:Finset ℕ))
  rw [show ({5,7}:Finset ℕ).card=2 by decide] at hboth
  have hTc : T.card≤L+2 := by omega
  have hterm := (Finset.card_le_card incl).trans hTc
  have hpc := count.trans (Nat.mul_le_mul_right (H+1) hterm)
  have eqP : n.primeFactors \ ({2,3} : Finset ℕ) = P := by
    ext x
    simp only [P,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_filter,Finset.mem_erase]
    tauto
  have hc := Finset.card_le_card_sdiff_add_card (s:=n.primeFactors) (t:=({2,3}:Finset ℕ))
  rw [eqP, show ({2,3}:Finset ℕ).card = 2 by decide] at hc
  exact (hA n h (by omega)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3
