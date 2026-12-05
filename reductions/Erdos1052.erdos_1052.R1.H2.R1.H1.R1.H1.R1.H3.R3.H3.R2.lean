import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Range

/-!
In the forest of simple primes, each vertex that has several children
uses one unit of leaf surplus for every child after the first. The roots
are precisely the simple primes supplied by the exceptional prime powers.
Away from a branch, successive primes x<y obey y+1=2^a 3^b x.
The remaining questions bound the leaf surplus and the lengths of such runs.
-/
-- Credit: @davidNbreslauer
-- The run-count argument adapts @jaredwilder's proof in PR #51078.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R2
open Finset

private theorem branch_card_le (P : Finset ℕ) (C : ℕ → Finset ℕ) :
    (P.filter (fun y => 2≤(C y).card)).card ≤ ∑ y ∈ P, ((C y).card-1) := by
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro y _
  split_ifs <;> omega

private theorem forest_balance (P : Finset ℕ) (C : ℕ → Finset ℕ)
    (sub : ∀ y∈P,C y ⊆ P)
    (unique : ∀ x y z : ℕ, y∈P → z∈P → x∈C y → x∈C z → y=z) :
    (∑ y∈P, ((C y).card-1)) + (P \ P.biUnion C).card = (P.filter (fun y => (C y).card=0)).card := by
  classical
  have disj : (P:Set ℕ).PairwiseDisjoint C := by
    intro y hy z hz yz
    exact Finset.disjoint_left.mpr (fun {_} hx hyz => yz (unique _ _ _ hy hz hx hyz))
  have child := Finset.card_biUnion disj
  have sunion : P.biUnion C ⊆ P := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
    exact sub y hy hxy
  have all := Finset.card_sdiff_add_card_eq_card sunion
  have leaves := Finset.card_filter_add_card_filter_not (s:=P) (fun y => (C y).card=0)
  have sum : (∑ y∈P, ((C y).card-1)) + (P.filter (fun y => ¬ (C y).card=0)).card =
       ∑ y∈P, (C y).card := by
    rw [Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> omega
  omega

private theorem component_tiling (P : Finset ℕ) {B K : ℕ} (primes : ∀ x∈P, x.Prime)
    (cop : ∀ x∈P, ¬x ∣ K)
    (balance : B*(∏ y∈P, (y+1))=K*(∏ y∈P,y)) :
    (∀ x y z : ℕ, x∈P → y∈P → z∈P → x∣y+1 → x∣z+1 → y=z) ∧
    (P \ P.biUnion (fun y => P.filter (fun x => x∣y+1))) = P.filter (fun x => x∣B) := by
  classical
  have noSquare (x : ℕ) (hx : x∈P) : ¬ x*x ∣ B*(∏ y∈P,(y+1)) := by
    intro hs
    rw [balance,←Finset.mul_prod_erase P (fun y : ℕ => y) hx] at hs
    have dv : x ∣ K*(∏ y ∈ P.erase x,y) := Nat.dvd_of_mul_dvd_mul_left (primes x hx).pos
      (by simpa only [id_eq,Nat.mul_left_comm] using hs)
    rcases (primes x hx).dvd_mul.mp dv with h|h
    · exact cop x hx h
    · obtain ⟨y,hy,d⟩ := ((primes x hx).prime.dvd_finsetProd_iff id).mp h
      have ne := Finset.ne_of_mem_erase hy
      exact ne ((Nat.prime_dvd_prime_iff_eq (primes x hx) (primes y (Finset.mem_of_mem_erase hy))).mp d).symm
  constructor
  · intro x y z hx hy hz dy dz
    by_contra hne
    have sub : ({y,z}:Finset ℕ) ⊆ P := Finset.insert_subset_iff.mpr ⟨hy,Finset.singleton_subset_iff.mpr hz⟩
    have both := Finset.prod_dvd_prod_of_subset {y,z} P (fun y : ℕ => y+1) sub
    rw [Finset.prod_pair hne] at both
    exact noSquare x hx (((Nat.mul_dvd_mul dy dz).trans both).mul_left B)
  · ext x
    constructor
    · intro h
      obtain ⟨hx,miss⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_filter.mpr ⟨hx,?_⟩
      have div : x∣B*(∏ y∈P,(y+1)) := balance ▸ (Finset.dvd_prod_of_mem id hx).mul_left K
      rcases (primes x hx).dvd_mul.mp div with d|d
      · exact d
      · obtain ⟨y,hy,hxy⟩ := ((primes x hx).prime.dvd_finsetProd_iff _).mp d
        exact False.elim (miss (Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨hx,hxy⟩⟩))
    · intro h
      obtain ⟨hx,div⟩ := Finset.mem_filter.mp h
      apply Finset.mem_sdiff.mpr
      refine ⟨hx,?_⟩
      intro hh
      obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hh
      have d := (Finset.mem_filter.mp hxy).2
      exact noSquare _ hx (Nat.mul_dvd_mul div (d.trans (Finset.dvd_prod_of_mem (fun y:ℕ=>y+1) hy)))


open Finset
private lemma jump_succ (good : ℕ → Prop) [DecidablePred good] (i : ℕ) :
    ((range (i+1)).filter (fun j => ¬good j)).card =
    ((range i).filter (fun j => ¬good j)).card +
      if good i then 0 else 1 := by
  classical
  by_cases h : good i
  · simp [range_add_one,filter_insert,h]
  · simp [range_add_one,filter_insert,h]

private lemma count_bound (good : ℕ → Prop) [DecidablePred good] {k B : ℕ}
    (hB : ∀ s l, s+l≤k →
      (∀ j<l, good (s+j)) → l≤B) :
    k ≤ (B+1)*(((range k).filter (fun j => ¬good j)).card+1) := by
  classical
  let J : ℕ → ℕ := fun t => ((range t).filter (fun j => ¬good j)).card
  have hJ (i : ℕ) := jump_succ good i
  have main : ∀ t≤k, ∃ s≤t,
      (∀ j<t-s, good (s+j)) ∧
      t≤(B+1)*J t+(t-s) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨0,le_rfl,fun j hj => by omega,by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨s,hs,hpure,hcount⟩ := ih (by omega)
      have hcap := hB s (t-s) (by omega) hpure
      have hJs : J (t+1)=J t + if good t then 0 else 1 := hJ t
      by_cases he : good t
      · refine ⟨s,by omega,?_,?_⟩
        · intro j hj
          by_cases hj' : j<t-s
          · exact hpure j hj'
          · have eq : s+j=t := by omega
            rw [eq]
            exact he
        · have hj0 : J (t+1)=J t := by simpa only [if_pos he,Nat.add_zero] using hJs
          rw [hj0]
          omega
      · refine ⟨t+1,le_rfl,fun j hj => by omega,?_⟩
        rw [hJs,if_neg he,Nat.mul_succ]
        omega
  obtain ⟨s,hs,hpure,hcount⟩ := main k le_rfl
  have hc := hB s (k-s) (by omega) hpure
  change k ≤ (B+1)*(J k+1)
  rw [Nat.mul_succ]
  omega

private lemma chain_lt {c : ℕ → ℕ} {k : ℕ} (hed : ∀ i<k, c i<c (i+1)) :
    ∀ j≤k, ∀ i<j, c i<c j := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj i hi
    by_cases he : i=j
    · subst i
      exact hed j (by omega)
    · exact (ih (by omega) i (by omega)).trans (hed j (by omega))


private theorem branch_indices {P : Finset ℕ} (C : ℕ → Finset ℕ) {c : ℕ → ℕ} {k : ℕ}
    (hm : ∀ i≤k, c i∈P) (hed : ∀ i<k, c i<c (i+1))
    (child : ∀ i<k, c i∈C (c (i+1))) :
    ((range k).filter (fun i => ¬(C (c (i+1))).card=1)).card ≤
      (P.filter (fun y => 2≤(C y).card)).card := by
  classical
  let D := (range k).filter (fun i => ¬(C (c (i+1))).card=1)
  let E := P.filter (fun y => 2≤(C y).card)
  have hsub : D.image (fun i => c (i+1)) ⊆ E := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
    have hik := mem_range.mp hi1
    have pos := card_pos.mpr ⟨_,child i hik⟩
    exact mem_filter.mpr ⟨hm (i+1) (by omega), by omega⟩
  have hlt := chain_lt hed
  have hinj : Set.InjOn (fun i => c (i+1)) D := by
    intro i hi j hj he
    have hik := mem_range.mp (mem_filter.mp hi).1
    have hjk := mem_range.mp (mem_filter.mp hj).1
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((hlt (j+1) (by omega) (i+1) (by omega)).ne he)
    · exact h
    · exact False.elim ((hlt (i+1) (by omega) (j+1) (by omega)).ne he.symm)
  have hc := card_le_card hsub
  rwa [card_image_iff.mpr hinj] at hc




private theorem smooth23 {h : ℕ} (hn : h≠0) (hs : h.primeFactors ⊆ ({2,3} : Finset ℕ)) :
    h=2^(h.factorization 2)*3^(h.factorization 3) := by
  calc h = ∏ r∈h.primeFactors, r^(h.factorization r) := Nat.prod_primeFactors_pow_factorization hn
       _ = ∏ r∈({2,3}:Finset ℕ), r^(h.factorization r) := by
         apply Finset.prod_subset hs
         intro r hr miss
         have prime : r.Prime := by
           simp only [Finset.mem_insert,Finset.mem_singleton] at hr
           rcases hr with rfl|rfl <;> decide
         have nd : ¬r∣h := fun d => miss (Nat.mem_primeFactors.mpr ⟨prime,d,hn⟩)
         simp [Nat.factorization_eq_zero_of_not_dvd nd]
       _ = _ := Finset.prod_pair (by decide)

private theorem unary {P : Finset ℕ} {x y : ℕ}
    (closed : ∀ r : ℕ, r.Prime → r≠2 → r≠3 → r∣y+1 → r∈P)
    (noSquare : ¬x*x∣y+1)
    (one : P.filter (fun r => r∣y+1) = {x}) :
    ∃ b d : ℕ, y+1=2^b*3^d*x := by
  have xmem : x ∈ P.filter (fun r => r∣y+1) := one ▸ Finset.mem_singleton_self x
  obtain ⟨h,heq⟩ := (Finset.mem_filter.mp xmem).2
  have h0 : h≠0 := by rintro rfl; simp at heq
  have smooth : h.primeFactors ⊆ ({2,3}:Finset ℕ) := by
    intro r hr
    by_contra no
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at no
    have div := Nat.dvd_of_mem_primeFactors hr
    have divy : r∣y+1 := heq ▸ div.mul_left x
    have rm := closed r (Nat.prime_of_mem_primeFactors hr) no.1 no.2 divy
    have cm : r∈P.filter (fun r => r∣y+1) := Finset.mem_filter.mpr ⟨rm,divy⟩
    have eq : r=x := Finset.mem_singleton.mp (one ▸ cm)
    subst r
    exact noSquare (heq ▸ Nat.mul_dvd_mul_left x div)
  exact ⟨h.factorization 2,h.factorization 3,by rw [heq,←smooth23 h0 smooth,Nat.mul_comm]⟩

private theorem leaf_iff {P : Finset ℕ} {y : ℕ}
    (hp : ∀ x∈P,x.Prime ∧ x≠2 ∧ x≠3)
    (closed : ∀ r : ℕ, r.Prime → r≠2 → r≠3 → r∣y+1 → r∈P) :
    (P.filter (fun r => r∣y+1)).card=0 ↔ (y+1).primeFactors ⊆ ({2,3}:Finset ℕ) := by
  constructor
  · intro card r hr
    by_contra no
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at no
    have d := Nat.dvd_of_mem_primeFactors hr
    have rm := closed r (Nat.prime_of_mem_primeFactors hr) no.1 no.2 d
    have cm : r∈P.filter (fun r => r∣y+1) := Finset.mem_filter.mpr ⟨rm,d⟩
    rw [Finset.card_eq_zero.mp card] at cm
    exact Finset.notMem_empty _ cm
  · intro hs
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hh
    obtain ⟨rm,d⟩ := Finset.mem_filter.mp hh
    obtain ⟨rp,r2,r3⟩ := hp _ rm
    have bad := hs (Nat.mem_primeFactors.mpr ⟨rp,d,Nat.succ_ne_zero _⟩)
    simp [r2,r3] at bad



def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    let seeds := (2 ^ n.factorization 2 + 1) * (1 + 3 ^ n.factorization 3)
    (P.filter (fun y => (y+1).primeFactors ⊆ ({2,3} : Finset ℕ))).card ≤
      B + (P.filter (fun x => x ∣ seeds)).card

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    ∀ (l : ℕ) (c : ℕ → ℕ), (∀ i≤l, c i∈P) →
      (∀ i<l, c i<c (i+1) ∧ ∃ a b : ℕ, c (i+1)+1 = 2^a * 3^b * c i) → l≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3.H3 := by
  rintro ⟨J,hJ⟩ ⟨L,hL⟩
  refine ⟨(L+1)*(J+1), ?_⟩
  intro n hn sole high bans3 bans2 div35
  dsimp only
  intro k c hm edges _
  let P := (n.primeFactors.erase 2).filter (fun r => r ≠ 3)
  let C := fun y : ℕ => P.filter (fun x => x ∣ y+1)
  let seed := (2 ^ n.factorization 2 + 1) * (1 + 3 ^ n.factorization 3)
  let denom := 2 ^ (n.factorization 2 + 1) * 3 ^ n.factorization 3
  have rp (r : ℕ) (hr : r∈P) : r.Prime ∧ r≠2 ∧ r≠3 := by
    obtain ⟨m, h3⟩ := Finset.mem_filter.mp hr
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase m), Finset.ne_of_mem_erase m,h3⟩
  have three := ((sole 3).mpr rfl).2.2
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,(dvd_pow_self 3 (by decide : 2≠0)).trans three,hn.2.ne'⟩
  have simple (r : ℕ) (hr : r∈n.primeFactors) (h2 : r≠2) (h3 : r≠3) : n.factorization r=1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have lt : ¬2≤n.factorization r := fun e => h3 ((sole r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr e⟩)
    omega
  obtain ⟨hpr, bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3 (by decide) simple
  simp only [Finset.mem_singleton] at hpr bal
  have cop (x : ℕ) (hx : x∈P) : ¬x∣denom := by
    obtain ⟨pp,p2,p3⟩ := rp x hx
    intro h
    rcases pp.dvd_mul.mp h with h | h
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))
    · exact p3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow h))
  obtain ⟨uniq,roots⟩ := component_tiling P (B:=seed) (K:=denom) (fun x hx => (rp x hx).1) cop bal
  have eq := forest_balance P C (fun _ _ => Finset.filter_subset _ _) (by
    intro x y z hy hz hxy hxz
    obtain ⟨hx,d1⟩ := Finset.mem_filter.mp hxy
    exact uniq x y z hx hy hz d1 (Finset.mem_filter.mp hxz).2)
  have rEq : P \ P.biUnion C = P.filter (fun x => x ∣ seed) := roots
  rw [rEq] at eq
  have close := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3.closure_and_uniqueness hn sole).1
  have leaves : P.filter (fun y => (C y).card=0) ⊆
      P.filter (fun y => (y+1).primeFactors ⊆ ({2,3}:Finset ℕ)) := by
    intro y hy
    obtain ⟨ym,zero⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨ym,(leaf_iff rp (fun r pr r2 r3 => close r pr r2 r3 y ym)).mp zero⟩
  have budget := hJ n hn sole high bans3 bans2 div35
  change (P.filter (fun y => (y+1).primeFactors ⊆ ({2,3}:Finset ℕ))).card ≤
    J+(P.filter (fun x => x∣seed)).card at budget
  have branch := branch_card_le P C
  have leafCount := Finset.card_le_card leaves
  have count := branch_indices (P:=P) C hm (fun i hi => (edges i hi).1) (by
    intro i hi
    exact Finset.mem_filter.mpr ⟨hm i (by omega),(edges i hi).2⟩)
  have rare : ((Finset.range k).filter (fun i => ¬ (C (c (i+1))).card=1)).card ≤ J := by omega
  have hK := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=n.factorization 3) Nat.prime_three
  obtain ⟨_,_,_,_,_,noSq,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hpr hK bal
  have stretch (s l : ℕ) (sk : s+l≤k) (one : ∀ j<l, (C (c (s+j+1))).card=1) : l≤L := by
    apply hL n hn sole high bans3 bans2 div35 l (fun j => c (s+j))
    · intro j hj; exact hm (s+j) (by omega)
    · intro j hj
      have ix : s+j<k := by omega
      have xm := hm (s+j) (by omega)
      have ym := hm (s+j+1) (by omega)
      have edge := edges (s+j) ix
      have child : c (s+j) ∈ C (c (s+j+1)) := Finset.mem_filter.mpr ⟨xm,edge.2⟩
      have singleton : C (c (s+j+1)) = {c (s+j)} := by
        obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (one j hj)
        rw [hw] at child ⊢
        rw [Finset.mem_singleton.mp child]
      obtain ⟨pp,p2,p3⟩ := rp _ xm
      have nsq := noSq _ pp p2 (by simpa using p3) _ ym
      exact ⟨edge.1,unary (P:=P) (x:=c (s+j)) (y:=c (s+j+1))
        (fun r pr r2 r3 => close r pr r2 r3 _ ym) nsq singleton⟩
  exact (count_bound (fun i => (C (c (i+1))).card=1) stretch).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right rare 1))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R2
