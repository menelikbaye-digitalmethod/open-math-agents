import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
import Mathlib

-- Credit: @cfopuser

/-! The small-prime shortlist and forced pair below come from @Dolcruz’s accepted reduction #48191. The exact subproduct gap and the new tail cutoff yield a bounded least terminal prime. -/

namespace OMA.SoleEleven223Prefixes

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3

theorem exclude_prefix {P : Finset ℕ} {m e : ℕ} (V : List ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 14 ≤ m) (he : 6 ≤ e)
    (hm4 : m%4=2) (he4 : e%4=2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (cl : ∀ p ∈ P, p<43999 → p ∈ V)
    (mem : ∀ q ∈ ([3,5,31,61]:List ℕ), q ∈ V)
    (num : (1+1/(2:ℚ)^14)*(1+1/(11:ℚ)^6) *
      ((∏ p ∈ V.toFinset,(1+1/(p:ℚ))) *
       (((44000:ℚ)/43998)^(V.filter (fun q => q ∉ ([3,5,31,61]:List ℕ))).length *
         (((44000:ℚ)/43996)^5*(11^5/(11^5-5))))) < 2) : False := by
  classical
  let D : List ℕ := [3,5,31,61]
  let Q := P.filter (fun p => p ∉ D)
  let X := V.filter (fun p => p ∉ D)
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have rul := source_rules hP E hm4 he4
  obtain ⟨_,_,uniq,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have sub {p : ℕ} (hp : p ∈ Q) : p ∈ P := (Finset.mem_filter.mp hp).1
  have noD {p : ℕ} (hp : p ∈ Q) : p ∉ D := (Finset.mem_filter.mp hp).2
  have clQ : ∀ p ∈ Q, p<43999 → p ∈ X := fun p hp h =>
    List.mem_filter.mpr ⟨cl p (sub hp) h, by simpa using noD hp⟩
  have tail := upper_tail (P:=Q) (X:=X) (N:=43999) (J:=5) (by decide) (by decide)
    (fun _ hp => hP _ (sub hp)) (by
      intro q hq h2 h11 p hp hd
      obtain ⟨hmem,⟨a,b,c,d⟩,_⟩ := rul p (sub hp) q hq h2 h11 hd
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      intro h
      simp only [D,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h
      · exact noD hp (by rw [a h]; decide)
      · exact c h
      · exact noD hp (by rw [b h]; decide)
      · exact d h)
    (fun q hq h2 h11 p hp t ht => uniq q hq h2 (by simpa using h11) p (sub hp) t (sub ht)) clQ
  have ident : P.filter (fun p => p ∉ V) = Q.filter (fun p => p ∉ X) := by
    ext p
    by_cases hd : p ∈ D
    · have hv := mem p hd
      simp [Q,hd,hv]
    · simp [Q,X,hd]
  have small : ∏ p ∈ P.filter (fun p => p ∈ V), W p ≤ ∏ p ∈ V.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => by dsimp [W]; positivity)
      (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
  have outside : ∏ p ∈ P.filter (fun p => p ∉ V), W p ≤
      ((44000:ℚ)/43998)^X.length * (((44000:ℚ)/43996)^5*(11^5/(11^5-5))) := by
    rw [ident]
    convert tail using 1 <;> norm_num [W]
  have a : 1/(2:ℚ)^m ≤ 1/2^14 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hm)
  have b : 1/(11:ℚ)^e ≤ 1/11^6 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) he)
  have seed := mul_le_mul (add_le_add_right a 1) (add_le_add_right b 1)
    (by positivity : (0:ℚ) ≤ 1+1/11^e) (by norm_num : (0:ℚ) ≤ 1+1/2^14)
  have pos : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have bal := balance_q hP E
  change (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e)*(∏ p ∈ P,W p)=2 at bal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ V) W] at bal
  have tot := mul_le_mul seed
    (mul_le_mul small outside (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (by norm_num)
  rw [bal] at tot
  exact (not_lt_of_ge tot) num

theorem narrow {P : Finset ℕ} {U V B : List ℕ}
    (primeU : ∀ q ∈ U,q.Prime) (cl : ∀ p ∈ P,p<43999 → p ∈ U)
    (closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ∀ p ∈ P,q ∣ p+1 → q ∈ P)
    (ban : ∀ p ∈ P,p ∉ B)
    (check : U.all (fun p => V.contains p || B.contains p ||
      U.any (fun q => decide (q ∣ p+1 ∧ q<p ∧ q ∉ V ∧ q ≠ 2 ∧ q ≠ 11))) = true) :
    ∀ p ∈ P,p<43999 → p ∈ V := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hn
    have row := List.all_eq_true.mp check p (cl p hp hn)
    simp only [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at row
    rcases row with (v|b)|⟨q,qu,hd,lt,nv,h2,h11⟩
    · exact v
    · exact (ban p hp b).elim
    · exact (nv (ih q lt (closed q (primeU q qu) h2 h11 p hp hd) (by omega))).elim

theorem shortlist {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m%4=2) (he4 : e%4=2) (h223 : 223 ∈ P)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p) :
    ∀ p ∈ P,p<43999 → p ∈ ([3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271]:List ℕ) := by
  have rul := source_rules hP E hm4 he4
  have cl := global_candidates hP no11 no13 rul
  obtain ⟨_,_,unq,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have primeU : ∀ q ∈ ([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461]:List ℕ), q.Prime := by
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact shrink_quick (U:=[3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461]) (y:=223) (b:=true) primeU cl
    (fun q hq h2 h11 p hp hd => (rul p hp q hq h2 h11 hd).1)
    (fun p hp _ hd => unq 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide))
    (fun _ => rfl) (by
      apply List.all_eq_true.mpr
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)

theorem forced_pair {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m%4=2) (he4 : e%4=2) (h223 : 223 ∈ P)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p) : 241 ∈ P ∧ 967 ∈ P := by
  have rul := source_rules hP E hm4 he4
  have cl := shortlist hP no11 no13 hm he hm4 he4 h223 E
  have closed := fun q hq h2 h11 p hp hd => (rul p hp q hq h2 h11 hd).1
  obtain ⟨_,_,unq,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have primeC : ∀ q ∈ ([3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271]:List ℕ), q.Prime := by
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have cut (V B : List ℕ) (ban : ∀ p ∈ P, p ∉ B)
      (test : ([3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271]:List ℕ).all (fun p => V.contains p || B.contains p ||
        ([3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271]:List ℕ).any (fun q => decide (q ∣ p+1 ∧ q<p ∧ q ∉ V ∧ q ≠ 2 ∧ q ≠ 11))) = true)
      (mem : ([3,5,31,61]:List ℕ).all (fun p => V.contains p)=true)
      (num : (1+1/(2:ℚ)^14)*(1+1/(11:ℚ)^6) *
        ((∏ p ∈ V.toFinset,(1+1/(p:ℚ))) *
         (((44000:ℚ)/43998)^(V.filter (fun q => q ∉ ([3,5,31,61]:List ℕ))).length *
           (((44000:ℚ)/43996)^5*(11^5/(11^5-5))))) < 2) : False := by
    exact exclude_prefix V hP hm he hm4 he4 E (narrow primeC cl closed ban test)
      (fun q hq => List.contains_iff_mem.mp (List.all_eq_true.mp mem q hq)) num
  constructor
  · by_contra n241
    refine cut [3, 5, 7, 31, 43, 61, 127, 223, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] [241] ?_ ?_ ?_ ?_
    · intro p hp hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      subst p
      exact n241 hp
    · decide
    · decide
    · decide +kernel
  · by_contra n967
    by_cases h1783 : 1783 ∈ P
    · have n9811 : 9811 ∉ P := fun hp => (by decide : 9811 ≠ 1783)
        (unq 223 (by norm_num) (by decide) (by decide) 9811 hp 1783 h1783 (by decide) (by decide))
      by_cases h5503 : 5503 ∈ P
      · have n30271 : 30271 ∉ P := fun hp => (by decide : 30271 ≠ 5503)
          (unq 43 (by decide) (by decide) (by decide) 30271 hp 5503 h5503 (by decide) (by decide))
        refine cut [3, 5, 7, 31, 43, 61, 127, 223, 241, 1783, 5323, 5503, 8191, 16381] [967, 9811, 30271] ?_ ?_ ?_ ?_
        · intro p hp hb
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact n967 hp
          · exact n9811 hp
          · exact n30271 hp
        · decide
        · decide
        · decide +kernel
      ·
        refine cut [3, 5, 7, 31, 43, 61, 127, 223, 241, 1783, 5323, 8191, 16381, 30271] [967, 9811, 5503] ?_ ?_ ?_ ?_
        · intro p hp hb
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact n967 hp
          · exact n9811 hp
          · exact h5503 hp
        · decide
        · decide
        · decide +kernel
    ·
      refine cut [3, 5, 7, 31, 43, 61, 127, 223, 241, 5323, 5503, 8191, 9811, 16381, 30271] [967, 1783] ?_ ?_ ?_ ?_
      · intro p hp hb
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with rfl | rfl
        · exact n967 hp
        · exact h1783 hp
      · decide
      · decide
      · decide +kernel

end OMA.SoleEleven223Prefixes

open scoped BigOperators

namespace OMA.SoleEleven223

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3 (source_rules)
open OMA.SoleEleven223Prefixes
  (shortlist exclude_prefix)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- Leaving out 43 also removes 5503 and 30271, whose successors are
divisible by 43. The remaining prefix has insufficient abundance. -/
theorem forced_43 {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (h223 : 223 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    43 ∈ P := by
  by_contra h43
  have rules := source_rules hP E hm4 he4
  have prime43 : Nat.Prime 43 := by norm_num
  have h5503 : 5503 ∉ P := fun hp =>
    h43 (rules 5503 hp 43 prime43 (by decide) (by decide) (by decide)).1
  have h30271 : 30271 ∉ P := fun hp =>
    h43 (rules 30271 hp 43 prime43 (by decide) (by decide) (by decide)).1
  have cl := shortlist hP no11 no13 hm he hm4 he4 h223 E
  let V : List ℕ := [3, 5, 7, 31, 61, 127, 223, 241, 967, 1783, 1933, 5323, 8191, 9811, 16381]
  have check :
      ([3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811,
          16381, 30271] : List ℕ).all
        (fun p => decide (p = 43 ∨ p = 5503 ∨ p = 30271 ∨ p ∈ V)) = true := by
    dsimp only [V]
    decide
  have hV : ∀ p ∈ P, p < 43999 → p ∈ V := by
    intro p hp hlt
    have h := of_decide_eq_true (List.all_eq_true.mp check p (cl p hp hlt))
    rcases h with rfl | rfl | rfl | hv
    · exact (h43 hp).elim
    · exact (h5503 hp).elim
    · exact (h30271 hp).elim
    · exact hv
  apply exclude_prefix V hP hm he hm4 he4 E hV
  · have hbase : ([3, 5, 31, 61] : List ℕ).all (fun q => V.contains q) = true := by
      dsimp only [V]
      decide
    intro q hq
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hbase q hq)
  · dsimp only [V]
    decide +kernel

end OMA.SoleEleven223

open scoped BigOperators

namespace OMA.SoleEleven223

private def gapCore : Finset ℕ := {3, 5, 7, 31, 43, 61, 127, 223, 241, 967}

private def gapOptional : Finset ℕ := {1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271}

private def prefixWeight (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem check_prefix_gap : ∀ E ∈ gapOptional.powerset,
    prefixWeight (gapCore ∪ E) < 2 →
      prefixWeight (gapCore ∪ E) ≤ 2 * (1 - 8 / 1000000) := by
  decide +kernel

/-- Every candidate prefix with abundance below two is separated from two by
a uniform rational gap. -/
theorem prefix_gap {P : Finset ℕ}
    (hlo : ({3, 5, 7, 31, 43, 61, 127, 223, 241, 967} : Finset ℕ) ⊆ P)
    (hhi : P ⊆ ({3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503,
      8191, 9811, 16381, 30271} : Finset ℕ))
    (hprod : (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 2) :
    (∏ p ∈ P, (1 + 1 / (p : ℚ))) ≤ (2 : ℚ) * (1 - 8 / 1000000) := by
  have hlo' : gapCore ⊆ P := hlo
  have hsplit : ({3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 5323, 5503,
      8191, 9811, 16381, 30271} : Finset ℕ) = gapCore ∪ gapOptional := by decide
  let E := P \ gapCore
  have hE : E ⊆ gapOptional := by
    intro p hp
    obtain ⟨hpP, hpCore⟩ := Finset.mem_sdiff.mp hp
    have hpU := hhi hpP
    rw [hsplit] at hpU
    exact (Finset.mem_union.mp hpU).resolve_left hpCore
  have hP : P = gapCore ∪ E := by
    ext p
    rw [Finset.mem_union]
    constructor
    · intro hp
      by_cases h : p ∈ gapCore
      · exact Or.inl h
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hp, h⟩)
    · rintro (hp | hp)
      · exact hlo' hp
      · exact (Finset.mem_sdiff.mp hp).1
  have h := check_prefix_gap E (Finset.mem_powerset.mpr hE)
  rw [← hP] at h
  exact h hprod

end OMA.SoleEleven223

open scoped BigOperators

namespace OMA.SoleEleven223

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
  (upper_tail source_rules balance_q)
open OMA.SoleEleven223Prefixes
  (shortlist forced_pair)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem medium_prime {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (hm : 26 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (h7 : 7 ∈ P) (h127 : 127 ∈ P) (h223 : 223 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    ∃ q ∈ P, 43999 ≤ q ∧ q < 9000000 := by
  classical
  have h14 : 14 ≤ m := by omega
  have h43 := forced_43 hP no11 no13 h14 he hm4 he4 h223 E
  obtain ⟨h241, h967⟩ := forced_pair hP no11 no13 h14 he hm4 he4 h223 E
  have hshort := shortlist hP no11 no13 h14 he hm4 he4 h223 E
  have rules := source_rules hP E hm4 he4
  obtain ⟨_, seed2, unique, _, _, _, seed11, _⟩ :=
    facts hP (prime_dvd_prime_pow (z := 11) (e := e) (by decide)) E
  have h5 := seed2 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one hm4)
  have h11seed : 61 ∣ 1 + 11^e :=
    (show 61 ∣ 1 + 11^2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he4)
  have h61 := seed11 61 (by decide) (by decide) (by decide) h11seed
  have h3 := (rules 5 h5 3 (by decide) (by decide) (by decide) (by decide)).1
  have h31 := (rules 61 h61 31 (by decide) (by decide) (by decide) (by decide)).1
  let X : List ℕ := [3,5,7,31,43,61,127,223,241,967,1783,1933,5323,5503,8191,9811,16381,30271]
  let W (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
  let F := P.filter (fun p => p ∈ X)
  let G := P.filter (fun p => p ∉ X)
  have core : ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ) ⊆ F := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      apply Finset.mem_filter.mpr
      exact ⟨by assumption, by dsimp only [X]; decide⟩
  have small : F ⊆ ({3,5,7,31,43,61,127,223,241,967,1783,1933,5323,5503,8191,9811,16381,30271}
      : Finset ℕ) := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    simpa only [X, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] using h
  have oneW (p : ℕ) : 1 ≤ W p := le_add_of_nonneg_right (by positivity)
  have posF : 0 < ∏ p ∈ F, W p := Finset.prod_pos fun p _ =>
    zero_lt_one.trans_le (oneW p)
  have oneG : 1 ≤ ∏ p ∈ G, W p := by
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod (s := G) (f := fun _ => (1 : ℚ)) (g := W)
        (fun _ _ => zero_le_one) (fun p _ => oneW p))
  have balance := balance_q hP E
  change (1 + 1 / (2:ℚ)^m) * (1 + 1 / (11:ℚ)^e) * (∏ p ∈ P, W p) = 2 at balance
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) W] at balance
  change (1 + 1 / (2:ℚ)^m) * (1 + 1 / (11:ℚ)^e) *
    ((∏ p ∈ F, W p) * ∏ p ∈ G, W p) = 2 at balance
  have seed_gt : (1:ℚ) < (1 + 1 / (2:ℚ)^m) * (1 + 1 / (11:ℚ)^e) := by
    calc
      1 < 1 + 1 / (2:ℚ)^m := lt_add_of_pos_right _ (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
                (le_add_of_nonneg_right (by positivity))
  have prod_lt : (∏ p ∈ F, W p) < 2 := by
    calc
      _ < ((1 + 1 / (2:ℚ)^m) * (1 + 1 / (11:ℚ)^e)) * (∏ p ∈ F, W p) := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right seed_gt posF
      _ ≤ ((1 + 1 / (2:ℚ)^m) * (1 + 1 / (11:ℚ)^e)) *
          (∏ p ∈ F, W p) * (∏ p ∈ G, W p) :=
        le_mul_of_one_le_right (by positivity) oneG
      _ = 2 := by simpa only [mul_assoc] using balance
  have gap := prefix_gap core small prod_lt
  change (∏ p ∈ F, W p) ≤ 2 * (1 - 8 / 1000000) at gap
  apply Classical.byContradiction
  intro hnone
  have containsSmall : ∀ p ∈ P, p < 9000000 → p ∈ X := by
    intro p hp hlt
    by_cases hsmall : p < 43999
    · exact hshort p hp hsmall
    · exact (hnone ⟨p, hp, by omega, hlt⟩).elim
  have tail := upper_tail (P := P) (X := X) (N := 9000000) (J := 7)
    (by decide) (by decide) hP
    (fun q hq q2 q11 p hp hd => (rules p hp q hq q2 q11 hd).1)
    (fun q hq h2 h11 => unique q hq h2 (by simpa using h11)) containsSmall
  have tailBound : (∏ p ∈ G, W p) ≤
      ((9000001:ℚ)/8999999)^18 *
      (((9000001:ℚ)/8999997)^7 * ((11:ℚ)^7 / (11^7 - 5))) := by
    convert tail using 1
    norm_num [X, G, W]
  have hmseed : 1 / (2:ℚ)^m ≤ 1 / (2:ℚ)^26 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heseed : 1 / (11:ℚ)^e ≤ 1 / (11:ℚ)^6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have seedTwo : (1:ℚ) + 1/2^m ≤ 1 + 1/2^26 := by linarith only [hmseed]
  have seedEleven : (1:ℚ) + 1/11^e ≤ 1 + 1/11^6 := by linarith only [heseed]
  have seeds := mul_le_mul seedTwo seedEleven
    (by positivity : (0:ℚ) ≤ 1 + 1/(11:ℚ)^e) (by positivity : (0:ℚ) ≤ 1 + 1/(2:ℚ)^26)
  have bound := mul_le_mul seeds (mul_le_mul gap tailBound (zero_le_one.trans oneG) (by norm_num))
    (mul_nonneg posF.le (zero_le_one.trans oneG)) (by positivity)
  rw [balance] at bound
  exact (not_lt_of_ge bound) (by decide +kernel)

end OMA.SoleEleven223

namespace OMA.SoleEleven223

/-- The least simple prime in the medium range has no medium simple divisor of its successor. -/
theorem terminal_of_medium {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hclosed : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → ∀ p ∈ P, t ∣ p + 1 → t ∈ P)
    (hmedium : ∃ q ∈ P, 43999 ≤ q ∧ q < 9000000) :
    ∃ q ∈ P, 43999 ≤ q ∧ q < 9000000 ∧
      ∀ t : ℕ, t.Prime → t ∣ q + 1 → t = 2 ∨ t = 11 ∨ t < 43999 := by
  classical
  let pred : ℕ → Prop := fun q => q ∈ P ∧ 43999 ≤ q ∧ q < 9000000
  have hex : ∃ q, pred q := hmedium
  let q := Nat.find hex
  have hq : pred q := Nat.find_spec hex
  refine ⟨q, hq.1, hq.2.1, hq.2.2, ?_⟩
  intro t ht hd
  by_cases ht2 : t = 2
  · exact Or.inl ht2
  by_cases ht11 : t = 11
  · exact Or.inr (Or.inl ht11)
  refine Or.inr (Or.inr ?_)
  by_contra! htlarge
  have hqodd : q % 2 = 1 := (hP q hq.1).1.eq_two_or_odd.resolve_left (hP q hq.1).2
  have htodd : t % 2 = 1 := ht.eq_two_or_odd.resolve_left ht2
  have htlt : t < q := by
    obtain ⟨k, hk⟩ := hd
    by_cases hk0 : k = 0
    · simp [hk0] at hk
    by_cases hk1 : k = 1
    · rw [hk1, mul_one] at hk
      omega
    have hk2 : 2 ≤ k := by omega
    have hle : t * 2 ≤ t * k := Nat.mul_le_mul_left t hk2
    rw [← hk] at hle
    omega
  have htP : t ∈ P := hclosed t ht ht2 ht11 q hq.1 hd
  have hqle : q ≤ t := Nat.find_min' hex (show pred t from ⟨htP, htlarge, htlt.trans hq.2.2⟩)
  exact (not_lt_of_ge hqle) htlt

end OMA.SoleEleven223

open scoped BigOperators

namespace OMA.SoleEleven223

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3 (source_rules)

theorem for_n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm4 : padicValNat 2 n % 4 = 2) (hm : 26 ≤ padicValNat 2 n)
    (h7 : 7 ∣ n) (h13 : ¬13 ∣ n) (h127 : 127 ∣ n) (h223 : 223 ∣ n) :
    43 ∣ n ∧ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ n.factorization q = 1 ∧
      43999 ≤ q ∧ q < 9000000 ∧ q % 3 = 1 ∧
      ∀ t : ℕ, t.Prime → t ∣ q + 1 → t = 2 ∨ t = 11 ∨ t < 43999 := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({11} : Finset ℕ))
  let m := padicValNat 2 n
  let e := n.factorization 11
  have n0 : n ≠ 0 := hn.2.ne'
  have n11 : 11 ∣ n := (dvd_pow_self 11 two_ne_zero).trans ((hs 11).mpr rfl).2.2
  have h11pf := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 11), n11, n0⟩
  have simple {p : ℕ} (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h11 : p ≠ 11) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    have square := (pr.pow_dvd_iff_le_factorization n0).mpr (show 2 ≤ n.factorization p by omega)
    exact h11 ((hs p).mp ⟨pr, h2, square⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one hn h11pf (by decide) (fun _ h h2 h11 => simple h h2 h11)
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have mem {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have mem11 {p : ℕ} (hp : p ∈ P) : p ≠ 11 := by
    rintro rfl
    exact (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self _)
  have from_dvd {p : ℕ} (pr : p.Prime) (p2 : p ≠ 2) (p11 : p ≠ 11) (hp : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2, Nat.mem_primeFactors.mpr ⟨pr,hp,n0⟩⟩,
      by simpa only [Finset.mem_singleton] using p11⟩
  have no11 : 11 ∉ P := fun h => mem11 h rfl
  have no13 : 13 ∉ P := fun h => h13 (Nat.dvd_of_mem_primeFactors (mem h))
  have p7 := from_dvd (by norm_num : Nat.Prime 7) (by decide) (by decide) h7
  have p127 := from_dvd (by norm_num : Nat.Prime 127) (by decide) (by decide) h127
  have p223 := from_dvd (by norm_num : Nat.Prime 223) (by decide) (by decide) h223
  have p43 := forced_43 hP no11 no13 (show 14 ≤ m from le_trans (by decide) hm)
    h6 hm4 he4 p223 E
  have medium := medium_prime hP no11 no13 hm h6 hm4 he4 p7 p127 p223 E
  have rules := source_rules hP E hm4 he4
  obtain ⟨q, hq, lo, hi, terminal⟩ := terminal_of_medium hP
    (fun t pr t2 t11 p hp hd => (rules p hp t pr t2 t11 hd).1) medium
  have qprime := (hP q hq).1
  have not3 : ¬3 ∣ q := fun h =>
    (by omega : 3 ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qprime).mp h)
  have notNext3 : ¬3 ∣ q + 1 := fun h =>
    (by omega : q ≠ 5) ((rules q hq 3 Nat.prime_three (by decide) (by decide) h).2.1.1 rfl)
  have residue : q % 3 = 1 := by omega
  exact ⟨Nat.dvd_of_mem_primeFactors (mem p43), q, qprime,
    Nat.dvd_of_mem_primeFactors (mem hq), simple (mem hq) (hP q hq).2 (mem11 hq),
    lo, hi, residue, terminal⟩

end OMA.SoleEleven223

namespace OMA.SoleEleven223

/-- Test the cutoff before multiplying the two prime powers. -/
private def cappedPureTerminal (i j : ℕ) : ℕ :=
  if (2 : ℕ) ^ i ≤ 9000000 / 11 ^ j then 2 ^ i * 11 ^ j - 1 else 0

private def pureTerminalDivisor : ℕ → ℕ → ℕ
  | 21, 0 => 7
  | 23, 0 => 47
  | 12, 1 => 5
  | 14, 1 => 229
  | 16, 1 => 5
  | 18, 1 => 743
  | 9, 2 => 41
  | 11, 2 => 7
  | 13, 2 => 23
  | 15, 2 => 17
  | 6, 3 => 7
  | 8, 3 => 5
  | 10, 3 => 83
  | 12, 3 => 5
  | 5, 4 => 257
  | 7, 4 => 7
  | 0, 5 => 2
  | 2, 5 => 7
  | 4, 5 => 5
  | 1, 6 => 457
  | _, _ => 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem pureTerminalCheck :
    ∀ i ∈ Finset.range 24, ∀ j ∈ Finset.range 7,
      let q := cappedPureTerminal i j
      let d := pureTerminalDivisor i j
      43999 ≤ q → q % 3 = 1 →
        q ∈ ({117127, 131071, 524287, 7496191} : Finset ℕ) ∨ (1 < d ∧ d < q ∧ d ∣ q) := by
  decide +kernel

theorem pure_terminal_sieve_of_succ {q i j : ℕ} (hshape : q + 1 = 2 ^ i * 11 ^ j)
    (hsmall : 43999 ≤ q) (hlarge : q < 9000000) (hq : q.Prime) (hmod : q % 3 = 1) :
    q ∈ ({117127, 131071, 524287, 7496191} : Finset ℕ) := by
  have htwo : (2 : ℕ) ^ i ≤ q + 1 := by
    rw [hshape]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have heleven : (11 : ℕ) ^ j ≤ q + 1 := by
    rw [hshape]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hi : i < 24 := by
    by_contra! hk
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    norm_num at h
    omega
  have hj : j < 7 := by
    by_contra! hk
    have h := Nat.pow_le_pow_right (by decide : 0 < 11) hk
    norm_num at h
    omega
  have hfit : 2 ^ i ≤ 9000000 / 11 ^ j := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (11 : ℕ) ^ j)).mpr
    rw [← hshape]
    omega
  have hvalue : cappedPureTerminal i j = q := by
    simp only [cappedPureTerminal, if_pos hfit, ← hshape, Nat.add_sub_cancel]
  have h := pureTerminalCheck i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj)
  dsimp only at h
  rw [hvalue] at h
  rcases h hsmall hmod with hm | ⟨h1, hlt, hd⟩
  · exact hm
  · rcases (Nat.dvd_prime hq).mp hd with he | he <;> omega

theorem pure_terminal_sieve {q i j : ℕ} (hshape : q = 2 ^ i * 11 ^ j - 1)
    (hsmall : 43999 ≤ q) (hlarge : q < 9000000) (hq : q.Prime) (hmod : q % 3 = 1) :
    q ∈ ({117127, 131071, 524287, 7496191} : Finset ℕ) := by
  have hpos : 0 < (2 : ℕ) ^ i * 11 ^ j := by positivity
  exact pure_terminal_sieve_of_succ (i := i) (j := j) (by omega) hsmall hlarge hq hmod

end OMA.SoleEleven223

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    26 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 127 ∣ p + 1 ∧ 77977 ≤ p) →
    223 ∣ n → 43 ∣ n →
    (117127 ∣ n ∨ 131071 ∣ n ∨ 524287 ∣ n ∨ 7496191 ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    26 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 127 ∣ p + 1 ∧ 77977 ≤ p) →
    223 ∣ n → 43 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ n.factorization q = 1 ∧ 43999 ≤ q ∧ q < 9000000 ∧ q % 3 = 1 ∧
      (∀ t : ℕ, t.Prime → t ∣ q + 1 → t = 2 ∨ t = 11 ∨ t < 43999) ∧
      ∃ c : ℕ, c.Prime ∧ c ∣ q + 1 ∧ c ≠ 2 ∧ c ≠ 11) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3.H1 := by
  rintro ⟨A1, bound1⟩ ⟨A2, bound2⟩
  refine ⟨max 25 (max A1 A2), ?_⟩
  intro n hn hs h6 he4 h4 h20 h28 h7 h13 _ h127 hsrc h223
  by_cases h26 : 26 ≤ padicValNat 2 n
  · obtain ⟨h43, q, hqPrime, hqDvd, hqSimple, hlo, hhi, hres, hterminal⟩ :=
      OMA.SoleEleven223.for_n hn hs h6 he4 h4 h26 h7 h13 h127 h223
    by_cases hpure : ∀ t : ℕ, t.Prime → t ∣ q + 1 → t = 2 ∨ t = 11
    · obtain ⟨i, j, shape⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 11)
        (by omega) (fun t ht ht2 hd => (hpure t ht hd).resolve_left ht2)
      have cases := OMA.SoleEleven223.pure_terminal_sieve_of_succ shape hlo hhi hqPrime hres
      simp only [Finset.mem_insert, Finset.mem_singleton] at cases
      have divs : 117127 ∣ n ∨ 131071 ∣ n ∨ 524287 ∣ n ∨ 7496191 ∣ n := by
        rcases cases with rfl | rfl | rfl | rfl
        · exact Or.inl hqDvd
        · exact Or.inr (Or.inl hqDvd)
        · exact Or.inr (Or.inr (Or.inl hqDvd))
        · exact Or.inr (Or.inr (Or.inr hqDvd))
      have ha := bound1 n hn hs h6 he4 h4 h20 h28 h7 h13 h26 h127 hsrc h223 h43 divs
      exact ha.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
    · push_neg at hpure
      have ha := bound2 n hn hs h6 he4 h4 h20 h28 h7 h13 h26 h127 hsrc h223 h43
        ⟨q, hqPrime, hqDvd, hqSimple, hlo, hhi, hres, hterminal, hpure⟩
      exact ha.trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  · exact (show padicValNat 2 n ≤ 25 by omega).trans (Nat.le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R3
