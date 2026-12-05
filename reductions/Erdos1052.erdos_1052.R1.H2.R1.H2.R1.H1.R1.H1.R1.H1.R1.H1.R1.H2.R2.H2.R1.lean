import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2

/-!
A prime in the 16r binary seed whose successor uses a forbidden small prime
must be repeated. The same holds when the successor supplies 3, which already
receives its sole copy from 5. Count both this forced prime and 65537 in the
admissibility product. Above the resulting rank cutoff, no positive r-power
level can have a simple prime witness.

The eight original seed witnesses are from @willelfakir's note #299645.
Including 65537 improves six cutoffs and adds three more primes r.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
  (odd_quotient)

theorem rank_seed {a r t q : ℕ} (ha : a % 32 = 16) (ht : 0 < t)
    (hdiv : q ∣ 2 ^ a + 1) (horder : orderOf (-(65536 : ZMod q)) = r ^ t) :
    2 ^ (16*r) + 1 ∣ 2 ^ a + 1 := by
  let m := a / 16
  have hm : Odd m := odd_quotient ha
  have ha' : a = 16 * m := by dsimp [m]; omega
  have hpow : 65536 ^ m = 2 ^ a := by rw [ha', pow_mul]; rfl
  have hz : (65536 : ZMod q)^m + 1 = 0 := by
    have hd := (ZMod.natCast_eq_zero_iff (65536^m+1) q).mpr (hpow.symm ▸ hdiv)
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hd
  have ho : (-(65536 : ZMod q)) ^ m = 1 := by
    rw [hm.neg_pow]
    linear_combination -hz
  have hrt : r ^ t ∣ m := horder ▸ orderOf_dvd_of_pow_eq_one ho
  obtain ⟨u,hu⟩ := (dvd_pow_self r ht.ne').trans hrt
  have huOdd := (Nat.odd_mul.mp (hu ▸ hm)).2
  rw [← hpow, hu, pow_mul]
  rw [pow_mul, show (2 : ℕ)^16 = 65536 by decide]
  simpa only [one_pow] using huOdd.nat_add_dvd_pow_add_pow (65536 ^ r) 1

theorem forced_repeated {n p d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hroot : p ∣ 2 ^ padicValNat 2 n + 1)
    (hd : d.Prime) (hd2 : d ≠ 2) (hshift : d ∣ p+1) (hbad : d = 3 ∨ ¬ d ∣ n) :
    p ∈ S := by
  by_contra hpS
  have hn0 := hn.2.ne'
  have hs {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (hq2 : q ≠ 2) (hqS : q ∉ S) :
      n.factorization q = 1 := by
    have hlow := (hq.dvd_iff_one_le_factorization hn0).mp hqn
    have hhigh : ¬ 2 ≤ n.factorization q := fun h =>
      hqS ((hS q).mpr ⟨hq,hq2,(hq.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hhigh)) hlow
  have hpCoprime := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have hsource := UnitaryForcedKernelPrime.component_dvd hn Nat.prime_two h2
  rw [Nat.factorization_def _ Nat.prime_two] at hsource
  have hpN := (Nat.Coprime.dvd_mul_left hpCoprime).mp (hroot.trans hsource)
  have hp1 := hs hp hpN hp2 hpS
  rcases hbad with rfl | hdn
  · have h5S : 5 ∉ S := fun h => (by decide : ¬ 128 ≤ (5 : ℕ)) (hmin _ h)
    have h51 := hs (q:=5) (by decide) h5 (by decide) h5S
    have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpN,hn0⟩
    have hb : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0⟩
    have hsub : ({p,5} : Finset ℕ) ⊆ n.primeFactors := by simp [Finset.insert_subset_iff,hm,hb]
    have hproduct := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
    simp only [Finset.prod_pair hp5, hp1, h51, pow_one, add_comm 1 p] at hproduct
    have hBoth := (Nat.mul_dvd_mul hshift (by decide : 3 ∣ 1+5)).trans hproduct
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hBoth
    have hSquare : 3^2 ∣ n :=
      (Nat.Coprime.dvd_mul_left (by decide : Nat.Coprime (3*3) 2)).mp hBoth
    exact (by decide : ¬ 128 ≤ (3 : ℕ)) (hmin _ ((hS 3).mpr ⟨hd,hd2,hSquare⟩))
  · have hcomponent := UnitaryForcedKernelPrime.component_dvd hn hp hpN
    rw [hp1,pow_one] at hcomponent
    exact hdn ((Nat.Coprime.dvd_mul_left ((Nat.coprime_primes hd Nat.prime_two).mpr hd2)).mp
      (hshift.trans hcomponent))

private abbrev charge (k z : ℕ) : ℚ := ((z : ℚ)+1) / ((z : ℚ)-2-(k : ℚ))

theorem anchored_exclusion {S : Finset ℕ} {p k : ℕ}
    (hp : p ∈ S) (hF : 65537 ∈ S) (hne : p ≠ 65537)
    (hmin : ∀ z ∈ S, S.card + 3 ≤ z) (hk : k ≤ S.card)
    (hbudget : ∏ z ∈ S, charge S.card z ≤ (2101 : ℚ)/2097)
    (hcost : (2101 : ℚ)/2097 < charge k p * charge k 65537) : False := by
  have hpos (z : ℕ) (hz : z ∈ S) : (0 : ℚ) < (z : ℚ)-2-(S.card : ℚ) := by
    have h : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hmin z hz
    linarith
  have hmono (z : ℕ) (hz : z ∈ S) : charge k z ≤ charge S.card z := by
    have h : (k : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk
    exact div_le_div_of_nonneg_left (by positivity) (hpos z hz) (by linarith)
  have hone (z : ℕ) (hz : z ∈ S) : 1 ≤ charge S.card z := by
    apply (le_div_iff₀ (hpos z hz)).mpr
    have hnonneg : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
    linarith
  have hpair : ({p,65537} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,hp,hF]
  have hle : charge k p * charge k 65537 ≤ ∏ z ∈ S, charge S.card z := by
    calc
      _ ≤ charge S.card p * charge S.card 65537 := by
        apply mul_le_mul (hmono _ hp) (hmono _ hF)
        · have h : (k : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk
          have h' := hpos _ hF
          exact div_nonneg (by positivity) (by linarith)
        · exact (show (0 : ℚ) ≤ 1 by norm_num).trans (hone _ hp)
      _ = ∏ z ∈ ({p,65537} : Finset ℕ), charge S.card z := (Finset.prod_pair hne).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hpair
        (fun z hz => (show (0 : ℚ) ≤ 1 by norm_num).trans (hone z (hpair hz)))
        (fun z hz _ => hone z hz)
  exact (not_lt_of_ge (hle.trans hbudget)) hcost

private abbrev Row := ℕ × ℕ × ℕ × ℕ

-- The eight earlier seed witnesses are from @willelfakir's note #299645.
private def rows : List Row :=
  [(17,5441,3,7),(31,5953,13,8),(41,7873,127,11),(43,2753,3,3),
   (73,4673,3,6),(83,15937,13,22),(109,6977,3,10),(229,14657,3,20),
   (439,28097,3,35),(463,29633,3,36),(577,36929,3,42)]

private def cutoffs : List (ℕ × ℕ) :=
  [(17,7),(31,8),(41,11),(43,3),(73,6),(83,22),(109,10),(229,20),
   (439,35),(463,36),(577,42)]

private theorem cutoffRows : rows.map (fun row => (row.1,row.2.2.2)) = cutoffs := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem rowsChecked : rows.all (fun ⟨r,p,d,_⟩ => decide
    (p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 65537 ∧ d ≠ 2 ∧
      (d = 3 ∨ d = 13 ∨ d = 127) ∧ p ∣ 2 ^ (16*r) + 1 ∧ d ∣ p + 1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem rowProperties (row : Row) (h : row ∈ rows) :
    row.2.1.Prime ∧ row.2.2.1.Prime ∧
      (2101 : ℚ)/2097 < charge row.2.2.2 row.2.1 * charge row.2.2.2 65537 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [charge]

theorem no_level_at_cutoff {n r k : ℕ} {S T : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hbudget : ∏ z ∈ S, charge S.card z ≤ (2101 : ℚ)/2097)
    (h5 : 5 ∣ n) (hno13 : ¬ 13 ∣ n) (hno127 : ¬ 127 ∣ n)
    (ha : padicValNat 2 n % 32 = 16) (hlo : 48 ≤ padicValNat 2 n)
    (hF : 65537^2 ∣ n) (hcut : (r,k) ∈ cutoffs) (hk : k ≤ S.card)
    (hT : ∀ t ∈ T, 0 < t ∧ ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧
      q ∣ 2 ^ padicValNat 2 n + 1 ∧ orderOf (-(65536 : ZMod q)) = r ^ t) : T = ∅ := by
  rw [← cutoffRows] at hcut
  obtain ⟨⟨u,p,d,l⟩, hrow, heq⟩ := List.mem_map.mp hcut
  change (u,l) = (r,k) at heq
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl,rfl⟩
  obtain ⟨hp2,hp5,hpF,hd2,dCases,hroot,hshift⟩ :=
    of_decide_eq_true (List.all_eq_true.mp rowsChecked (u,p,d,l) hrow)
  obtain ⟨hp,hd,hcost⟩ := rowProperties (u,p,d,l) hrow
  have hbad : d = 3 ∨ ¬ d ∣ n := by
    rcases dCases with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hno13
    · exact Or.inr hno127
  have h2 : 2 ∣ n := by
    apply (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr
    rw [Nat.factorization_def _ Nat.prime_two]
    exact (by decide : 1 ≤ 48).trans hlo
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨htPos,q,_,_,hSeed,hOrder⟩ := hT t ht
  have hpS := forced_repeated hn h2 hS (fun z hz => (hmin z hz).1) h5
    hp hp2 hp5 (hroot.trans (rank_seed ha htPos hSeed hOrder)) hd hd2 hshift hbad
  have hFS : 65537 ∈ S := (hS _).mpr ⟨by norm_num,by decide,hF⟩
  exact anchored_exclusion hpS hFS hpF (fun z hz => (hmin z hz).2) hk hbudget hcost


/-- Prime orders outside the certified list. -/
def H1 : Prop :=
  ∀ (j : Fin 45 × Fin 1738537) (r : ℕ), r.Prime → r ∉ ([17,31,41,43,73,83,109,229,439,463,577] : List ℕ) → ∃ C : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    128 ∣ n.factorization 65537 →
    ∀ T : Finset ℕ, (∀ t ∈ T, 0 < t ∧ ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧
      q ∣ 2 ^ padicValNat 2 n + 1 ∧ orderOf (-(65536 : ZMod q)) = r ^ t) → T.card ≤ C

/-- Prime orders in the list at ranks below the certified cutoffs. -/
def H2 : Prop :=
  ∀ (j : Fin 45 × Fin 1738537) (r : ℕ), r.Prime → r ∈ ([17,31,41,43,73,83,109,229,439,463,577] : List ℕ) →
    (∀ k, (r,k) ∈ ([(17,7),(31,8),(41,11),(43,3),(73,6),(83,22),(109,10),(229,20),
      (439,35),(463,36),(577,42)] : List (ℕ × ℕ)) → j.1.val < k) →
    ∃ C : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    128 ∣ n.factorization 65537 →
    ∀ T : Finset ℕ, (∀ t ∈ T, 0 < t ∧ ∃ q ∈ n.primeFactors, n.factorization q = 1 ∧
      q ∣ 2 ^ padicValNat 2 n + 1 ∧ orderOf (-(65536 : ZMod q)) = r ^ t) → T.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro outside below j r hr
  by_cases known : r ∈ cutoffs.map Prod.fst
  · by_cases covered : ∃ k, (r,k) ∈ cutoffs ∧ k ≤ j.1.val
    · obtain ⟨k,hk,hRank⟩ := covered
      refine ⟨0,?_⟩
      intro n hn _ S hS hmin hbudget _ _ h5 _ _ _ _ _ _ hsmall _ _ hlo _ _ ha hF _
        hCard _ _ _ T hT
      have h13 : ¬ 13 ∣ n := by
        intro hd
        have h := hsmall 13 (by decide) hd (by decide)
        norm_num at h
      have h127 : ¬ 127 ∣ n := by
        intro hd
        have h := hsmall 127 (by decide) hd (by decide)
        norm_num at h
      have h := no_level_at_cutoff hn hS hmin hbudget h5 h13 h127 ha hlo hF hk
        (hCard.symm ▸ hRank) hT
      simp [h]
    · exact below j r hr known (fun k hk => lt_of_not_ge (fun h => covered ⟨k,hk,h⟩))
  · exact outside j r hr known

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
