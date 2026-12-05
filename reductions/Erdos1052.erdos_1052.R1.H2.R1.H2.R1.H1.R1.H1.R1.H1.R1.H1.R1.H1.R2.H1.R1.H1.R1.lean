import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib.Tactic

/-! Two of the six possible odd-exponent bases have been excluded by a
kernel-checked successor search. The companion proof treats 3967 and 37633.
With 3967 the only initially available ordinary factors for a new successor
are 223 and 607. With 37633 only 223 is available. The alternative step
retains the four other bases from the parent six-prime reduction. At these
bases the seven additional prime divisors 11, 13, 17, 19, 23, 29 and 31
are excluded from the multiplicity by 28 explicit component paths, using
the modular and Lucas checkers of the merged parent. -/

namespace UnitarySupport.PairDivisors

/- The modular and Lucas certificate checkers are imported from the merged six-base reduction. -/
private theorem primes0 : ∀ p∈([2,3,5,7,11,13,17,23,31,47,53,59,79,137,139,193,229,359,373,419,461,919,1093,1427,1489,1607,2719,4583,5801,15467,21751]:List ℕ), p.Prime :=
  OMA.PairComponentCheck.small_batch _ (by decide +kernel)

private theorem primes1 : ∀ p∈([157489,159589,301669,588043,22620133]:List ℕ), p.Prime :=
  OMA.PairComponentCheck.arithmetic_batch [(157489,7,[2,2,2,2,3,17,193]),(159589,2,[2,2,3,3,11,13,31]),(301669,2,[2,2,3,23,1093]),(588043,2,[2,3,3,7,13,359]),(22620133,2,[2,2,3,3,17,23,1607])] _ _ primes0 (by decide +kernel) (by decide +kernel)

private theorem primes2 : ∀ p∈([2352173]:List ℕ), p.Prime :=
  OMA.PairComponentCheck.arithmetic_batch [(2352173,2,[2,2,588043])] _ _ (OMA.PairComponentCheck.union_prime primes0 primes1) (by decide +kernel) (by decide +kernel)

private theorem primes3 : ∀ p∈([326011177801]:List ℕ), p.Prime :=
  OMA.PairComponentCheck.arithmetic_batch [(326011177801,19,[2,2,2,3,3,5,5,7,11,2352173])] _ _ (OMA.PairComponentCheck.union_prime (OMA.PairComponentCheck.union_prime primes0 primes1) primes2) (by decide +kernel) (by decide +kernel)

private theorem path_contradiction {x : ℕ} (known : List ℕ) (primes : ∀ p∈known, p.Prime)
    (P : ℕ→Prop)
    (small : ∀ V, P V → ∀ r, r.Prime → r≠2 → r∣V → r<2100 → r∈[31,223,607])
    (square : ∀ V, P V → ∀ r, r.Prime → r≠2 → r≠x → r≠65537 → ¬r^2∣V)
    (desc : ∀ V, P V → ∀ r, r.Prime → 2100 ≤ r → r≠x → r≠65537 → r∣V → P (r+1))
    (path : List ℕ) (V : ℕ) (pv : P V)
    (ok : path.foldr (fun r tail W =>
      decide (r∈known ∧ r≠2 ∧ r≠x ∧ r≠65537 ∧ r∣W) &&
      (decide (r<2100 ∧ r∉([31,223,607]:List ℕ)) || decide (r^2∣W) ||
      (decide (2100 ≤ r) && tail (r+1)))) (fun _ => false) V = true) : False := by
  induction path generalizing V with
  | nil => simp at ok
  | cons r rs ih =>
    simp only [List.foldr_cons,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨mem,ro,rx,rz,dv⟩,(stop|sq)|⟨ge,next⟩⟩ := ok
    · exact stop.2 (small V pv r (primes r mem) ro dv stop.1)
    · exact square V pv r (primes r mem) ro rx rz sq
    · exact ih _ (desc V pv r (primes r mem) ge rx rz dv) next

theorem seven_divisors {x k n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ r, r.Prime → r≠2 → r^2∣n → r=65537 ∨ r=x)
    (xp : x.Prime) (xd : x∣n) (xm : x∈[7933,8191,16381,19423])
    (km : k∈[11,13,17,19,23,29,31]) (odd : Odd (n.factorization x))
    (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h607 : 607∣n)
    (gap : ∀ r : ℕ, r.Prime → r∣n → r<2100 →
      r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607) :
    ¬ k∣n.factorization x := by
  rintro ⟨t,ht⟩
  have oddt : Odd t := (Nat.odd_mul.mp (ht ▸ odd)).2
  have source : x^k+1 ∣ x^n.factorization x+1 := by
    simpa only [one_pow,←pow_mul,←ht] using oddt.nat_add_dvd_pow_add_pow (x^k) 1
  have lower : 2735 ≤ x := by simp at xm; omega
  obtain ⟨P,start,small,square,desc⟩ := OMA.PairComponentCheck.component_state hn rep lower h5 h19 h223 h607 gap
  have pv := start x (x^k+1) xp xd (by omega) source
  let known : List ℕ := [2,3,5,7,11,13,17,23,31,47,53,59,79,137,139,193,229,359,373,419,461,919,1093,1427,1489,1607,2719,4583,5801,15467,21751] ++ [157489,159589,301669,588043,22620133] ++ [2352173] ++ [326011177801]
  have pr : ∀ r∈known,r.Prime := (OMA.PairComponentCheck.union_prime (OMA.PairComponentCheck.union_prime (OMA.PairComponentCheck.union_prime primes0 primes1) primes2) primes3)
  let rows : List (ℕ×ℕ×List ℕ) := [(7933,11,[23]),(7933,13,[79]),(7933,17,[919]),(7933,19,[15467,3]),(7933,23,[139]),(7933,29,[5801,3]),(7933,31,[1427]),(8191,11,[326011177801,17]),(8191,13,[53]),(8191,17,[157489,5]),(8191,19,[229]),(8191,23,[47]),(8191,29,[21751,2719,5]),(8191,31,[1489]),(16381,11,[23]),(16381,13,[53]),(16381,17,[137]),(16381,19,[419]),(16381,23,[301669,5]),(16381,29,[59]),(16381,31,[159589,5]),(19423,11,[23]),(19423,13,[53]),(19423,17,[22620133,419]),(19423,19,[229]),(19423,23,[461]),(19423,29,[4583,3]),(19423,31,[373])]
  let good (a b : ℕ) := rows.any fun row =>
    decide (row.1=a ∧ row.2.1=b) &&
    row.2.2.foldr (fun r tail W =>
      decide (r∈known ∧ r≠2 ∧ r≠a ∧ r≠65537 ∧ r∣W) &&
      (decide (r<2100 ∧ r∉([31,223,607]:List ℕ)) || decide (r^2∣W) ||
      (decide (2100 ≤ r) && tail (r+1)))) (fun _ => false) (a^b+1)
  have cert : ∀ a∈([7933,8191,16381,19423]:List ℕ), ∀ b∈([11,13,17,19,23,29,31]:List ℕ), good a b=true := by
    decide +kernel
  obtain ⟨row,_,hit⟩ := List.any_eq_true.mp (cert x xm k km)
  obtain ⟨_,valid⟩ := Bool.and_eq_true_iff.mp hit
  exact path_contradiction known pr P small square desc row.2.2 _ pv valid

end UnitarySupport.PairDivisors

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1

private theorem first_mem (v : ℕ) (h : v∈([3967,37633]:List ℕ)) : v∈([3967,7933,8191,16381,19423,37633]:List ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> decide

private theorem second_mem (v : ℕ) (h : v∈([7933,8191,16381,19423]:List ℕ)) : v∈([3967,7933,8191,16381,19423,37633]:List ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem residual_mem (v : ℕ) (h : v∈([3967,7933,8191,16381,19423,37633]:List ℕ)) (no : v∉([3967,37633]:List ℕ)) : v∈([7933,8191,16381,19423]:List ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

def H1 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    ¬ 17 ∣ padicValNat 2 n → ¬ 31 ∣ padicValNat 2 n → ¬ 47 ∣ padicValNat 2 n → ¬ 67 ∣ padicValNat 2 n →
    (∀ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 → D % 3 = 2 → 65537 ∣ D) → Odd (n.factorization q.val) ∧ q.val ∈ ([3967,37633] : List ℕ) ∧ (∀ k, k∈([3,5,7]:List ℕ) ∨ q.val=8191 ∧ k=37 → ¬k∣n.factorization q.val) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    ¬ 17 ∣ padicValNat 2 n → ¬ 31 ∣ padicValNat 2 n → ¬ 47 ∣ padicValNat 2 n → ¬ 67 ∣ padicValNat 2 n →
    (∀ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 → D % 3 = 2 → 65537 ∣ D) → Odd (n.factorization q.val) ∧ q.val ∈ ([7933,8191,16381,19423] : List ℕ) ∧ (∀ k, k∈([3,5,7]:List ℕ) ∨ q.val=8191 ∧ k=37 → ¬k∣n.factorization q.val) →
    (∀ k ∈ ([11,13,17,19,23,29,31] : List ℕ), ¬ k∣n.factorization q.val) → padicValNat 2 n ≤ A

theorem necessary (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro q
    obtain ⟨A, bound⟩ := h q
    refine ⟨A, ?_⟩
    intro n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single hypotheses
    obtain ⟨odd,mem,reject⟩ := hypotheses
    apply bound n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single
    exact ⟨odd,first_mem _ mem,reject⟩
  · intro q
    obtain ⟨A, bound⟩ := h q
    refine ⟨A, ?_⟩
    intro n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single hypotheses _extra
    obtain ⟨odd,mem,reject⟩ := hypotheses
    apply bound n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single
    exact ⟨odd,second_mem _ mem,reject⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro first second q
  obtain ⟨A, hA⟩ := first q
  obtain ⟨B, hB⟩ := second q
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single hypotheses
  obtain ⟨odd,mem,reject⟩ := hypotheses
  by_cases x : q.val∈([3967,37633]:List ℕ)
  · exact (hA n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single ⟨odd,x,reject⟩).trans (le_max_left _ _)
  · have remaining : q.val∈([7933,8191,16381,19423]:List ℕ) := residual_mem _ mem x
    have rep (r : ℕ) (rp : r.Prime) (ro : r≠2) (sq : r^2∣n) : r=65537 ∨ r=q.val := by
      have inside := (hS r).mpr ⟨rp,ro,sq⟩
      simpa only [hSeq,Finset.mem_insert,Finset.mem_singleton] using inside
    have qm : q.val∈S := by simp [hSeq]
    obtain ⟨qp,_,qsquare⟩ := (hS q.val).mp qm
    have qd := (dvd_pow_self q.val (by decide : 2≠0)).trans qsquare
    have exclude := fun k (km : k∈([11,13,17,19,23,29,31]:List ℕ)) =>
      UnitarySupport.PairDivisors.seven_divisors hn rep qp qd remaining km odd h5 h19 h223 h607 hgap
    exact (hB n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single ⟨odd,remaining,reject⟩ exclude).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
