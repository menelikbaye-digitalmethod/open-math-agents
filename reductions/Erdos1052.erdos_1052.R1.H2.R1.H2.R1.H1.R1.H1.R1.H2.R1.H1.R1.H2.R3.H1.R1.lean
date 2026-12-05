import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3
/-!
# Chains of odd simple primes in a unitary perfect number

Call a prime divisor simple if its exponent in the number is one. A consecutive
chain of simple primes has terms `2^i * (p-1) + 1` starting at `p`. Its unitary
abundance telescopes. Fermat's little theorem makes the term at index `p-1`
composite, so only finitely many chain products exceed any fixed threshold
greater than one.

This yields a uniform bound on the two-adic exponent from a bound on the number
of chains, even when the number of repeated prime divisors varies. For the
zero-window branch the two remaining counts concern additional simple primes
`q` for which `q+1` has no additional simple prime divisor, or has one with
cofactor at least four. The second count may depend on the first.
-/

-- Credit: @LordMike
-- Port of reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H1.R1.lean by its author onto the identical hypothesis statement Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R3.H1.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1

open Filter

/-- Bounded products from a family that is finite above every threshold greater than one
have a uniform gap below any given rational value. -/
theorem family_gap (V : ℚ → Prop)
    (finiteAbove : ∀ c : ℚ, 1 < c → ∃ W : Finset ℚ, ∀ x, V x → c ≤ x → x ∈ W)
    (k : ℕ) (r : ℚ) :
    ∃ b < r, ∀ T : Multiset ℚ, T.card ≤ k → (∀ x ∈ T, V x ∧ 1 ≤ x) →
      T.prod < r → T.prod ≤ b := by
  classical
  have prod_bounds (T : Multiset ℚ) (c : ℚ) (h : ∀ x ∈ T, 1 ≤ x ∧ x ≤ c) :
      1 ≤ T.prod ∧ T.prod ≤ c^T.card := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := h a (Multiset.mem_cons_self _ _)
      obtain ⟨hl,hu⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact ⟨one_le_mul_of_one_le_of_one_le ha.1 hl,
        mul_le_mul ha.2 hu (by linarith) (by linarith [ha.1,ha.2])⟩
  have prod_one (T : Multiset ℚ) (h : ∀ x ∈ T, 1 ≤ x) : 1 ≤ T.prod := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self _ _))
        (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
  induction k generalizing r with
  | zero =>
    refine ⟨if 1 < r then 1 else r-1, by split <;> linarith, ?_⟩
    intro T h _ hp
    have := Multiset.card_eq_zero.mp (by omega : T.card = 0)
    subst T
    simpa using (show (1:ℚ) ≤ (if 1 < r then 1 else r-1) by simp_all)
  | succ k ih =>
    by_cases hr : 1 < r
    · have hlim : Tendsto (fun m : ℕ => (1 + (m : ℚ)⁻¹)^(k+1)) atTop (nhds (1:ℚ)) := by
        simpa using ((tendsto_const_nhds (x := (1:ℚ))).add
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ))).pow (k+1)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      let c := 1 + ((max N 1 : ℕ) : ℚ)⁻¹
      have hc : 1 < c := by
        have : (0:ℚ) < ((max N 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < max N 1)
        dsimp [c]; linarith [inv_pos.mpr this]
      have hcr : c^(k+1) < r := hN _ (le_max_left _ _)
      obtain ⟨W,hW⟩ := finiteAbove c hc
      choose b hb hbound using fun x : ℚ => ih (r/x)
      let bounds := insert (c^(k+1)) ((W.filter (c ≤ ·)).image (fun x => b x * x))
      have hbase : c^(k+1) ∈ bounds := Finset.mem_insert_self _ _
      have hn : bounds.Nonempty := ⟨_,hbase⟩
      refine ⟨bounds.max' hn, ?_, ?_⟩
      · rcases Finset.mem_insert.mp (bounds.max'_mem hn) with he | he
        · rwa [he]
        · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp he
          have hcx := (Finset.mem_filter.mp hx).2
          rw [← he]
          exact (lt_div_iff₀ (by linarith)).mp (hb x)
      · intro T hcard hV hp
        by_cases h : ∃ x ∈ T, c ≤ x
        · obtain ⟨x,hx,hcx⟩ := h
          have hx0 : 0 < x := by linarith
          have ht := Multiset.cons_erase hx
          have he : (T.erase x).prod * x = T.prod := by
            rw [mul_comm, ← Multiset.prod_cons, ht]
          have hlo : (T.erase x).prod < r/x := (lt_div_iff₀ hx0).mpr (he ▸ hp)
          have h' := hbound x (T.erase x) (by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega)
            (fun y hy => hV y (Multiset.mem_of_mem_erase hy)) hlo
          have hmem : b x * x ∈ bounds := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨hW x (hV x hx).1 hcx,hcx⟩))
          exact he ▸ (mul_le_mul_of_nonneg_right h' hx0.le).trans (Finset.le_max' _ _ hmem)
        · have hh := (prod_bounds T c (fun x hx =>
            ⟨(hV x hx).2, le_of_not_ge (fun hcx => h ⟨x,hx,hcx⟩)⟩)).2
          exact (hh.trans (pow_le_pow_right₀ hc.le hcard)).trans (Finset.le_max' _ _ hbase)
    · refine ⟨r-1, by linarith, ?_⟩
      intro T _ hV hp
      have h1 := prod_one T (fun x hx => (hV x hx).2)
      linarith

/-- A chain starting at u and ending after j doublings contributes this telescoping ratio. -/
theorem block_bounds (u j : ℕ) (hu : 2 ≤ u) :
    let x := (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1)
    1 ≤ x ∧ x ≤ 1 + 2/((u:ℚ)-1) := by
  have h : (2:ℚ) ≤ u := by exact_mod_cast hu
  have hpow : 1 ≤ (2:ℚ)^j := one_le_pow₀ (by norm_num)
  have hsub : 0 < (u:ℚ)-1 := by linarith
  have hden : 0 < (2:ℚ)^j * ((u:ℚ)-1) + 1 := by positivity
  dsimp only
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith
  · rw [div_le_iff₀ hden, add_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add',
        le_div_iff₀ (by linarith)]
    ring_nf
    linarith

theorem block_gap (k : ℕ) (r : ℚ) : ∃ b < r, ∀ T : Multiset ℚ, T.card ≤ k →
    (∀ x ∈ T, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧
      x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1)) →
    T.prod < r → T.prod ≤ b := by
  classical
  let V := fun x : ℚ => ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧
    x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)
  have finiteAbove (c : ℚ) (hc : 1 < c) : ∃ W : Finset ℚ, ∀ x, V x → c ≤ x → x ∈ W := by
    obtain ⟨N,hN⟩ := exists_nat_gt (1 + 2/(c-1))
    let I := Finset.range N
    refine ⟨(I ×ˢ I).image (fun v : ℕ × ℕ => (2:ℚ)^v.2 * (v.1+1) /
      ((2:ℚ)^v.2 * ((v.1:ℚ)-1)+1)), ?_⟩
    rintro x ⟨u,j,hu,hj,rfl⟩ hx
    have hb := hx.trans (block_bounds u j hu).2
    have huq : (2:ℚ) ≤ u := by exact_mod_cast hu
    have hprod : (c-1) * ((u:ℚ)-1) ≤ 2 := (le_div_iff₀ (by linarith)).mp (by linarith)
    have hle : (u:ℚ)-1 ≤ 2/(c-1) := (le_div_iff₀ (by linarith)).mpr (by linarith only [hprod])
    have huN : u < N := by exact_mod_cast (by linarith : (u:ℚ) < N)
    exact Finset.mem_image.mpr ⟨(u,j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr huN, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  obtain ⟨b,hb,h⟩ := family_gap V finiteAbove k r
  refine ⟨b,hb,fun T hcard hV => h T hcard (fun x hx => ⟨hV x hx, ?_⟩)⟩
  obtain ⟨u,j,hu,_,rfl⟩ := hV x hx
  exact (block_bounds u j hu).1

/-- The product over a consecutive chain p, 2p-1, 4p-3, ... telescopes. -/
theorem chain_product (u j : ℕ) (hu : 2 ≤ u) :
    ∏ i ∈ Finset.range (j+1), (1 + (((2^i*(u-1)+1 : ℕ) : ℚ))⁻¹) =
      (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1) := by
  have huq : (2:ℚ) ≤ u := by exact_mod_cast hu
  have hpos : 0 < (u:ℚ)-1 := by linarith
  have positive (i : ℕ) : 0 < (2:ℚ)^i * ((u:ℚ)-1) + 1 := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ u),
    Nat.cast_ofNat, Nat.cast_one]
  induction j with
  | zero => simp; field_simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [(positive j).ne', (positive (j+1)).ne']
    ring

/-- Every finite set of odd primes splits into maximal consecutive chains.
Fermat's little theorem forces the first composite term by index p-1 in a
chain starting at p. -/
theorem prime_blocks (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∃ T : Multiset ℚ,
      T.card ≤ (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card ∧
      (∀ x ∈ T, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x =
        (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)) ∧
      T.prod = ∏ q ∈ P, (1 + (q:ℚ)⁻¹) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | h
    · subst P
      exact ⟨0, by simp, by simp, by simp⟩
    let p := P.min' h
    have hpP : p ∈ P := P.min'_mem h
    obtain ⟨hpp,hp2⟩ := hP p hpP
    have hp : 2 < p := lt_of_le_of_ne hpp.two_le (Ne.symm hp2)
    let c (i : ℕ) := 2^i*(p-1)+1
    have hzero : c 0 = p := by dsimp [c]; omega
    have hsucc (i : ℕ) : c (i+1)+1 = 2*c i := by dsimp [c]; rw [pow_succ]; ring
    have hmono : StrictMono c := strictMono_nat_of_lt_succ (fun i => by
      have h1 : 1 < c i := by
        dsimp [c]; have := Nat.one_le_two_pow (n := i)
        have h := Nat.le_mul_of_pos_left (p-1) (by omega : 0 < 2^i)
        omega
      have := hsucc i
      omega)
    have hfermat := Nat.ModEq.pow_card_sub_one_eq_one hpp
      ((Nat.coprime_primes Nat.prime_two hpp).mpr (Ne.symm hp2))
    have hmod : c (p-1) ≡ p [MOD p] := by
      simpa [c,Nat.sub_add_cancel (by omega : 1 ≤ p)] using (hfermat.mul_right (p-1)).add_right 1
    have hd : p ∣ c (p-1) := Nat.modEq_zero_iff_dvd.mp
      (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
    have hmiss : c (p-1) ∉ P := by
      intro hx
      have hlt : p < c (p-1) := by simpa only [hzero] using hmono (by omega : 0 < p-1)
      rcases (Nat.dvd_prime (hP _ hx).1).mp hd with h | h <;> omega
    have ex : ∃ i, c i ∉ P := ⟨p-1,hmiss⟩
    let m := Nat.find ex
    have hm : c m ∉ P := Nat.find_spec ex
    have hmpos : 0 < m := by
      by_contra! h0
      exact hm (by simpa [show m=0 by omega,hzero] using hpP)
    let j := m-1
    have hmj : m = j+1 := by dsimp [j]; omega
    have hjp : j ≤ p := by
      have hmle : m ≤ p-1 := Nat.find_min' ex hmiss
      omega
    have hin (i : ℕ) (hi : i < j+1) : c i ∈ P := by
      by_contra hout
      have hmle : m ≤ i := Nat.find_min' ex hout
      omega
    let C := (Finset.range (j+1)).image c
    have hC : C ⊆ P := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact hin i (Finset.mem_range.mp hi)
    have hpc : p ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hzero⟩
    let R := P \ C
    have hRP : R ⊂ P := Finset.ssubset_iff_of_subset (show R ⊆ P from Finset.sdiff_subset) |>.mpr
      ⟨p, hpP, fun hx => (Finset.mem_sdiff.mp hx).2 hpc⟩
    obtain ⟨T,hcard,hvalues,hprod⟩ := ih R hRP (fun q hq => hP q (Finset.mem_sdiff.mp hq).1)
    let B := P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hpP, by
      intro r hr
      have hle : p ≤ r := Finset.min'_le P r hr
      omega⟩
    have hsub : R.filter (fun q => ∀ r ∈ R, q+1 ≠ 2*r) ⊆ B.erase p := by
      intro q hq
      obtain ⟨hqR,hnone⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP,hqC⟩ := Finset.mem_sdiff.mp hqR
      refine Finset.mem_erase.mpr ⟨fun he => hqC (he ▸ hpc), Finset.mem_filter.mpr ⟨hqP, ?_⟩⟩
      intro r hrP hrq
      by_cases hrC : r ∈ C
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hrC
        have hi' := Finset.mem_range.mp hi
        have hq' : q = c (i+1) := by have := hsucc i; omega
        by_cases hh : i+1 < j+1
        · exact hqC (Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr hh, hq'.symm⟩)
        · exact hm (by simpa only [show m=i+1 by omega, ← hq'] using hqP)
      · exact hnone r (Finset.mem_sdiff.mpr ⟨hrP,hrC⟩) hrq
    let w := (2:ℚ)^j * (p+1) / ((2:ℚ)^j * ((p:ℚ)-1)+1)
    refine ⟨w ::ₘ T, ?_, ?_, ?_⟩
    · have hb := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hpB] at hb
      change (w ::ₘ T).card ≤ B.card
      rw [Multiset.card_cons]
      have := Finset.card_pos.mpr ⟨p,hpB⟩
      omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ⟨p,j,hpp.two_le,hjp,rfl⟩
      · exact hvalues x hx
    · have hpr : ∏ q ∈ C, (1 + (q:ℚ)⁻¹) = w := by
        rw [Finset.prod_image (fun a _ b _ hh => hmono.injective hh)]
        exact chain_product p j hpp.two_le
      rw [Multiset.prod_cons,hprod,← hpr,mul_comm]
      exact Finset.prod_sdiff hC

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- For m repeated primes, each at least m+3, their abundance is at most 1+1/(m+1). -/
theorem repeated_ratio (S : Finset ℕ) (hs : ∀ z ∈ S, S.card + 3 ≤ z) :
    ∏ z ∈ S, (1 + 1 / (z : ℚ)^2) ≤ 1 + ((S.card : ℚ) + 1)⁻¹ := by
  let m : ℚ := S.card
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hsum : ∑ z ∈ S, (1 / (z : ℚ)^2) ≤ 1 / (m+2) := calc
    _ ≤ ∑ _z ∈ S, 1 / (m+2)^2 := Finset.sum_le_sum fun z hz => by
      have h : m + 3 ≤ (z : ℚ) := by dsimp [m]; exact_mod_cast hs z hz
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ = m / (m+2)^2 := by simp [m, div_eq_mul_inv]
    _ ≤ 1 / (m+2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hprod := one_sub_sum_mul_prod_le S (fun z => 1/(z : ℚ)^2) (fun z _ => by positivity)
  have hnon : 0 ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ)^2) := Finset.prod_nonneg (fun z _ => by positivity)
  have hb : (1 - 1/(m+2)) * (∏ z ∈ S, (1 + 1 / (z : ℚ)^2)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hnon).trans hprod
  have he : 1 - 1 / (m+2) = (m+1)/(m+2) := by field_simp; ring
  rw [he] at hb
  change _ ≤ 1 + (m+1)⁻¹
  rw [show 1 + (m+1)⁻¹ = (m+2)/(m+1) by field_simp; ring, le_div_iff₀ (by positivity)]
  calc
    _ = ((m+1)/(m+2) * (∏ z ∈ S, (1 + 1 / (z : ℚ)^2))) * (m+2) := by field_simp
    _ ≤ 1 * (m+2) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := one_mul _

/-- The odd prime-power factors have exactly the abundance left after the power of two. -/
theorem odd_balance {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let f := fun p : ℕ => 1 + (((p^n.factorization p : ℕ) : ℚ))⁻¹
    (1 + ((2:ℚ)^padicValNat 2 n)⁻¹) *
      ((∏ p ∈ P, (1 + (p:ℚ)⁻¹)) * ∏ p ∈ S, f p) = 2 := by
  classical
  let f (p : ℕ) := 1 + (((p^n.factorization p : ℕ) : ℚ))⁻¹
  have hn := hu.2.ne'
  have hpp (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < (p:ℚ)^n.factorization p := by
    have hpq : 0 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have balance : ∏ p ∈ n.primeFactors, f p = 2 := by
    have he : ∏ p ∈ n.primeFactors, f p =
        (∏ p ∈ n.primeFactors, (1 + (p:ℚ)^n.factorization p)) /
        ∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      dsimp [f]
      push_cast
      field_simp [(hpp p hp).ne']
      ring
    have lhs := congrArg (Nat.cast : ℕ → ℚ) (prod_eq_two_mul hu)
    have rhs := congrArg (Nat.cast : ℕ → ℚ) (prod_primeFactors_pow_self hn)
    push_cast at lhs rhs
    rw [he,lhs,rhs]
    field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hn]
  have hpf : (n.primeFactors.erase 2).filter (fun p => p^2 ∣ n) = S := by
    ext p
    rw [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hS]
    constructor
    · rintro ⟨⟨hne,hp,-,-⟩,hs⟩
      exact ⟨hp,hne,hs⟩
    · rintro ⟨hp,hne,hs⟩
      exact ⟨⟨hne,hp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hs,hn⟩,hs⟩
  have hp2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn⟩
  rw [← Finset.mul_prod_erase _ _ hp2,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun p => p^2 ∣ n), hpf] at balance
  have simple : ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n), f p =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n), (1 + (p:ℚ)⁻¹) := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hmem,hsq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hmem)
    have hpos := hpp.factorization_pos_of_dvd hn hpd
    have hn2 := mt (hpp.pow_dvd_iff_le_factorization hn).mpr hsq
    simp [f, show n.factorization p = 1 by omega]
  rw [simple,mul_comm (∏ p ∈ S, f p)] at balance
  simpa only [f, Nat.cast_pow, Nat.cast_ofNat, Nat.factorization_def n Nat.prime_two] using balance

/-- Repeated prime powers form singleton blocks. Their combined contribution approaches
one as the number of repeated primes grows. -/
theorem repeated_blocks {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm : ∀ p ∈ S, S.card + 3 ≤ p) :
    let W := S.val.map (fun p => 1 + (((p^n.factorization p : ℕ) : ℚ))⁻¹)
    W.prod ≤ 1 + ((W.card:ℚ) + 1)⁻¹ ∧
    ∀ x ∈ W, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x =
      (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1) := by
  classical
  dsimp only
  have exp (p : ℕ) (hp : p ∈ S) : 2 ≤ n.factorization p :=
    (((hS p).mp hp).1.pow_dvd_iff_le_factorization hn).mp ((hS p).mp hp).2.2
  constructor
  · rw [Multiset.card_map, ← Finset.card_def, ← Finset.prod_eq_multiset_prod]
    apply le_trans _ (repeated_ratio S hadm)
    refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
    have hq : 1 ≤ (p:ℚ) := by exact_mod_cast ((hS p).mp hp).1.one_lt.le
    have hpos : 0 < (p:ℚ)^2 := by positivity
    push_cast
    simpa only [one_div] using add_le_add_right
      (inv_anti₀ hpos (pow_le_pow_right₀ hq (exp p hp))) (1:ℚ)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
    have hp' : p ∈ S := hp
    have hprime := ((hS p).mp hp').1
    have hlow : 2 ≤ p^n.factorization p :=
      hprime.two_le.trans (Nat.le_self_pow (by have := exp p hp'; omega) p)
    refine ⟨p^n.factorization p, 0, hlow, by omega, ?_⟩
    have hbase : (0:ℚ) < ((p^n.factorization p : ℕ) : ℚ) :=
      by exact_mod_cast (pow_pos hprime.pos (n.factorization p))
    simp only [pow_zero,one_mul,sub_add_cancel]
    field_simp

/-- The power of two is uniformly bounded by the number of odd simple-prime chains. -/
theorem exponent_from_blocks (B : ℕ) : ∃ A : ℕ, ∀ (a : ℕ) (T W : Multiset ℚ),
    T.card ≤ B →
    (∀ x ∈ T+W, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x =
      (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)) →
    W.prod ≤ 1 + ((W.card:ℚ) + 1)⁻¹ →
    (1 + ((2:ℚ)^a)⁻¹) * (T.prod * W.prod) = 2 → a ≤ A := by
  have cutoff (b : ℚ) (hb : b < 2) : ∃ N : ℕ, 0 < N ∧ b * (1+(N:ℚ)⁻¹)^2 < 2 := by
    have hlim : Tendsto (fun m : ℕ => b * (1+(m:ℚ)⁻¹)^2) atTop (nhds b) := by
      simpa using (tendsto_const_nhds (x := b)).mul
        (((tendsto_const_nhds (x := (1:ℚ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ))).pow 2)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hb))
    exact ⟨max N 1, by omega, hN _ (le_max_left _ _)⟩
  obtain ⟨b,hb,hsmall⟩ := block_gap B 2
  obtain ⟨N,hN,hcut⟩ := cutoff b hb
  obtain ⟨d,hd,hcombined⟩ := block_gap (B+N) 2
  obtain ⟨M,hM,hcut'⟩ := cutoff d hd
  refine ⟨max M N, ?_⟩
  intro a T W hcard values hrep heq
  have posProd (U : Multiset ℚ) (h : ∀ x ∈ U, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x =
      (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)) : 1 ≤ U.prod := by
    induction U using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      obtain ⟨u,j,hu,_,rfl⟩ := h x (Multiset.mem_cons_self _ _)
      rw [Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (block_bounds u j hu).1
        (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
  have vt := fun x (hx : x ∈ T) => values x (Multiset.mem_add.mpr (Or.inl hx))
  have vw := fun x (hx : x ∈ W) => values x (Multiset.mem_add.mpr (Or.inr hx))
  have hT := posProd T vt
  have hW := posProd W vw
  have hinv : 0 < ((2:ℚ)^a)⁻¹ := by positivity
  have hTW : T.prod * W.prod < 2 := by
    have hpos : 0 < T.prod * W.prod := mul_pos (by linarith) (by linarith)
    nlinarith [mul_pos hinv hpos]
  have hT2 : T.prod < 2 := (le_mul_of_one_le_right (by linarith) hW).trans_lt hTW
  by_contra! hlarge
  have hpow : a ≤ 2^a := (Nat.lt_two_pow_self (n := a)).le
  have ineg (K : ℕ) (hK : 0 < K) (hKa : K ≤ a) : 1+((2:ℚ)^a)⁻¹ ≤ 1+(K:ℚ)⁻¹ := by
    exact add_le_add_right (inv_anti₀ (by exact_mod_cast hK) (by exact_mod_cast hKa.trans hpow)) _
  by_cases hs : W.card ≤ N
  · have htw := hcombined (T+W) (by rw [Multiset.card_add]; omega) values
      (by simpa only [Multiset.prod_add] using hTW)
    rw [Multiset.prod_add] at htw
    have hx := ineg M hM (by omega)
    have hge : 1 ≤ 1+(M:ℚ)⁻¹ := le_add_of_nonneg_right (by positivity)
    have hle := mul_le_mul hx htw (by positivity : 0 ≤ T.prod * W.prod) (by positivity)
    have hd0 : 0 ≤ d := le_trans (by positivity : 0 ≤ T.prod * W.prod) htw
    nlinarith only [hle,heq,hcut',mul_nonneg hd0 (mul_nonneg (sub_nonneg.mpr hge) (by positivity : 0 ≤ 1+(M:ℚ)⁻¹))]
  · have htb := hsmall T hcard vt hT2
    have hx := ineg N hN (by omega)
    have hnq : 0 < (N:ℚ) := by exact_mod_cast hN
    have hy : W.prod ≤ 1+(N:ℚ)⁻¹ := hrep.trans
      (add_le_add_right (inv_anti₀ hnq (by exact_mod_cast (by omega : N ≤ W.card+1))) _)
    have hle := mul_le_mul hx (mul_le_mul htb hy (by linarith) (by linarith)) (by positivity) (by positivity)
    nlinarith only [hle,heq,hcut]

/-- A uniform bound on the number of maximal doubling chains among the odd simple
prime divisors bounds the two-adic exponent. Only the cardinality-dependent floor
on the repeated primes is needed for this implication. -/
theorem bounded_exponent_of_bounded_chains (B : ℕ) : ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    Erdos1052.IsUnitaryPerfect n → 2 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, S.card + 3 ≤ p) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card ≤ B →
    padicValNat 2 n ≤ A := by
  obtain ⟨A,hA⟩ := exponent_from_blocks B
  refine ⟨A, ?_⟩
  intro n S hu h2 hS hadm P hcount
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    have h := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h), Finset.ne_of_mem_erase h⟩
  obtain ⟨T,hT,vt,eqT⟩ := prime_blocks P hP
  let W := S.val.map (fun p => 1 + (((p^n.factorization p : ℕ) : ℚ))⁻¹)
  obtain ⟨hW,vw⟩ := repeated_blocks hu.2.ne' S hS hadm
  refine hA (padicValNat 2 n) T W (hT.trans hcount) ?_ hW ?_
  · intro x hx
    exact (Multiset.mem_add.mp hx).elim (vt x) (vw x)
  · rw [eqT]
    exact odd_balance hu h2 S hS

theorem roots_count (P F : Finset ℕ) (cut : ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (low : ∀ p ∈ P, p ≤ cut → p ∈ F) :
    let Q := P.filter (fun q => cut < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    let mixed := Q.filter (fun q => ∃ r ∈ Q, r ∣ q+1 ∧ 4*r ≤ q+1)
    (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card ≤ F.card + terminals.card + mixed.card := by
  classical
  intro Q terminals mixed
  have cover : P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r) ⊆ F ∪ (terminals ∪ mixed) := by
    intro q hq
    obtain ⟨hqP,hnodouble⟩ := Finset.mem_filter.mp hq
    by_cases hlo : cut < q
    · apply Finset.mem_union_right
      have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨hqP,hlo⟩
      by_cases hex : ∃ r ∈ Q, r ∣ q+1
      · obtain ⟨r,hr,hrd⟩ := hex
        have hrP := (Finset.mem_filter.mp hr).1
        obtain ⟨hrp,hr2⟩ := hP r hrP
        obtain ⟨hqp,hq2⟩ := hP q hqP
        have hev : 2 ∣ q+1 := by
          obtain ⟨j,hj⟩ := hqp.odd_of_ne_two hq2
          exact ⟨j+1, by omega⟩
        have hcop := (Nat.coprime_primes Nat.prime_two hrp).mpr (Ne.symm hr2)
        obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hev hrd
        have hk2 : 2 ≤ k := by
          have hk0 : k ≠ 0 := by rintro rfl; simp at hk
          have hk1 : k ≠ 1 := by rintro rfl; exact hnodouble r hrP (by simpa using hk)
          omega
        have hbound : 4*r ≤ q+1 := by
          rw [hk]
          calc 4*r = (2*r)*2 := by ring
               _ ≤ _ := Nat.mul_le_mul_left _ hk2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqQ, r,hr,hrd,hbound⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqQ,fun r hr hd => hex ⟨r,hr,hd⟩⟩)
    · exact Finset.mem_union_left _ (low q hqP (le_of_not_gt hlo))
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (by
    have := Finset.card_union_le terminals mixed
    omega))

/-- Bound the number of additional simple primes with no additional simple divisor of their successor. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    terminals.card ≤ B

/-- With the terminal count bounded, bound the number of successors containing an additional
simple divisor with cofactor at least four. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    terminals.card ≤ B →
    (Q.filter (fun q => ∃ r ∈ Q, r ∣ q+1 ∧ 4*r ≤ q+1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3.H1 := by
  classical
  rintro ⟨B,hB⟩ h
  obtain ⟨C,hC⟩ := h B
  obtain ⟨A,hA⟩ := bounded_exponent_of_bounded_chains (10+B+C)
  refine ⟨A, ?_⟩
  intro n hu hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
    hthin hmin h8191 h7933 h16381 h19423 hsmall extra hfloor
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
  let Q := P.filter (fun q => 19423 < q)
  let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
  let mixed := Q.filter (fun q => ∃ r ∈ Q, r ∣ q+1 ∧ 4*r ≤ q+1)
  have ht : terminals.card ≤ B := hB n hu hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64
    h31 h223 h607 h3967 h48 hthin hmin h8191 h7933 h16381 h19423 hsmall hfloor
  have hm : mixed.card ≤ C := hC n hu hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64
    h31 h223 h607 h3967 h48 hthin hmin h8191 h7933 h16381 h19423 hsmall hfloor ht
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    have h := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h), Finset.ne_of_mem_erase h⟩
  have low (q : ℕ) (hqP : q ∈ P) (hl : q ≤ 19423) : q ∈ F := by
    obtain ⟨hqer,hsq⟩ := Finset.mem_filter.mp hqP
    obtain ⟨hqp,hq2⟩ := hP q hqP
    have hqn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hqer)
    have hf := hsmall q hqp hqn hsq (hl.trans_lt (by decide))
    simpa only [F,Finset.mem_insert,Finset.mem_singleton] using hf.resolve_left hq2
  have hb := roots_count P F 19423 hP low
  change _ ≤ F.card + terminals.card + mixed.card at hb
  have hfc : F.card = 10 := by decide
  have hcount := hb.trans (by rw [hfc]; exact Nat.add_le_add (Nat.add_le_add_left ht _) hm :
      F.card + terminals.card + mixed.card ≤ 10+B+C)
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 48) h48)
  exact hA n S hu h2 hS (fun p hp => (hadm p hp).2) hcount

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1
