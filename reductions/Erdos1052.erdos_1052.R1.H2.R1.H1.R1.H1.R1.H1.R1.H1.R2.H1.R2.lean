import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
# Bounding the primes that are 1 modulo 12 by counting chain ends

In the exponent-five branch, it is enough to bound two types of primes
that are 7 modulo 24. Their successors have respectively zero or one
simple odd prime divisor. Primes with two or more such divisors pay for
their own chain start in the disjoint-child count.

The residue-class estimate comes from the parent reduction by Pixelstorm44.
The branching lemma and disjoint-child argument come from the adjacent R3
reduction by physbuzz. The rational gap and prime-chain decomposition are
from yuka30240's reduction on bounded chains.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2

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


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

theorem count_classes {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p) :
    P.card ≤ (P.filter (fun p => p % 12 = 1)).card + (P.filter (fun p => p % 24 = 7)).card + 10 := by
  classical
  let S := P.filter (fun p => p % 3 = 2)
  let T := P.filter (fun p => p % 24 = 19)
  have hS : S.card ≤ 5 := by
    by_contra! hlo
    apply budget_kernel3 hP h3 E (Finset.filter_subset _ _ : S ⊆ P)
    have hdiv : 3^S.card ∣ ∏ p ∈ S, (p+1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
    exact ((pow_dvd_pow 3 (show 5+1 ≤ S.card by omega)).trans hdiv).trans (dvd_mul_left _ _)
  obtain ⟨source, _, unique, _⟩ := facts hP (prime_dvd_prime_pow (z := 3) (by norm_num)) E
  have hw : ∀ p ∈ T, ∃ q, q ∈ S ∧ q ∣ p+1 := by
    intro p hp
    obtain ⟨hpP, hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨q,hq,hd,hrq⟩ := exists_prime_mod3 ((p+1)/4) (by omega)
    have hodd : q ≠ 2 := by rintro rfl; omega
    have hn3 : q ∉ ({3} : Finset ℕ) := by simpa using (show q ≠ 3 by omega)
    have hd' : q ∣ p+1 := hd.trans ⟨4, by omega⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨source q hq hodd hn3 p hpP hd', hrq⟩, hd'⟩
  choose! f hf using hw
  have hT : T.card ≤ S.card := Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1) (by
    intro p hp r hr heq
    have hfP := Finset.mem_filter.mp (hf p hp).1
    obtain ⟨hq,hq2⟩ := hP _ hfP.1
    apply unique (f p) hq hq2 (by simp only [Finset.mem_singleton]; intro he; exact h3 (he ▸ hfP.1))
      p (Finset.mem_filter.mp hp).1 r (Finset.mem_filter.mp hr).1 (hf p hp).2
    rw [heq]
    exact (hf r hr).2)
  let A := P.filter (fun p => p % 12 = 1)
  let B := P.filter (fun p => p % 24 = 7)
  have hcover : P ⊆ (A ∪ B) ∪ (S ∪ T) := by
    intro p hp
    have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
    have hnd : ¬3 ∣ p := fun hd => h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd) ▸ hp)
    have hmod := Nat.odd_iff.mp hodd
    simp only [Finset.mem_union, A, B, S, T, Finset.mem_filter, hp, true_and]
    omega
  have hc := Finset.card_le_card hcover
  have hu := Finset.card_union_le (A ∪ B) (S ∪ T)
  have hv := Finset.card_union_le A B
  have hw' := Finset.card_union_le S T
  change P.card ≤ A.card+B.card+10
  omega

lemma branch_children {P : Finset ℕ} (pr : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (_no3 : 3 ∉ P)
    (closed : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ p ∈ P, r ∣ p+1 → r ∈ P)
    (square : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ p ∈ P, ¬r*r ∣ p+1)
    {p : ℕ} (hp : p ∈ P) (low : ¬4 ∣ p+1) (clean : ¬3 ∣ p+1) :
    1+(if p ∈ (P.filter (fun x => ¬∃ r ∈ P, x+1=2*r)) then 1 else 0) ≤ (P.filter (fun r => r ∣ p+1)).card := by
  have pp:=pr p hp
  have po:=pp.1.odd_of_ne_two pp.2
  obtain ⟨m,hm⟩:=po
  let x:=m+1
  have eq : p+1=2*x := by dsimp [x];omega
  have px:=pp.1.two_le
  have large : 1 < x := by omega
  have odd : ¬2 ∣ x := fun e => low (by rw [eq];exact Nat.mul_dvd_mul_left 2 e)
  let r:=x.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rd : r ∣ x := Nat.minFac_dvd _
  have all {t : ℕ} (pt : t.Prime) (ht : t ∣ x) :
      t ∈ P.filter (fun z => z ∣ p+1) ∧ t ≠ 2 ∧ t ≠ 3 := by
    have d : t ∣ p+1 := eq ▸ dvd_mul_of_dvd_right ht _
    have nt : t ≠ 2 := by rintro rfl;exact odd ht
    have th : t ≠ 3 := by rintro rfl;exact clean d
    exact ⟨mem_filter.mpr ⟨closed _ pt nt th _ hp d,d⟩,nt,th⟩
  obtain ⟨rm,r2,r3⟩:=all rp rd
  by_cases ex : p ∈ (P.filter (fun x => ¬∃ r ∈ P, x+1=2*r))
  · rw [if_pos ex]
    obtain ⟨z,hz⟩:=rd
    have nz : z ≠ 1 := by
      intro h;rw [h,mul_one] at hz
      exact (mem_filter.mp ex).2 ⟨r,(mem_filter.mp rm).1,by omega⟩
    let t:=z.minFac
    have tp : t.Prime := Nat.minFac_prime nz
    have tz : t ∣ z := Nat.minFac_dvd _
    have tx : t ∣ x := hz ▸ dvd_mul_of_dvd_right tz _
    have neq : r ≠ t := by
      intro h
      have sq : r*r ∣ x := by rw [hz];exact Nat.mul_dvd_mul_left _ (h ▸ tz)
      exact square r rp r2 r3 p hp (eq ▸ dvd_mul_of_dvd_right sq _)
    exact one_lt_card.mpr ⟨r,rm,t,(all tp tx).1,neq⟩
  · rw [if_neg ex]
    exact card_pos.mpr ⟨r,rm⟩

/-- Bound the 7 mod 24 primes with no simple odd divisor of their successor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    (P.filter (fun p => p % 24 = 7 ∧ (P.filter (fun r => r ∣ p+1)).card = 0)).card ≤ A

/-- Bound the 7 mod 24 primes with exactly one simple odd divisor of their successor. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    (P.filter (fun p => p % 24 = 7 ∧ (P.filter (fun r => r ∣ p+1)).card = 1)).card ≤ A

theorem chain_count {m : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (no3 : 3 ∉ P)
    (eq : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m+1)*3^5*∏ p ∈ P, p)
    (X Y : ℕ)
    (hx : (P.filter (fun p => p % 24 = 7 ∧ (P.filter (fun r => r ∣ p+1)).card = 0)).card ≤ X)
    (hy : (P.filter (fun p => p % 24 = 7 ∧ (P.filter (fun r => r ∣ p+1)).card = 1)).card ≤ Y) :
    (P.filter (fun p => ∀ r ∈ P, p+1 ≠ 2*r)).card ≤ 2*(10+X+Y) := by
  classical
  obtain ⟨cl,_,uniq,_,_,sq,_,_⟩:=facts (N:=({3}:Finset ℕ)) pr
    (fun t pt dv => by
      have he := (Nat.prime_dvd_prime_iff_eq pt Nat.prime_three).mp (pt.dvd_of_dvd_pow dv)
      simpa using he) eq
  have close := fun r (hr:r.Prime) (h2:r ≠ 2) (h3:r ≠ 3) => cl r hr h2 (by simpa using h3)
  have square := fun r (hr:r.Prime) (h2:r ≠ 2) (h3:r ≠ 3) => sq r hr h2 (by simpa using h3)
  have owned : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q := by
    intro r hr
    exact uniq r (pr r hr).1 (pr r hr).2 (by intro ht;have := mem_singleton.mp ht;exact no3 (this ▸ hr))

  let A := P.filter (fun p => p % 12 = 1)
  let B := P.filter (fun p => p % 24 = 7)
  let D := P \ (A ∪ B)
  let children := fun p : ℕ => P.filter (fun r => r ∣ p+1)
  let Z := P.filter (fun p => p % 24 = 7 ∧ (children p).card = 0)
  let U := P.filter (fun p => p % 24 = 7 ∧ (children p).card = 1)
  let F := (D ∪ Z) ∪ U
  let R := P.filter (fun p => ¬∃ r ∈ P, p+1 = 2*r)
  have hab : Disjoint A B := by
    apply disjoint_left.mpr
    intro p ha hb
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    omega
  have hsub : A ∪ B ⊆ P := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc := count_classes pr no3 eq
  change P.card ≤ A.card+B.card+10 at hc
  have hd : D.card ≤ 10 := by
    dsimp only [D]
    rw [card_sdiff_of_subset hsub,card_union_of_disjoint hab]
    omega
  have hf : F.card ≤ 10+X+Y := by
    change Z.card ≤ X at hx
    change U.card ≤ Y at hy
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hd hx)) hy)
  have hfP : F ⊆ P := union_subset (union_subset sdiff_subset (filter_subset _ _)) (filter_subset _ _)
  have hrP : R ⊆ P := filter_subset _ _
  have dis : (P : Set ℕ).PairwiseDisjoint children := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro r hr hr'
    exact ne (owned r (mem_filter.mp hr).1 p hp q hq (mem_filter.mp hr).2 (mem_filter.mp hr').2)
  have small : P.biUnion children ⊆ P := by
    intro r hr;obtain ⟨q,_,hq⟩:=mem_biUnion.mp hr;exact (mem_filter.mp hq).1
  have edges:=card_le_card small
  rw [card_biUnion dis] at edges

  have point (p : ℕ) (hp : p ∈ P) :
      1 + (if p ∈ R then 1 else 0) ≤ (children p).card + (if p ∈ F then 1 else 0)*2 := by
    by_cases hf' : p ∈ F
    · rw [if_pos hf']; split_ifs <;> omega
    rw [if_neg hf',zero_mul,add_zero]
    by_cases ha : p % 12 = 1
    · exact branch_children pr no3 close square hp (by omega) (by omega)
    have h7 : p % 24 = 7 := by
      by_contra hn
      apply hf'
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hp, by simp [A,B,ha,hn]⟩))
    have hn0 : (children p).card ≠ 0 := fun h => hf' (mem_union_left _ (mem_union_right _
      (show p ∈ Z from mem_filter.mpr ⟨hp,h7,h⟩)))
    have hn1 : (children p).card ≠ 1 := fun h => hf' (mem_union_right _
      (show p ∈ U from mem_filter.mpr ⟨hp,h7,h⟩))
    split_ifs <;> omega
  have total := sum_le_sum point
  simp only [sum_add_distrib, ←sum_mul, sum_const, nsmul_eq_mul, mul_one, sum_boole, Nat.cast_id] at total
  have back (S : Finset ℕ) (hS : S ⊆ P) : P.filter (fun p => p ∈ S) = S := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun hp => hS hp))
  rw [back R hrP, back F hfP] at total
  have rr : P.filter (fun p => ∀ r ∈ P, p+1 ≠ 2*r) = R := by simp [R]
  rw [rr]
  omega

theorem bounded_exponent (k : ℕ) : ∃ M : ℕ, ∀ (m : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m+1)*3^5*∏ p ∈ P, p →
    (P.filter (fun p => ∀ r ∈ P, p+1 ≠ 2*r)).card ≤ k → m ≤ M := by
  obtain ⟨b,hb,gap⟩ := block_gap k (486/244)
  obtain ⟨M,hM⟩ := exists_nat_gt (b / (486/244-b))
  refine ⟨M, ?_⟩
  intro m P pr eq roots
  obtain ⟨T,hT,values,prodT⟩ := prime_blocks P pr
  let N := ∏ p ∈ P, (p:ℚ)
  have pos : 0 < N := prod_pos (fun p hp => by exact_mod_cast (pr p hp).1.pos)
  have e : ((2:ℚ)^m + 1) * (1+3^5) * ∏ p ∈ P, ((p:ℚ)+1) =
      2^(m+1)*3^5*∏ p ∈ P, (p:ℚ) := by
    have castEq := congrArg (fun z : ℕ => (z:ℚ)) eq
    push_cast at castEq
    convert castEq using 1 <;> ring
  rw [pow_succ (2:ℚ) m] at e
  have prod : T.prod * N = ∏ p ∈ P, ((p:ℚ)+1) := by
    rw [prodT]
    dsimp only [N]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (pr p hp).1.ne_zero
    field_simp
  rw [← prod] at e
  change ((2:ℚ)^m + 1) * (1+3^5) * (T.prod*N) = 2^m*2*3^5*N at e
  have bal : ((2:ℚ)^m + 1) * T.prod = (486/244)*2^m := by
    apply (mul_left_inj' pos.ne').mp
    linear_combination e / 244
  have powpos : 0 < (2:ℚ)^m := by positivity
  have less : T.prod < 486/244 := by
    by_contra! h
    nlinarith [mul_nonneg powpos.le (sub_nonneg.mpr h)]
  have small := gap T (hT.trans roots) values less
  have den : 0 < (486/244:ℚ)-b := sub_pos.mpr hb
  have powle : (2:ℚ)^m ≤ b/(486/244-b) := by
    apply (le_div_iff₀ den).mpr
    nlinarith only [bal, mul_le_mul_of_nonneg_left small (show 0 ≤ (2:ℚ)^m+1 by positivity)]
  have hlt : (2:ℕ)^m < M := by exact_mod_cast powle.trans_lt hM
  exact (Nat.lt_two_pow_self (n := m)).le.trans hlt.le

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨X,hX⟩ ⟨Y,hY⟩
  obtain ⟨M,hM⟩ := bounded_exponent (2*(10+X+Y))
  refine ⟨M+1, fun n h hiff he hlo hsieve hfermat hodd => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let m := padicValNat 2 n
  rw [ha, he] at E
  change (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m+1) * 3^5 * ∏ p ∈ P, p at E

  have hroots := chain_count hP h3P E X Y (hX n h hiff he hlo hsieve hfermat hodd)
    (hY n h hiff he hlo hsieve hfermat hodd)
  have hm := hM m P hP E hroots
  have sub : n.primeFactors.filter (fun p => p % 12 = 1) ⊆ n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    obtain ⟨mem,modp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem,by omega⟩
  exact (card_le_card sub).trans ((OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h).trans
    (Nat.add_le_add_right hm 1))

/-- The original sibling bound implies both of the smaller counting hypotheses. -/
theorem of_sibling : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨K,hK⟩
  apply main
  all_goals
    refine ⟨K, fun n h hi he hlo hs hf ho => ?_⟩
    apply le_trans (card_le_card ?_) (hK n h hi he hlo hs hf ho)
    intro p hp
    obtain ⟨hp, h7, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hp).1, h7⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R2
