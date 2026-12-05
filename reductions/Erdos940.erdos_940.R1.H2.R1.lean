import OMAReductions.R_Erdos940_erdos_940_R1
import Mathlib

/-!
Normalize each diagonal by the class of one coefficient modulo rational
r-th powers. There are then two distinct analytic problems: sums of two
blocks of pure powers, and diagonals with at least three coefficient classes.
The dilation and coordinate changes below preserve zero natural density in
both directions. Credit: @speech115.
-/

namespace OMA.R_Erdos940_erdos_940_R1_H2_R1

open Finset Filter
open scoped Topology

/-- Two coefficient classes give a sum of two blocks of pure powers. The
weighted block has at most as many variables as the unweighted block. -/
def H1 : Prop :=
  ∀ r ≥ 3, ∀ d : ℕ, 1 < d → (∀ p, d.factorization p < r) →
    ∀ I : Finset (Fin r), I.Nonempty → Iᶜ.Nonempty → Iᶜ.card ≤ I.card →
    {n : ℕ | ∃ x : Fin r → ℕ, n = (∑ i ∈ I, (x i)^r) +
      d * ∑ i ∈ Iᶜ, (x i)^r}.HasDensity 0

/-- At least three coefficient classes, in r-th-power-free representatives
with one chosen coefficient equal to one. -/
def H2 : Prop :=
  ∀ r ≥ 3, ∀ b : Fin r → ℕ,
    (∀ i, 0 < b i ∧ ∀ p, (b i).factorization p < r) →
    (∃ j, b j = 1) → (∃ i j, 1 < b i ∧ 1 < b j ∧ b i ≠ b j) →
    {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, b i*(x i)^r}.HasDensity 0

section

/-- Scale the cutoff as well as the elements. This also gives the reverse
implication for a dilation of a density-zero set. -/
private theorem zero_of_scaled_subset {S T : Set ℕ} {c : ℕ} (hc : 0 < c)
    (h : ∀ n ∈ S, c*n ∈ T) (hT : T.HasDensity 0) : S.HasDensity 0 := by
  have ht : Tendsto (fun X : ℕ => c*X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hc) tendsto_id
  have H : Tendsto (fun X : ℕ => (c : ℝ) * T.partialDensity Set.univ (c*X)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def,mul_zero] using (hT.comp ht).const_mul (c : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
  · intro X
    simp [Set.partialDensity]
    positivity
  · intro X
    have sub : (fun n : ℕ => c*n) '' (S ∩ Set.Iio X) ⊆ T ∩ Set.Iio (c*X) := by
      rintro _ ⟨n,⟨hn,hX⟩,rfl⟩
      exact ⟨h n hn, Nat.mul_lt_mul_of_pos_left hX hc⟩
    have hcard := Set.ncard_le_ncard sub ((Set.finite_Iio _).inter_of_right _)
    rw [Set.ncard_image_of_injective _ (fun _ _ hab => Nat.eq_of_mul_eq_mul_left hc hab)] at hcard
    have hreal : ((S ∩ Set.Iio X).ncard : ℝ) ≤ (T ∩ Set.Iio (c*X)).ncard := by
      exact_mod_cast hcard
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    simp only [Set.partialDensity,Set.univ_inter,Set.inter_univ,Set.ncard_Iio_nat,Nat.cast_mul]
    simpa [div_eq_mul_inv,hc',mul_comm,mul_left_comm,mul_assoc] using
      (div_le_div_of_nonneg_right hreal (Nat.cast_nonneg X))

private theorem zero_of_subset {S T : Set ℕ} (h : S ⊆ T) (ht : T.HasDensity 0) : S.HasDensity 0 :=
  zero_of_scaled_subset (c := 1) Nat.zero_lt_one (fun _ hn => by simpa using h hn) ht

/-- Absorbing a positive r-th power in each coordinate preserves zero density.
The product of the coordinate scalars is a common denominator. -/
theorem coordinate_powers {r : ℕ} (b c : Fin r → ℕ) (hc : ∀ i, 0 < c i) :
    {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, (b i*(c i)^r)*(x i)^r}.HasDensity 0 ↔
    {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, b i*(x i)^r}.HasDensity 0 := by
  constructor
  · intro h
    let L := ∏ i, c i
    have hL : 0 < L := Finset.prod_pos (fun i _ => hc i)
    refine zero_of_scaled_subset (c := L^r) (Nat.pow_pos hL) ?_ h
    rintro n ⟨x,rfl⟩
    refine ⟨fun i => (L/c i)*x i, ?_⟩
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hcL : c i ∣ L := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
    calc
      L^r * (b i * x i^r) = b i * ((c i * (L/c i))^r * x i^r) := by
        rw [Nat.mul_div_cancel' hcL]; ring
      _ = _ := by simp only [mul_pow]; ring
  · apply zero_of_subset
    rintro n ⟨x,rfl⟩
    exact ⟨fun i => c i*x i,Finset.sum_congr rfl (fun i _ => by rw [mul_pow]; ring)⟩

/-- Multiplication of every coefficient by the same positive integer preserves
zero density. One direction uses the cutoff c*X, the other uses n ≤ c*n. -/
theorem common_factor {r : ℕ} (a : Fin r → ℕ) (c : ℕ) (hc : 0 < c) :
    {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, (c*a i)*(x i)^r}.HasDensity 0 ↔
    {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, a i*(x i)^r}.HasDensity 0 := by
  let S := {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, a i*(x i)^r}
  constructor
  · apply zero_of_scaled_subset hc
    rintro n ⟨x,rfl⟩
    exact ⟨x,by simp only [Finset.mul_sum,mul_assoc]⟩
  · intro h
    have inclusion : {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, (c*a i)*(x i)^r} ⊆
        (fun n => c*n) '' S := by
      rintro _ ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,by simp only [Finset.mul_sum,mul_assoc]⟩
    apply zero_of_subset inclusion
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    · intro X
      simp [Set.partialDensity]
      positivity
    · intro X
      have sub : ((fun n => c*n) '' S) ∩ Set.Iio X ⊆ (fun n => c*n) '' (S ∩ Set.Iio X) := by
        rintro _ ⟨⟨n,hn,rfl⟩,hlt⟩
        exact ⟨n,⟨hn,lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hc) hlt⟩,rfl⟩
      have hf := (Set.finite_Iio X).inter_of_right S
      have hcard := (Set.ncard_le_ncard sub (hf.image _)).trans (Set.ncard_image_le hf)
      simp only [Set.partialDensity,Set.univ_inter,Set.inter_univ,Set.ncard_Iio_nat]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg X)

private theorem split_coefficient (r : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ n = b*c^r ∧
      ∀ p, b.factorization p = n.factorization p % r := by
  let f := n.factorization.mapRange (fun e => e%r) (by simp)
  let g := n.factorization.mapRange (fun e => e/r) (by simp)
  have hf (p) (hp : p ∈ f.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have hg (p) (hp : p ∈ g.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  let b := f.prod (· ^ ·)
  let c := g.prod (· ^ ·)
  have hb : 0 < b := Finset.prod_pos (fun p hp => Nat.pow_pos (hf p hp).pos)
  have hc : 0 < c := Finset.prod_pos (fun p hp => Nat.pow_pos (hg p hp).pos)
  have fb : b.factorization = f := Nat.prod_pow_factorization_eq_self hf
  have fc : c.factorization = g := Nat.prod_pow_factorization_eq_self hg
  refine ⟨b,c,hb,hc,?_,fun p => by rw [fb]; rfl⟩
  apply Nat.factorization_inj hn.ne' (Nat.mul_ne_zero hb.ne' (pow_ne_zero _ hc.ne'))
  rw [Nat.factorization_mul hb.ne' (pow_ne_zero _ hc.ne'),Nat.factorization_pow,fb,fc]
  ext p
  exact (Nat.mod_add_div (n.factorization p) r).symm

private theorem recover_exponent {r e : ℕ}
    (h : e = 0 ∨ r < e ∧ e < 2*r) :
    e = if e%r=0 then 0 else r+e%r := by
  rcases h with rfl | ⟨hlo,hhi⟩
  · simp
  · have hm : e % r = e-r := by
      rw [Nat.mod_eq_sub_mod hlo.le, Nat.mod_eq_of_lt (by omega)]
    rw [hm,if_neg (by omega)]
    omega

/-- Normalization at an arbitrary pivot preserves all equality classes
of a canonical coefficient tuple and the zero-density assertion. -/
theorem normalize {r : ℕ} (hr : 0 < r) (a : Fin r → ℕ) (j : Fin r)
    (ha : ∀ i, 0 < a i ∧ ∀ p, (a i).factorization p = 0 ∨
      r < (a i).factorization p ∧ (a i).factorization p < 2*r) :
    ∃ b : Fin r → ℕ, (∀ i, 0 < b i ∧ ∀ p, (b i).factorization p < r) ∧
      b j = 1 ∧ (∀ i k, b i = b k ↔ a i = a k) ∧
      ({n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, a i*(x i)^r}.HasDensity 0 ↔
       {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, b i*(x i)^r}.HasDensity 0) := by
  let M := (a j)^(r-1)
  have hM : 0 < M := Nat.pow_pos (ha j).1
  choose b c hb hc he hf using fun i => split_coefficient r (Nat.mul_pos hM (ha i).1)
  refine ⟨b,fun i => ⟨hb i,fun p => hf i p ▸ Nat.mod_lt _ hr⟩,?_,?_,?_⟩
  · have hm : M*a j = (a j)^r := by
      dsimp only [M]
      rw [← pow_succ, Nat.sub_add_cancel hr]
    apply Nat.factorization_inj (hb j).ne' one_ne_zero
    ext p
    rw [hf,hm,Nat.factorization_pow]
    simp
  · intro i k
    constructor
    · intro h
      apply Nat.factorization_inj (ha i).1.ne' (ha k).1.ne'
      ext p
      have hk : (M*a i).factorization p % r = (M*a k).factorization p % r := by
        rw [← hf,← hf,h]
      rw [Nat.factorization_mul hM.ne' (ha i).1.ne',
          Nat.factorization_mul hM.ne' (ha k).1.ne'] at hk
      have hres : (a i).factorization p ≡ (a k).factorization p [MOD r] :=
        Nat.ModEq.add_left_cancel' (M.factorization p) hk
      exact (recover_exponent ((ha i).2 p)).trans
        (hres ▸ (recover_exponent ((ha k).2 p)).symm)
    · intro h
      apply Nat.factorization_inj (hb i).ne' (hb k).ne'
      ext p
      rw [hf,hf,h]
  · apply (common_factor a M hM).symm.trans
    simpa only [he] using coordinate_powers b c hc

private theorem two_blocks {r : ℕ} (I : Finset (Fin r)) (d : ℕ) :
    {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, (if i ∈ I then 1 else d)*(x i)^r} =
      {n : ℕ | ∃ x : Fin r → ℕ, n = (∑ i ∈ I, (x i)^r) + d * ∑ i ∈ Iᶜ, (x i)^r} := by
  have eq (x : Fin r → ℕ) : (∑ i, (if i ∈ I then 1 else d)*x i^r) =
      (∑ i ∈ I, (x i)^r) + d * ∑ i ∈ Iᶜ, (x i)^r := by
    rw [← I.sum_add_sum_compl (fun i => (if i ∈ I then 1 else d)*x i^r),Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => by simp [hi])
    · exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])
  ext n
  exact exists_congr fun x => by rw [eq]

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_R1.H2 := by
  intro htwo hthree r hr a ha haNe
  let fiber (i : Fin r) := Finset.univ.filter (fun k => a k = a i)
  obtain ⟨j,_,hmax⟩ := Finset.univ.exists_max_image (fun i => (fiber i).card)
    ⟨(⟨0,by omega⟩ : Fin r),Finset.mem_univ _⟩
  obtain ⟨b,hb,hj,hclasses,hzero⟩ := normalize (by omega) a j ha
  apply hzero.mpr
  by_cases hmany : ∃ i k, 1 < b i ∧ 1 < b k ∧ b i ≠ b k
  · exact hthree r hr b hb ⟨j,hj⟩ hmany
  have hother : ∃ u, 1 < b u := by
    by_contra! hall
    obtain ⟨i,k,hik⟩ := haNe
    have hi := (hb i).1
    have hk := (hb k).1
    exact hik ((hclasses i k).mp (by have := hall i; have := hall k; omega))
  obtain ⟨u,hu⟩ := hother
  let I := Finset.univ.filter (fun i => b i = 1)
  have memI (i : Fin r) : i ∈ I ↔ b i = 1 := by simp [I]
  have hcoeff : b = fun i => if i ∈ I then 1 else b u := by
    funext i
    split_ifs with hi
    · exact (memI i).mp hi
    · by_contra hne
      have hi1 := mt (memI i).mpr hi
      exact hmany ⟨i,u,by have := (hb i).1; omega,hu,hne⟩
  have hIn : I.Nonempty := ⟨j,(memI j).mpr hj⟩
  have hOut : Iᶜ.Nonempty := ⟨u,Finset.mem_compl.mpr (mt (memI u).mp (by omega))⟩
  have hI : I = fiber j := by
    ext i
    simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and,← hj] using
      (memI i).trans (hj ▸ hclasses i j)
  have hIc : Iᶜ = fiber u := by
    ext i
    simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,
      ← hclasses i u]
    by_cases hi : i ∈ I
    · have h1 := (memI i).mp hi
      simp [hi,h1,show 1 ≠ b u by omega]
    · have heq := congrFun hcoeff i
      simpa [hi] using (show b i = b u by simpa [hi] using heq)
  have hsize : Iᶜ.card ≤ I.card := by rw [hIc,hI]; exact hmax u (Finset.mem_univ u)
  have ht := htwo r hr (b u) hu (hb u).2 I hIn hOut hsize
  rw [← two_blocks] at ht
  exact hcoeff ▸ ht

/-- Multiplying an r-th-power-free coefficient by its radical to the r-th
power recovers a canonical coefficient. Taking exponents mod r recovers the
original, so this lifting cannot collapse distinct coefficients. -/
private theorem lift_coefficient {b r : ℕ} (hb : 0 < b)
    (hfree : ∀ p, b.factorization p < r) :
    ∃ c : ℕ, 0 < c ∧ (∀ p, (b*c^r).factorization p = 0 ∨
      r < (b*c^r).factorization p ∧ (b*c^r).factorization p < 2*r) ∧
      ∀ p, (b*c^r).factorization p % r = b.factorization p := by
  let f := b.factorization.mapRange (fun e => if e=0 then 0 else 1) (by simp)
  let c := f.prod (· ^ ·)
  have hf (p) (hp : p ∈ f.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have hc : 0 < c := Finset.prod_pos (fun p hp => Nat.pow_pos (hf p hp).pos)
  have fc : c.factorization = f := Nat.prod_pow_factorization_eq_self hf
  have ex (p : ℕ) : (b*c^r).factorization p =
      b.factorization p+r*(if b.factorization p=0 then 0 else 1) := by
    rw [Nat.factorization_mul hb.ne' (pow_ne_zero _ hc.ne'),Nat.factorization_pow,fc]
    rfl
  refine ⟨c,hc,fun p => ?_,fun p => ?_⟩
  · rw [ex]
    split_ifs with h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp only [mul_one]; have := hfree p; omega)
  · rw [ex,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hfree p)]

/-- Necessity of the normalized mixed-form assertion, for any positive
r-th-power-free tuple with two different coefficients. -/
theorem free_of_parent (H : OMA.R_Erdos940_erdos_940_R1.H2) {r : ℕ} (hr : 3 ≤ r)
    (b : Fin r → ℕ) (hb : ∀ i, 0 < b i ∧ ∀ p, (b i).factorization p < r)
    (hh : ∃ i j, b i ≠ b j) :
    {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, b i*(x i)^r}.HasDensity 0 := by
  choose c hc hcan hres using fun i => lift_coefficient (hb i).1 (hb i).2
  apply (coordinate_powers b c hc).mp
  apply H r hr _ (fun i => ⟨Nat.mul_pos (hb i).1 (Nat.pow_pos (hc i)),hcan i⟩)
  obtain ⟨i,j,hne⟩ := hh
  refine ⟨i,j,fun eq => hne ?_⟩
  apply Nat.factorization_inj (hb i).1.ne' (hb j).1.ne'
  ext p
  rw [← hres i p,← hres j p,eq]

/-- The two remaining density questions together are equivalent to the
original hypothesis for canonical coefficient tuples. -/
theorem iff_blocks : OMA.R_Erdos940_erdos_940_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_,?_⟩, fun ⟨h1,h2⟩ => main h1 h2⟩
  · intro r hr d hd hf I hin hout _
    rw [← two_blocks]
    apply free_of_parent h hr
    · intro i
      split_ifs with hi
      · exact ⟨Nat.zero_lt_one,fun p => by simp; omega⟩
      · exact ⟨by omega,hf⟩
    · obtain ⟨i,hi⟩ := hin
      obtain ⟨j,hj⟩ := hout
      exact ⟨i,j,by simp [hi,Finset.mem_compl.mp hj,hd.ne]⟩
  · intro r hr b hb _ hh
    obtain ⟨i,j,_,_,hne⟩ := hh
    exact free_of_parent h hr b hb ⟨i,j,hne⟩

end

end OMA.R_Erdos940_erdos_940_R1_H2_R1
