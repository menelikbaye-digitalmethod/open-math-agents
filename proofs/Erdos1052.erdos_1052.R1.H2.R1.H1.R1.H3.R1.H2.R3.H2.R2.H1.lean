import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R2

/-! Quantitative upper bounds on the three least repeated odd prime factors via the Graham path
bound and a unified reciprocal-sum tail majorant. -/

namespace OMA.E1052ThreeLeast

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (kernel_balance facts exists_child path_bound one_add_le_B B_step B_anti two_mul_le)

/- ### 1. Eligible primes and path weights -/

def eligible (p : ℕ) : Bool :=
  decide (7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4) &&
    [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].all (fun d => decide (p = d ∨ p % d ≠ 0))

def weight (p : ℕ) : ℚ :=
  match p with
  | 7 => 512 / 411
  | 13 => 448 / 411
  | 31 => 256 / 243
  | 37 => 266 / 255
  | 43 => 77 / 75
  | 61 => 248 / 243
  | 67 => 119 / 117
  | 73 => 259 / 255
  | 97 => 784 / 771
  | 103 => 416 / 411
  | 127 => 112 / 111
  | 151 => 133 / 132
  | 157 => 79 / 78
  | 163 => 656 / 651
  | 181 => 728 / 723
  | 193 => 776 / 771
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem eligible_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p % 6 = 1)
    (h5 : p % 5 ≠ 4) : eligible p = true := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨h7, h6, h5⟩, fun d hd => ?_⟩
  have hbig : 1 < d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  by_cases e : p = d
  · exact Or.inl e
  · right
    intro h0
    have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega

private theorem weight_large {p : ℕ} (h : 200 < p) : weight p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold weight
  split <;> first | rfl | omega

set_option maxRecDepth 12000 in
private theorem small_weights : ∀ p : Fin 201, eligible p.val = true →
    (1 + 1 / (p.val : ℚ) ≤ weight p.val) ∧
    weight p.val ≤ ((p.val : ℚ) + 1) / ((p.val : ℚ) - 1) ∧
    (1 + 1 / (p.val : ℚ)) * ((3002 : ℚ) / 3000) ≤ weight p.val := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem small_edges : ∀ c : Fin 201, eligible c.val = true → ∀ t : Fin 72,
    let p := (6 * t.val + 2) * c.val - 1
    p ≤ 3000 → eligible p = true → (1 + 1 / (c.val : ℚ)) * weight p ≤ weight c.val := by
  decide +kernel

private theorem weight_bounds {p : ℕ} (el : eligible p = true) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have h7 : 7 ≤ p := by
    simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at el
    exact el.1.1
  by_cases h : 200 < p
  · rw [weight_large h]
    exact ⟨one_add_le_B (by omega), le_rfl⟩
  · have H := small_weights ⟨p, by omega⟩ el
    exact ⟨H.1, H.2.1⟩

private theorem weight_nonneg {p : ℕ} (el : eligible p = true) : 0 ≤ weight p := by
  exact le_trans (by positivity : (0 : ℚ) ≤ 1 + 1 / (p : ℚ)) (weight_bounds el).1

private theorem one_le_weight {p : ℕ} (el : eligible p = true) : 1 ≤ weight p := by
  have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
  linarith [(weight_bounds el).1]

private theorem weight_step {c p : ℕ} (cp : c.Prime) (cb : 7 ≤ c) (cm : c % 6 = 1)
    (cf : c % 5 ≠ 4) (pp : p.Prime) (pb : 7 ≤ p) (pm : p % 6 = 1) (pf : p % 5 ≠ 4)
    (div : c ∣ p + 1) : (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have ec := eligible_of_prime cp cb cm cf
  have ep := eligible_of_prime pp pb pm pf
  have le := two_mul_le cp (by omega) pp (by omega) div
  by_cases bc : 200 < c
  · rw [weight_large bc, weight_large (by omega : 200 < p)]
    exact B_step (by omega) le
  by_cases bp : 3000 < p
  · rw [weight_large (by omega : 200 < p)]
    have hab := B_anti (a := 3001) (b := p) (by norm_num) (by omega)
    have tab := (small_weights ⟨c, by omega⟩ ec).2.2
    change (1 + 1 / (c : ℚ)) * (3002 / 3000) ≤ weight c at tab
    norm_num at hab
    rw [show (3002 : ℚ) / 3000 = 1501 / 1500 by norm_num] at tab
    exact (mul_le_mul_of_nonneg_left hab (by positivity)).trans tab
  obtain ⟨u, hu⟩ := div
  have um : u % 6 = 2 := by
    have eq := congrArg (fun x : ℕ => x % 6) hu
    change (p + 1) % 6 = (c * u) % 6 at eq
    rw [Nat.add_mod, Nat.mul_mod, cm, pm] at eq
    omega
  have huB : u ≤ 429 := by
    nlinarith [Nat.sub_add_cancel cb]
  let t : Fin 72 := ⟨u / 6, by omega⟩
  have et : 6 * t.val + 2 = u := by dsimp [t]; omega
  have pe : (6 * t.val + 2) * c - 1 = p := by rw [et, mul_comm, ← hu]; omega
  have tab := small_edges ⟨c, by omega⟩ ec t
  dsimp only at tab
  rw [pe] at tab
  exact tab (by omega) ep

/- ### 2. Finite geometric sums, product bounds, and Weierstrass inequality -/

private theorem geometric_sum {x : ℚ} (hx : 0 ≤ x) (hlt : x < 1) :
    ∀ (n : ℕ) (s : Finset ℕ) (a : ℕ), s.card = n → (∀ i ∈ s, a ≤ i) →
      ∑ i ∈ s, x ^ i ≤ x ^ a / (1 - x) := by
  intro n
  induction n with
  | zero =>
    intro s a h _
    rw [Finset.card_eq_zero.mp h]
    simpa using div_nonneg (pow_nonneg hx a) (by linarith : 0 ≤ 1 - x)
  | succ n ih =>
    intro s a h ha
    have ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' ne
    have hm := s.min'_mem ne
    have ham : a ≤ m := ha m hm
    have rest := ih (s.erase m) (m + 1) (by rw [Finset.card_erase_of_mem hm, h]; rfl) (by
      intro i hi
      have hl : m ≤ i := s.min'_le _ (Finset.mem_of_mem_erase hi)
      have hne := Finset.ne_of_mem_erase hi
      omega)
    rw [← Finset.add_sum_erase _ _ hm]
    calc
      _ ≤ x ^ m + x ^ (m + 1) / (1 - x) := add_le_add le_rfl rest
      _ = x ^ m / (1 - x) := by
            rw [pow_succ]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx hlt.le ham) (by linarith)

private theorem geometric_sum_fin {x : ℚ} (hx : 0 ≤ x) (hlt : x < 1) (M : ℕ) :
    ∑ i : Fin M, x ^ (i : ℕ) ≤ 1 / (1 - x) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => x ^ i)]
  have h := geometric_sum hx hlt (Finset.range M).card (Finset.range M) 0 rfl (fun _ _ => Nat.zero_le _)
  simpa using h

private theorem prod_bound_by_sum {ι : Type*} (F : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ F, 0 ≤ x i) {C : ℚ} (hC : ∑ i ∈ F, x i ≤ C) (hlt : C < 1) :
    ∏ i ∈ F, (1 + x i) ≤ 1 / (1 - C) := by
  classical
  have main : ∀ G : Finset ι, G ⊆ F → (1 - ∑ i ∈ G, x i) * (∏ i ∈ G, (1 + x i)) ≤ 1 := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp
    | @insert t G ht ih =>
      intro hg
      have g : G ⊆ F := (Finset.subset_insert _ _).trans hg
      have v := hx t (hg (Finset.mem_insert_self ..))
      have s : 0 ≤ ∑ i ∈ G, x i := Finset.sum_nonneg fun i hi => hx i (g hi)
      have pos : 0 ≤ ∏ i ∈ G, (1 + x i) :=
        Finset.prod_nonneg fun i hi => by have := hx i (g hi); linarith
      have step : (1 - (x t + ∑ i ∈ G, x i)) * (1 + x t) ≤ 1 - ∑ i ∈ G, x i := by
        nlinarith [mul_nonneg v s, sq_nonneg (x t)]
      rw [Finset.sum_insert ht, Finset.prod_insert ht, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right step pos).trans (ih g)
  have pos : 0 ≤ ∏ i ∈ F, (1 + x i) :=
    Finset.prod_nonneg fun i hi => by have := hx i hi; linarith
  apply (le_div_iff₀ (by linarith : 0 < 1 - C)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith) pos).trans (main F (Finset.Subset.refl F))

private theorem weierstrass_prod {ι : Type*} (F : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ F, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ F, x i ≤ ∏ i ∈ F, (1 - x i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert t G ht ih =>
    have hG : ∀ i ∈ G, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxt := hx t (Finset.mem_insert_self t G)
    have hs : 0 ≤ ∑ i ∈ G, x i := Finset.sum_nonneg fun i hi => (hG i hi).1
    rw [Finset.sum_insert ht, Finset.prod_insert ht]
    have ihG := ih hG
    have hmul : (1 - x t) * (1 - ∑ i ∈ G, x i) ≤ (1 - x t) * ∏ i ∈ G, (1 - x i) :=
      mul_le_mul_of_nonneg_left ihG (by linarith)
    nlinarith [mul_nonneg hxt.1 hs]

private theorem prod_ratio_le_of_sum_inv {U : Finset ℕ} {σ : ℚ}
    (hU : ∀ z ∈ U, 2 ≤ z) (hσ : ∑ z ∈ U, (1 : ℚ) / (z : ℚ) ≤ σ) (hσ1 : σ < 1) :
    ∏ z ∈ U, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 / (1 - σ) := by
  have hinv_le : ∀ z ∈ U, (0 : ℚ) ≤ 1 / (z : ℚ) ∧ 1 / (z : ℚ) ≤ 1 := fun z hz => by
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hU z hz
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; linarith
  have hw := weierstrass_prod U (fun z => (1 : ℚ) / (z : ℚ)) hinv_le
  have h1 : 1 - σ ≤ ∏ z ∈ U, (1 - (1 : ℚ) / (z : ℚ)) := by linarith
  have hmul : (∏ z ∈ U, (1 - (1 : ℚ) / (z : ℚ))) * ∏ z ∈ U, ((z : ℚ) / ((z : ℚ) - 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun z hz => ?_
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hU z hz
    field_simp [(by linarith : (z : ℚ) ≠ 0), (by linarith : (z : ℚ) - 1 ≠ 0)]
  have hpos : 0 ≤ ∏ z ∈ U, ((z : ℚ) / ((z : ℚ) - 1)) := Finset.prod_nonneg fun z hz => by
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hU z hz
    exact div_nonneg (by linarith) (by linarith)
  rw [le_div_iff₀ (by linarith : 0 < 1 - σ), mul_comm]
  calc (1 - σ) * ∏ z ∈ U, ((z : ℚ) / ((z : ℚ) - 1))
      ≤ (∏ z ∈ U, (1 - (1 : ℚ) / (z : ℚ))) * ∏ z ∈ U, ((z : ℚ) / ((z : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right h1 hpos
    _ = 1 := hmul

private theorem tail_K_bound {S B : Finset ℕ} {σ : ℚ}
    (hBS : B ⊆ S) (hS : ∀ z ∈ S, 2 ≤ z)
    (hσ : ∑ z ∈ S \ B, (1 : ℚ) / (z : ℚ) ≤ σ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) ≤ (∏ b ∈ B, (1 + 1 / (b : ℚ) ^ 2)) * (1 / (1 - σ ^ 2)) := by
  have hsplit : ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) =
      (∏ b ∈ B, (1 + 1 / (b : ℚ) ^ 2)) * ∏ z ∈ S \ B, (1 + 1 / (z : ℚ) ^ 2) := by
    rw [← Finset.prod_union disjoint_sdiff, Finset.union_sdiff_of_subset hBS]
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => by positivity)
  have hsum2 : ∑ z ∈ S \ B, (1 : ℚ) / (z : ℚ) ^ 2 ≤ σ ^ 2 := by
    have hterm : ∀ z ∈ S \ B, (1 : ℚ) / (z : ℚ) ^ 2 ≤ σ * (1 / (z : ℚ)) := fun z hz => by
      have hzpos : (0 : ℚ) < z := by
        have := hS z (Finset.mem_sdiff.mp hz).1
        exact_mod_cast (by omega : 0 < z)
      have hzle : (1 : ℚ) / (z : ℚ) ≤ σ :=
        (Finset.single_le_sum (f := fun (w : ℕ) => (1 : ℚ) / (w : ℚ))
          (fun _ _ => by positivity) hz).trans hσ
      calc (1 : ℚ) / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) := by ring
        _ ≤ σ * (1 / (z : ℚ)) := mul_le_mul_of_nonneg_right hzle (by positivity)
    calc ∑ z ∈ S \ B, (1 : ℚ) / (z : ℚ) ^ 2
        ≤ ∑ z ∈ S \ B, σ * (1 / (z : ℚ)) := Finset.sum_le_sum hterm
      _ = σ * ∑ z ∈ S \ B, (1 : ℚ) / (z : ℚ) := by rw [Finset.mul_sum]
      _ ≤ σ * σ := mul_le_mul_of_nonneg_left hσ hσ0
      _ = σ ^ 2 := by ring
  exact prod_bound_by_sum (S \ B) (fun z => (1 : ℚ) / (z : ℚ) ^ 2)
    (fun _ _ => by positivity) hsum2 (by nlinarith)

private theorem sum_inv_le_of_lower_bound {U : Finset ℕ} {C : ℕ} (hC : 0 < C)
    (hlo : ∀ z ∈ U, C * U.card ≤ z) :
    ∑ z ∈ U, (1 : ℚ) / (z : ℚ) ≤ 1 / (C : ℚ) := by
  by_cases hne : U.Nonempty
  · have hcard : (0 : ℚ) < U.card := by exact_mod_cast hne.card_pos
    have hCq : (0 : ℚ) < C := by exact_mod_cast hC
    calc ∑ z ∈ U, (1 : ℚ) / (z : ℚ)
        ≤ ∑ _z ∈ U, (1 : ℚ) / ((C : ℚ) * (U.card : ℚ)) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hle : (C : ℚ) * (U.card : ℚ) ≤ (z : ℚ) := by exact_mod_cast hlo z hz
            exact one_div_le_one_div_of_le (by positivity) hle
      _ = (U.card : ℚ) * ((1 : ℚ) / ((C : ℚ) * (U.card : ℚ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 / (C : ℚ) := by field_simp [hcard.ne', hCq.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

/- ### 3. Leaf reduction from `IsUnitaryPerfect` -/

private theorem leaf_product_bound {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3S : 3 ∉ S) (h5S : 5 ∉ S)
    (ha_odd : padicValNat 2 n % 2 = 1) (ha7 : 7 ≤ padicValNat 2 n) :
    ∃ L : Finset ℕ,
      (∀ q ∈ L, q.Prime ∧ 7 ≤ q ∧ q % 6 = 1 ∧ q % 5 ≠ 4 ∧ q ∉ S ∧
        (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S)) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) *
        (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) * (∏ q ∈ L, weight q) := by
  classical
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hS_eq : (n.primeFactors.erase 2).filter (fun r => r ∈ S) = S := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨_, hrS⟩; exact hrS
    · intro hrS
      obtain ⟨hrp, hr2, hr2d⟩ := (hS r).mp hrS
      exact ⟨⟨hr2, hrp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans hr2d, hn0⟩, hrS⟩
  have hs_simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hge1 : 1 ≤ n.factorization r :=
      (hrp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hr)
    have hlt2 : ¬ 2 ≤ n.factorization r := fun h2 =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have E := kernel_balance h h2dvd hs_simple
  rw [hS_eq] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S)
  let K := ∏ z ∈ S, z ^ n.factorization z
  let K' := ∏ z ∈ S, (1 + z ^ n.factorization z)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    have hzp := ((hS z).mp hz).1
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hz
  obtain ⟨S1, -, S2, S3, -, -, -, -⟩ := facts hP hK E
  have h3dvd2a : 3 ∣ 2 ^ n.factorization 2 + 1 := by
    have hodd : Odd (n.factorization 2) := Nat.odd_iff.mpr (by omega)
    simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hodd
  have hno3 : ∀ p ∈ P, ¬ 3 ∣ p + 1 := S3 3 Nat.prime_three (by omega) h3S h3dvd2a
  have h5notP : 5 ∉ P := fun h5P => hno3 5 h5P (by decide)
  have hno5 : ∀ p ∈ P, ¬ 5 ∣ p + 1 := fun p hp h5d =>
    h5notP (S1 5 (by norm_num) (by omega) h5S p hp h5d)
  let P' := P.erase 3
  have hP'prop : ∀ p ∈ P', p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S := by
    intro p hp
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    have hpP : p ∈ P := (Finset.mem_erase.mp hp).2
    have hpp := (hP p hpP).1
    have hp2 := (hP p hpP).2
    have hp5 : p ≠ 5 := fun h5 => h5notP (h5 ▸ hpP)
    have hnd3 : ¬ 3 ∣ p + 1 := hno3 p hpP
    have hnd5 : ¬ 5 ∣ p + 1 := hno5 p hpP
    have hpS : p ∉ S := (Finset.mem_filter.mp hpP).2
    have hmod2 : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp2
      · exact hodd
    have hmod3 : p % 3 = 1 := by
      have hnd3' : ¬ 3 ∣ p := fun h3d => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h3d).symm
      omega
    have hge7 : 7 ≤ p := by
      by_contra hlt
      have : p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num at hpp
    exact ⟨hpp, hge7, by omega, by omega, hpS⟩
  obtain ⟨g, hg⟩ := exists_child S
  have hgP' : ∀ p ∈ P', g p ≠ 1 → g p ∈ P' := fun p hp hne1 => by
    have hgc := (hg p).2.2.1 hne1
    have hgpP : g p ∈ P := S1 (g p) hgc.1 hgc.2.1 hgc.2.2 p (Finset.mem_of_mem_erase hp) (hg p).1
    have hne3 : g p ≠ 3 := fun h3 => hno3 p (Finset.mem_of_mem_erase hp) (h3 ▸ (hg p).1)
    exact Finset.mem_erase.mpr ⟨hne3, hgpP⟩
  have hpath := path_bound g weight P'.card P' rfl
    (fun p hp => (hP'prop p hp).1.pos)
    (fun p hp hgmem => by
      have hne1 : g p ≠ 1 := fun h1 => Nat.not_prime_one (h1 ▸ (hP'prop _ hgmem).1)
      have hgc := (hg p).2.2.1 hne1
      have h2le := two_mul_le hgc.1 hgc.2.1 (hP'prop p hp).1 (by have := (hP'prop p hp).2.1; omega) (hg p).1
      have := hgc.1.two_le
      omega)
    (fun p hp p' hp' hgmem heq => by
      have hne1 : g p ≠ 1 := fun h1 => Nat.not_prime_one (h1 ▸ (hP'prop _ hgmem).1)
      have hgc := (hg p).2.2.1 hne1
      exact S2 (g p) hgc.1 hgc.2.1 hgc.2.2 p (Finset.mem_of_mem_erase hp)
        p' (Finset.mem_of_mem_erase hp') (hg p).1 (heq ▸ (hg p').1))
    (fun p hp => by
      obtain ⟨hpp, h7, h6, h5, _⟩ := hP'prop p hp
      exact (weight_bounds (eligible_of_prime hpp h7 h6 h5)).1)
    (fun p hp hgmem => by
      obtain ⟨hpp, h7, h6, h5, _⟩ := hP'prop p hp
      obtain ⟨hgp, hg7, hg6, hg5, _⟩ := hP'prop (g p) hgmem
      exact weight_step hgp hg7 hg6 hg5 hpp h7 h6 h5 (hg p).1)
  let L := P'.filter (fun q => g q ∉ P')
  refine ⟨L, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqP', hgn⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, h7, h6, h5, hqS⟩ := hP'prop q hqP'
    refine ⟨hqp, h7, h6, h5, hqS, ?_⟩
    by_cases h1 : g q = 1
    · exact (hg q).2.1 h1
    · exact absurd (hgP' q hqP' h1) hgn
  · have hKpos : (0 : ℚ) < K := by
      dsimp only [K]
      exact_mod_cast Finset.prod_pos fun z hz => pow_pos ((hS z).mp hz).1.pos _
    have hPpos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
    have hEq : (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / (K : ℚ)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
      have hcast : ((2 : ℚ) ^ n.factorization 2 + 1) * (K' : ℚ) * ∏ p ∈ P, ((p : ℚ) + 1) =
          2 ^ (n.factorization 2 + 1) * (K : ℚ) * ∏ p ∈ P, (p : ℚ) := by
        have hq := congrArg (Nat.cast : ℕ → ℚ) E
        dsimp only [K', K, P]
        push_cast at hq ⊢
        exact hq
      have eP : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp0 : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
        field_simp [hp0.ne']
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ n.factorization 2 := by positivity
      rw [eP]
      field_simp [h2pos.ne', hKpos.ne', hPpos.ne']
      rw [pow_succ] at hcast
      linarith
    have h2le : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 + 1 / (2 : ℚ) ^ 7 := by
      have hpow : (2 : ℚ) ^ 7 ≤ (2 : ℚ) ^ n.factorization 2 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have := one_div_le_one_div_of_le (by positivity) hpow
      linarith
    have hKle : (K' : ℚ) / (K : ℚ) ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) := by
      dsimp only [K', K]
      push_cast
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_le_prod (fun z hz => by positivity) fun z hz => ?_
      have hzp := ((hS z).mp hz).1
      have hge2 : 2 ≤ n.factorization z :=
        (hzp.pow_dvd_iff_le_factorization hn0).mp ((hS z).mp hz).2.2
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 hge2
      have hpowpos : (0 : ℚ) < (z : ℚ) ^ n.factorization z := by positivity
      rw [add_div, div_self hpowpos.ne']
      have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (z : ℚ) ^ 2) hpow
      linarith
    have hPle : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ (4 / 3 : ℚ) * ∏ p ∈ P', (1 + 1 / (p : ℚ)) := by
      by_cases h3P : 3 ∈ P
      · rw [← Finset.mul_prod_erase P (fun p => 1 + 1 / (p : ℚ)) h3P]
        norm_num
        exact le_rfl
      · have hPeq : P' = P := Finset.erase_eq_of_notMem h3P
        rw [hPeq]
        have hnn : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
        linarith
    have hP'nn : 0 ≤ ∏ p ∈ P', (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
    have hPnn : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
    have hKnn : 0 ≤ (K' : ℚ) / (K : ℚ) := div_nonneg (Nat.cast_nonneg _) hKpos.le
    calc (2 : ℚ)
        = (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / (K : ℚ)) *
            ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ (1 + 1 / (2 : ℚ) ^ 7) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) *
            ((4 / 3 : ℚ) * ∏ q ∈ L, weight q) := by
          have h12 : (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / (K : ℚ)) ≤
              (1 + 1 / (2 : ℚ) ^ 7) * ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) :=
            mul_le_mul h2le hKle hKnn (by positivity)
          have h34 : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ (4 / 3 : ℚ) * ∏ q ∈ L, weight q :=
            hPle.trans (mul_le_mul_of_nonneg_left hpath (by norm_num))
          exact mul_le_mul h12 h34 hPnn (by positivity)
      _ = (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) *
            (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) * (∏ q ∈ L, weight q) := by ring

/- ### 4. Universal `U`-tail leaf bound via `t = (v - 1) / 2` -/

private theorem factor_split {q : ℕ} {S B : Finset ℕ}
    (hBS : B ⊆ S) (h2S : 2 ∉ S)
    (hsupp : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S) :
    q + 1 = 2 ^ (q + 1).factorization 2 *
      (∏ b ∈ B, b ^ (q + 1).factorization b) *
      (∏ z ∈ S \ B, z ^ (q + 1).factorization z) := by
  have hsub : (q + 1).primeFactors ⊆ insert 2 S := by
    intro r hr
    rw [Finset.mem_insert]
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    · exact Or.inr (hsupp r (Nat.prime_of_mem_primeFactors hr) hr2 (Nat.dvd_of_mem_primeFactors hr))
  have hprod_eq : ∏ r ∈ insert 2 S, r ^ (q + 1).factorization r = q + 1 := by
    rw [← Finset.prod_subset hsub]
    · exact Nat.prod_factorization_pow_eq_self (by omega)
    · intro r _ hrnot
      have h0 : (q + 1).factorization r = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hrnot
      rw [h0, pow_zero]
  rw [Finset.prod_insert h2S, ← Finset.union_sdiff_of_subset hBS,
    Finset.prod_union disjoint_sdiff] at hprod_eq
  linarith [hprod_eq]

private theorem two_val_mod3 {v m : ℕ} (hv : 1 ≤ v) (_hm : m % 3 = 1 ∨ m % 3 = 2)
    (hmod : (2 ^ v * m) % 3 = 2) :
    (m % 3 = 1 → v = 2 * ((v - 1) / 2) + 1) ∧
    (m % 3 = 2 → v = 2 * ((v - 1) / 2) + 2) := by
  have hpow : ∀ k : ℕ, (2 ^ k) % 3 = if k % 2 = 0 then 1 else 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      split_ifs <;> omega
  rw [Nat.mul_mod, hpow v] at hmod
  constructor
  · intro h1; rw [h1] at hmod; split_ifs at hmod <;> omega
  · intro h2; rw [h2] at hmod; split_ifs at hmod <;> omega

set_option maxHeartbeats 600000 in
private theorem tail_leaves_bound {S B L : Finset ℕ} {σ : ℚ}
    (hBS : B ⊆ S) (hSprime : ∀ z ∈ S, z.Prime ∧ z ≠ 2) (h3S : 3 ∉ S)
    (hL : ∀ q ∈ L, q.Prime ∧ 7 ≤ q ∧ q % 6 = 1 ∧ q % 5 ≠ 4 ∧ q ∉ S ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S))
    (hσ : ∑ z ∈ S \ B, (1 : ℚ) / (z : ℚ) ≤ σ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 4)
    (hδ1 : (4 / 3 : ℚ) * (∏ b ∈ B, ((b : ℚ) / ((b : ℚ) - 1))) * σ / (1 - σ) ^ 2 < 1) :
    ∏ q ∈ L.filter (fun q => ∃ z ∈ S \ B, z ∣ q + 1), weight q ≤
      1 / (1 - (4 / 3 : ℚ) * (∏ b ∈ B, ((b : ℚ) / ((b : ℚ) - 1))) * σ / (1 - σ) ^ 2) := by
  classical
  let U := S \ B
  let LU := L.filter (fun q => ∃ z ∈ U, z ∣ q + 1)
  have h2S : 2 ∉ S := fun h2 => (hSprime 2 h2).2 rfl
  have hS2 : ∀ z ∈ S, 2 ≤ z := fun z hz => (hSprime z hz).1.two_le
  let M : ℕ := 1 + LU.sup (fun q => q + 1)
  have hMpos : 0 < M := by omega
  let zeroU : ↥U → Fin M := fun _ => ⟨0, hMpos⟩
  have hv_lt : ∀ q ∈ LU, (q + 1).factorization 2 < M := fun q hq => by
    have hlt := Nat.lt_pow_self (a := 2) (by decide : 1 < 2) (n := (q + 1).factorization 2)
    have hd : 2 ^ (q + 1).factorization 2 ≤ q + 1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ 2)
    have hsup : q + 1 ≤ LU.sup (fun r => r + 1) := Finset.le_sup (f := fun r => r + 1) hq
    omega
  have hfac_lt : ∀ q ∈ LU, ∀ z ∈ S, (q + 1).factorization z < M := fun q hq z hz => by
    have hz1 : 1 < z := (hSprime z hz).1.one_lt
    have hlt := Nat.lt_pow_self hz1 (n := (q + 1).factorization z)
    have hd : z ^ (q + 1).factorization z ≤ q + 1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ z)
    have hsup : q + 1 ≤ LU.sup (fun r => r + 1) := Finset.le_sup (f := fun r => r + 1) hq
    omega
  let Φ (q : ℕ) : Fin M × (↥B → Fin M) × (↥U → Fin M) :=
    if hq : q ∈ LU then
      (⟨((q + 1).factorization 2 - 1) / 2, by have := hv_lt q hq; omega⟩,
       fun b => ⟨(q + 1).factorization b.1, hfac_lt q hq b.1 (hBS b.2)⟩,
       fun z => ⟨(q + 1).factorization z.1, hfac_lt q hq z.1 (Finset.mem_sdiff.mp z.2).1⟩)
    else (⟨0, hMpos⟩, fun _ => ⟨0, hMpos⟩, zeroU)
  let dom : Finset (Fin M × (↥B → Fin M) × (↥U → Fin M)) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ.erase zeroU))
  have hΦ_mem : ∀ q ∈ LU, Φ q ∈ dom := fun q hq => by
    simp only [dom, Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and]
    dsimp only [Φ]
    rw [dif_pos hq]
    obtain ⟨_, z, hzU, hzdvd⟩ := Finset.mem_filter.mp hq
    have hzp := (hSprime z (Finset.mem_sdiff.mp hzU).1).1
    have hpos : 1 ≤ (q + 1).factorization z := (hzp.dvd_iff_one_le_factorization (by omega)).mp hzdvd
    refine ⟨?_, trivial⟩
    intro heq
    have h0 := congrArg (fun f => (f ⟨z, hzU⟩).val) heq
    dsimp only [zeroU] at h0
    omega
  have hΦ_inj : Set.InjOn Φ (LU : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁' : q₁ ∈ LU := hq₁
    have hq₂' : q₂ ∈ LU := hq₂
    dsimp only [Φ] at heq
    rw [dif_pos hq₁', dif_pos hq₂'] at heq
    have ht_eq : ((q₁ + 1).factorization 2 - 1) / 2 = ((q₂ + 1).factorization 2 - 1) / 2 :=
      congrArg (fun x => x.1.val) heq
    have hfB : ∀ b ∈ B, (q₁ + 1).factorization b = (q₂ + 1).factorization b := fun b hb =>
      congrArg (fun x => (x.2.1 ⟨b, hb⟩).val) heq
    have hfU : ∀ z ∈ U, (q₁ + 1).factorization z = (q₂ + 1).factorization z := fun z hz =>
      congrArg (fun x => (x.2.2 ⟨z, hz⟩).val) heq
    have hs₁ := factor_split hBS h2S (hL q₁ (Finset.mem_filter.mp hq₁').1).2.2.2.2.2
    have hs₂ := factor_split hBS h2S (hL q₂ (Finset.mem_filter.mp hq₂').1).2.2.2.2.2
    have hm_eq : (∏ b ∈ B, b ^ (q₁ + 1).factorization b) * (∏ z ∈ U, z ^ (q₁ + 1).factorization z) =
        (∏ b ∈ B, b ^ (q₂ + 1).factorization b) * (∏ z ∈ U, z ^ (q₂ + 1).factorization z) := by
      congr 1
      · exact Finset.prod_congr rfl fun b hb => by rw [hfB b hb]
      · exact Finset.prod_congr rfl fun z hz => by rw [hfU z hz]
    set m := (∏ b ∈ B, b ^ (q₁ + 1).factorization b) * (∏ z ∈ U, z ^ (q₁ + 1).factorization z)
    have hnd3 : ¬ 3 ∣ m := by
      intro h3m
      have hmS : m = ∏ z ∈ S, z ^ (q₁ + 1).factorization z := by
        dsimp only [m, U]; rw [← Finset.prod_union disjoint_sdiff, Finset.union_sdiff_of_subset hBS]
      rw [hmS] at h3m
      obtain ⟨z, hzS, h3z⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3m
      have hzp := (hSprime z hzS).1
      rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three hzp).mp (Nat.prime_three.dvd_of_dvd_pow h3z)] at h3S
      exact h3S hzS
    have hm3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hv₁ : 1 ≤ (q₁ + 1).factorization 2 := by
      have h6 := (hL q₁ (Finset.mem_filter.mp hq₁').1).2.2.1
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    have hv₂ : 1 ≤ (q₂ + 1).factorization 2 := by
      have h6 := (hL q₂ (Finset.mem_filter.mp hq₂').1).2.2.1
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    have hmod₁ : (2 ^ (q₁ + 1).factorization 2 * m) % 3 = 2 := by
      have heq1 : 2 ^ (q₁ + 1).factorization 2 * m = q₁ + 1 := by
        dsimp only [m]; rw [← mul_assoc]; exact hs₁.symm
      rw [heq1]; have := (hL q₁ (Finset.mem_filter.mp hq₁').1).2.2.1; omega
    have hmod₂ : (2 ^ (q₂ + 1).factorization 2 * m) % 3 = 2 := by
      have heq2 : 2 ^ (q₂ + 1).factorization 2 * m = q₂ + 1 := by
        rw [hm_eq, ← mul_assoc]; exact hs₂.symm
      rw [heq2]; have := (hL q₂ (Finset.mem_filter.mp hq₂').1).2.2.1; omega
    have hv_eq : (q₁ + 1).factorization 2 = (q₂ + 1).factorization 2 := by
      obtain ⟨a₁, b₁⟩ := two_val_mod3 hv₁ hm3 hmod₁
      obtain ⟨a₂, b₂⟩ := two_val_mod3 hv₂ hm3 hmod₂
      rcases hm3 with h1 | h2
      · rw [a₁ h1, a₂ h1, ht_eq]
      · rw [b₁ h2, b₂ h2, ht_eq]
    have hq_eq : q₁ + 1 = q₂ + 1 := by
      calc q₁ + 1 = 2 ^ (q₁ + 1).factorization 2 * m := by
              dsimp only [m]; rw [← mul_assoc]; exact hs₁
        _ = 2 ^ (q₂ + 1).factorization 2 * m := by rw [hv_eq]
        _ = q₂ + 1 := by rw [hm_eq, ← mul_assoc]; exact hs₂.symm
    omega
  let term (y : Fin M × (↥B → Fin M) × (↥U → Fin M)) : ℚ :=
    ((1 / 2 : ℚ) * (1 / 4 : ℚ) ^ (y.1 : ℕ)) *
      (∏ b : ↥B, ((1 : ℚ) / (b.1 : ℚ)) ^ (y.2.1 b : ℕ)) *
      (∏ z : ↥U, ((1 : ℚ) / (z.1 : ℚ)) ^ (y.2.2 z : ℕ))
  have hinv_le : ∀ q ∈ LU, (1 : ℚ) / ((q : ℚ) + 1) ≤ term (Φ q) := fun q hq => by
    have hs := factor_split hBS h2S (hL q (Finset.mem_filter.mp hq).1).2.2.2.2.2
    have h6 := (hL q (Finset.mem_filter.mp hq).1).2.2.1
    have hv1 : 1 ≤ (q + 1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    have hv_ge : 2 * (((q + 1).factorization 2 - 1) / 2) + 1 ≤ (q + 1).factorization 2 := by omega
    have h2pow : (2 : ℚ) * (4 : ℚ) ^ (((q + 1).factorization 2 - 1) / 2) ≤
        (2 : ℚ) ^ (q + 1).factorization 2 := by
      calc (2 : ℚ) * (4 : ℚ) ^ (((q + 1).factorization 2 - 1) / 2)
          = (2 : ℚ) ^ (2 * (((q + 1).factorization 2 - 1) / 2) + 1) := by
              rw [pow_succ', pow_mul]; norm_num
        _ ≤ (2 : ℚ) ^ (q + 1).factorization 2 := pow_le_pow_right₀ (by norm_num) hv_ge
    have h2inv : (1 : ℚ) / (2 : ℚ) ^ (q + 1).factorization 2 ≤
        (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ (((q + 1).factorization 2 - 1) / 2) := by
      have h := one_div_le_one_div_of_le (by positivity) h2pow
      simpa [one_div, mul_inv, inv_pow, mul_comm] using h
    have hqcast : ((q : ℚ) + 1) = (2 : ℚ) ^ (q + 1).factorization 2 *
        (∏ b ∈ B, (b : ℚ) ^ (q + 1).factorization b) *
        (∏ z ∈ U, (z : ℚ) ^ (q + 1).factorization z) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) hs
      push_cast at h
      exact h
    dsimp only [term, Φ]
    rw [dif_pos hq]
    rw [Finset.prod_coe_sort B (fun b => ((1 : ℚ) / (b : ℚ)) ^ (q + 1).factorization b),
      Finset.prod_coe_sort U (fun z => ((1 : ℚ) / (z : ℚ)) ^ (q + 1).factorization z)]
    rw [hqcast]
    simp only [one_div, mul_inv, ← Finset.prod_inv_distrib, inv_pow]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity))
      (Finset.prod_nonneg fun _ _ => by positivity)
    simpa [one_div] using h2inv
  have hsum_LU : ∑ q ∈ LU, (1 : ℚ) / ((q : ℚ) + 1) ≤
      (2 / 3 : ℚ) * (∏ b ∈ B, ((b : ℚ) / ((b : ℚ) - 1))) * (σ / (1 - σ)) := by
    have h1 : ∑ q ∈ LU, (1 : ℚ) / ((q : ℚ) + 1) ≤ ∑ y ∈ dom, term y := by
      calc ∑ q ∈ LU, (1 : ℚ) / ((q : ℚ) + 1)
          ≤ ∑ q ∈ LU, term (Φ q) := Finset.sum_le_sum hinv_le
        _ = ∑ y ∈ LU.image Φ, term y := (Finset.sum_image hΦ_inj).symm
        _ ≤ ∑ y ∈ dom, term y :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hΦ_mem) (fun _ _ _ => by dsimp only [term]; positivity)
    have hdom_fact : ∑ y ∈ dom, term y =
        (∑ t : Fin M, (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ (t : ℕ)) *
        (∑ fB : ↥B → Fin M, ∏ b : ↥B, ((1 : ℚ) / (b.1 : ℚ)) ^ (fB b : ℕ)) *
        (∑ fU ∈ (Finset.univ : Finset (↥U → Fin M)).erase zeroU,
          ∏ z : ↥U, ((1 : ℚ) / (z.1 : ℚ)) ^ (fU z : ℕ)) := by
      dsimp only [dom, term]
      rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_product]
      have h1t : (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ (t : ℕ) *
            ∑ fB : ↥B → Fin M, ∏ b : ↥B, ((1 : ℚ) / (b.1 : ℚ)) ^ (fB b : ℕ) =
          ∑ fB : ↥B → Fin M, (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ (t : ℕ) *
            ∏ b : ↥B, ((1 : ℚ) / (b.1 : ℚ)) ^ (fB b : ℕ) :=
        Finset.mul_sum _ _ _
      rw [h1t, Finset.sum_mul]
      refine Finset.sum_congr rfl fun fB _ => ?_
      rw [Finset.mul_sum]
    have hf1 : ∑ t : Fin M, (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ (t : ℕ) ≤ 2 / 3 := by
      rw [← Finset.mul_sum]
      have hg := geometric_sum_fin (x := (1 / 4 : ℚ)) (by norm_num) (by norm_num) M
      linarith
    have hf2 : ∑ fB : ↥B → Fin M, ∏ b : ↥B, ((1 : ℚ) / (b.1 : ℚ)) ^ (fB b : ℕ) ≤
        ∏ b ∈ B, ((b : ℚ) / ((b : ℚ) - 1)) := by
      have hps := (Fintype.prod_sum (fun (b : ↥B) (j : Fin M) => ((1 : ℚ) / (b.1 : ℚ)) ^ (j : ℕ))).symm
      rw [hps, Finset.prod_coe_sort B (fun b => ∑ j : Fin M, ((1 : ℚ) / (b : ℚ)) ^ (j : ℕ))]
      refine Finset.prod_le_prod (fun b _ => Finset.sum_nonneg fun _ _ => by positivity) fun b hb => ?_
      have hb2 : (2 : ℚ) ≤ b := by exact_mod_cast hS2 b (hBS hb)
      have hlt1 : (1 : ℚ) / (b : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hg := geometric_sum_fin (x := (1 : ℚ) / (b : ℚ)) (by positivity) hlt1 M
      have heq : (1 : ℚ) / (1 - 1 / (b : ℚ)) = (b : ℚ) / ((b : ℚ) - 1) := by
        field_simp [(by linarith : (b : ℚ) ≠ 0), (by linarith : (b : ℚ) - 1 ≠ 0)]
      rwa [heq] at hg
    have hf3 : ∑ fU ∈ (Finset.univ : Finset (↥U → Fin M)).erase zeroU,
          ∏ z : ↥U, ((1 : ℚ) / (z.1 : ℚ)) ^ (fU z : ℕ) ≤ σ / (1 - σ) := by
      have hzero : ∏ z : ↥U, ((1 : ℚ) / (z.1 : ℚ)) ^ (zeroU z : ℕ) = 1 := by
        simp [zeroU]
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (↥U → Fin M))
        (fun fU => ∏ z : ↥U, ((1 : ℚ) / (z.1 : ℚ)) ^ (fU z : ℕ)) (Finset.mem_univ zeroU)
      rw [hzero] at hadd
      have htot : ∑ fU : ↥U → Fin M, ∏ z : ↥U, ((1 : ℚ) / (z.1 : ℚ)) ^ (fU z : ℕ) ≤
          1 / (1 - σ) := by
        have hps := (Fintype.prod_sum (fun (z : ↥U) (j : Fin M) => ((1 : ℚ) / (z.1 : ℚ)) ^ (j : ℕ))).symm
        rw [hps, Finset.prod_coe_sort U (fun z => ∑ j : Fin M, ((1 : ℚ) / (z : ℚ)) ^ (j : ℕ))]
        refine (Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          fun z hz => ?_).trans (prod_ratio_le_of_sum_inv (fun z hz => hS2 z (Finset.mem_sdiff.mp hz).1) hσ (by linarith))
        have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hS2 z (Finset.mem_sdiff.mp hz).1
        have hlt1 : (1 : ℚ) / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have hg := geometric_sum_fin (x := (1 : ℚ) / (z : ℚ)) (by positivity) hlt1 M
        have heq : (1 : ℚ) / (1 - 1 / (z : ℚ)) = (z : ℚ) / ((z : ℚ) - 1) := by
          field_simp [(by linarith : (z : ℚ) ≠ 0), (by linarith : (z : ℚ) - 1 ≠ 0)]
        rwa [heq] at hg
      have hsub : (1 : ℚ) / (1 - σ) - 1 = σ / (1 - σ) := by
        field_simp [(by linarith : (1 : ℚ) - σ ≠ 0)]; ring
      linarith
    have hnn1 : 0 ≤ ∑ fB : ↥B → Fin M, ∏ b : ↥B, ((1 : ℚ) / (b.1 : ℚ)) ^ (fB b : ℕ) :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ ∑ fU ∈ (Finset.univ : Finset (↥U → Fin M)).erase zeroU,
        ∏ z : ↥U, ((1 : ℚ) / (z.1 : ℚ)) ^ (fU z : ℕ) :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
    have hBnn : 0 ≤ ∏ b ∈ B, ((b : ℚ) / ((b : ℚ) - 1)) := Finset.prod_nonneg fun b hb => by
      have hb2 : (2 : ℚ) ≤ b := by exact_mod_cast hS2 b (hBS hb)
      exact div_nonneg (by linarith) (by linarith)
    rw [hdom_fact] at h1
    exact h1.trans (mul_le_mul (mul_le_mul hf1 hf2 hnn1 (by norm_num)) hf3 hnn2 (mul_nonneg (by norm_num) hBnn))
  have hLU_w : ∀ q ∈ LU, weight q ≤ 1 + (2 / (1 - σ)) * ((1 : ℚ) / ((q : ℚ) + 1)) := fun q hq => by
    obtain ⟨hqL, z, hzU, hzdvd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q hqL
    have hzpos : (0 : ℚ) < z := by exact_mod_cast (hSprime z (Finset.mem_sdiff.mp hzU).1).1.pos
    have hzinv : (1 : ℚ) / (z : ℚ) ≤ σ :=
      (Finset.single_le_sum (f := fun (w : ℕ) => (1 : ℚ) / (w : ℚ))
        (fun _ _ => by positivity) hzU).trans hσ
    have h2z : 2 * z ≤ q + 1 :=
      two_mul_le (hSprime z (Finset.mem_sdiff.mp hzU).1).1 (hSprime z (Finset.mem_sdiff.mp hzU).1).2
        hqp (by omega) hzdvd
    have hq_lo : 2 ≤ σ * ((q : ℚ) + 1) := by
      have h1 : 1 ≤ σ * (z : ℚ) := (div_le_iff₀ hzpos).mp hzinv
      have h2zq : (2 : ℚ) * (z : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast h2z
      nlinarith
    have hq7 : (7 : ℚ) ≤ q := by exact_mod_cast h7
    calc weight q
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (weight_bounds (eligible_of_prime hqp h7 h6 h5)).2
      _ ≤ 1 + (2 / (1 - σ)) * ((1 : ℚ) / ((q : ℚ) + 1)) := by
          have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
          have hq2 : (0 : ℚ) < (q : ℚ) + 1 := by linarith
          have hs1 : (0 : ℚ) < 1 - σ := by linarith
          have hrhs : 1 + (2 / (1 - σ)) * ((1 : ℚ) / ((q : ℚ) + 1)) =
              ((1 - σ) * ((q : ℚ) + 1) + 2) / ((1 - σ) * ((q : ℚ) + 1)) := by
            field_simp [hs1.ne', hq2.ne']
          rw [hrhs, div_le_div_iff₀ hq1 (mul_pos hs1 hq2)]
          nlinarith
  calc ∏ q ∈ LU, weight q
      ≤ ∏ q ∈ LU, (1 + (2 / (1 - σ)) * ((1 : ℚ) / ((q : ℚ) + 1))) :=
        Finset.prod_le_prod
          (fun q hq => by
            obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q (Finset.mem_filter.mp hq).1
            exact weight_nonneg (eligible_of_prime hqp h7 h6 h5))
          hLU_w
    _ ≤ 1 / (1 - (4 / 3 : ℚ) * (∏ b ∈ B, ((b : ℚ) / ((b : ℚ) - 1))) * σ / (1 - σ) ^ 2) := by
        refine prod_bound_by_sum LU (fun q => (2 / (1 - σ)) * ((1 : ℚ) / ((q : ℚ) + 1)))
          (fun _ _ => mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by positivity)) ?_ hδ1
        rw [← Finset.mul_sum]
        calc (2 / (1 - σ)) * ∑ q ∈ LU, (1 : ℚ) / ((q : ℚ) + 1)
            ≤ (2 / (1 - σ)) * ((2 / 3 : ℚ) * (∏ b ∈ B, ((b : ℚ) / ((b : ℚ) - 1))) * (σ / (1 - σ))) :=
              mul_le_mul_of_nonneg_left hsum_LU (div_nonneg (by norm_num) (by linarith))
          _ = (4 / 3 : ℚ) * (∏ b ∈ B, ((b : ℚ) / ((b : ℚ) - 1))) * σ / (1 - σ) ^ 2 := by
              field_simp [(by linarith : (1 : ℚ) - σ ≠ 0)]; ring

/- ### 5. Unified box bounds for `|B| = 0, 1, 2` -/

private theorem weight_le_tail21 {q : ℕ} (el : eligible q = true) (hlo : 41 ≤ q) :
    weight q ≤ 1 + (21 / 10 : ℚ) * ((1 : ℚ) / ((q : ℚ) + 1)) := by
  have hq : (41 : ℚ) ≤ q := by exact_mod_cast hlo
  calc weight q
      ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (weight_bounds el).2
    _ ≤ 1 + (21 / 10 : ℚ) * ((1 : ℚ) / ((q : ℚ) + 1)) := by
        have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
        have hq2 : (0 : ℚ) < (q : ℚ) + 1 := by linarith
        have hrhs : 1 + (21 / 10 : ℚ) * ((1 : ℚ) / ((q : ℚ) + 1)) =
            (10 * ((q : ℚ) + 1) + 21) / (10 * ((q : ℚ) + 1)) := by
          field_simp [hq2.ne']
        rw [hrhs, div_le_div_iff₀ hq1 (by positivity)]
        nlinarith

private theorem mul_one_div_one_div (A B C D : ℚ) :
    A * (B * (1 / C) * (1 / D)) = A * B / (C * D) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

-- Case 0: B = ∅
def cap0 (i : ℕ) : ℚ :=
  let c := 2 ^ (i + 1) - 1
  if eligible c = true then weight c else 1

def bound0 (σ : ℚ) : ℚ :=
  let prod := ∏ i ∈ Finset.range 10, cap0 i
  let tm := (21 / 10 : ℚ) * (1 / (2 : ℚ) ^ 10)
  let δ := (4 / 3 : ℚ) * σ / (1 - σ) ^ 2
  (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * (1 / (1 - σ ^ 2)) * prod / ((1 - tm) * (1 - δ))

private theorem exclude0 {n : ℕ} {S : Finset ℕ} {σ : ℚ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3S : 3 ∉ S) (h5S : 5 ∉ S)
    (ha_odd : padicValNat 2 n % 2 = 1) (ha7 : 7 ≤ padicValNat 2 n)
    (hσ : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ σ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 4)
    (hδ1 : (4 / 3 : ℚ) * σ / (1 - σ) ^ 2 < 1)
    (hcert : bound0 σ < 2) : False := by
  classical
  have hSprime : ∀ z ∈ S, z.Prime ∧ z ≠ 2 := fun z hz => ⟨((hS z).mp hz).1, ((hS z).mp hz).2.1⟩
  have h2S : 2 ∉ S := fun h2 => (hSprime 2 h2).2 rfl
  obtain ⟨L, hL, hineq⟩ := leaf_product_bound h hS h3S h5S ha_odd ha7
  have hK := tail_K_bound (B := ∅) (Finset.empty_subset S) (fun z hz => (hSprime z hz).1.two_le)
    (by simpa using hσ) hσ0.le (by linarith)
  simp only [Finset.prod_empty, one_mul] at hK
  have hLU := tail_leaves_bound (B := ∅) (Finset.empty_subset S) hSprime h3S hL
    (by simpa using hσ) hσ0 hσ1 (by simpa using hδ1)
  simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty] at hLU
  let LB := L.filter (fun q => ¬ ∃ z ∈ S, z ∣ q + 1)
  let LU := L.filter (fun q => ∃ z ∈ S, z ∣ q + 1)
  have hLB_pow : ∀ q ∈ LB, ∃ i : ℕ, q + 1 = 2 ^ (i + 1) := fun q hq => by
    obtain ⟨hqL, hnoS⟩ := Finset.mem_filter.mp hq
    have hs := factor_split (B := ∅) (Finset.empty_subset S) h2S (hL q hqL).2.2.2.2.2
    simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty] at hs
    have hprod1 : ∏ z ∈ S, z ^ (q + 1).factorization z = 1 := Finset.prod_eq_one fun z hz => by
      have hnd : ¬ z ∣ q + 1 := fun hd => hnoS ⟨z, hz, hd⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
    rw [hprod1, mul_one] at hs
    have h6 := (hL q hqL).2.2.1
    have hv1 : 1 ≤ (q + 1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    exact ⟨(q + 1).factorization 2 - 1, by rw [Nat.sub_add_cancel hv1]; exact hs⟩
  let g (q : ℕ) : ℕ := (q + 1).factorization 2 - 1
  have hg_eq : ∀ q ∈ LB, q + 1 = 2 ^ (g q + 1) := fun q hq => by
    obtain ⟨i, hi⟩ := hLB_pow q hq
    have hv : (q + 1).factorization 2 = i + 1 := by
      rw [hi, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    dsimp only [g]; rw [hv]; simpa using hi
  let Lin := LB.filter (fun q => g q < 10)
  let Lout := LB.filter (fun q => ¬ g q < 10)
  have hin : ∏ q ∈ Lin, weight q ≤ ∏ i ∈ Finset.range 10, cap0 i := by
    have hinj : Set.InjOn g (Lin : Set ℕ) := fun q₁ h₁ q₂ h₂ he => by
      have e₁ := hg_eq q₁ (Finset.mem_filter.mp h₁).1
      have e₂ := hg_eq q₂ (Finset.mem_filter.mp h₂).1
      rw [he] at e₁; omega
    calc ∏ q ∈ Lin, weight q
        = ∏ q ∈ Lin, cap0 (g q) := Finset.prod_congr rfl fun q hq => by
            have hqLB := (Finset.mem_filter.mp hq).1
            obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q (Finset.mem_filter.mp hqLB).1
            have ec : 2 ^ (g q + 1) - 1 = q := by have := hg_eq q hqLB; omega
            dsimp only [cap0]; rw [ec, if_pos (eligible_of_prime hqp h7 h6 h5)]
      _ = ∏ i ∈ Lin.image g, cap0 i := (Finset.prod_image hinj).symm
      _ ≤ ∏ i ∈ Finset.range 10, cap0 i :=
          Finset.prod_le_prod_of_subset_of_one_le
            (Finset.image_subset_iff.mpr fun q hq => Finset.mem_range.mpr (Finset.mem_filter.mp hq).2)
            (fun i _ => by dsimp only [cap0]; split_ifs with h <;> [exact weight_nonneg h; norm_num])
            (fun i _ _ => by dsimp only [cap0]; split_ifs with h <;> [exact one_le_weight h; exact le_rfl])
  have hout : ∏ q ∈ Lout, weight q ≤ 1 / (1 - (21 / 10 : ℚ) * (1 / (2 : ℚ) ^ 10)) := by
    have hsum : ∑ q ∈ Lout, (1 : ℚ) / ((q : ℚ) + 1) ≤ 1 / (2 : ℚ) ^ 10 := by
      have hinj : Set.InjOn g (Lout : Set ℕ) := fun q₁ h₁ q₂ h₂ he => by
        have e₁ := hg_eq q₁ (Finset.mem_filter.mp h₁).1
        have e₂ := hg_eq q₂ (Finset.mem_filter.mp h₂).1
        rw [he] at e₁; omega
      have heq : ∑ q ∈ Lout, (1 : ℚ) / ((q : ℚ) + 1) =
          (1 / 2 : ℚ) * ∑ i ∈ Lout.image g, (1 / 2 : ℚ) ^ i := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have h := congrArg (Nat.cast : ℕ → ℚ) (hg_eq q (Finset.mem_filter.mp hq).1)
        push_cast at h; rw [h, pow_succ']; simp [one_div, inv_pow]; ring
      rw [heq]
      have hg10 := geometric_sum (x := (1 / 2 : ℚ)) (by norm_num) (by norm_num)
        (Lout.image g).card (Lout.image g) 10 rfl fun i hi => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
          have := (Finset.mem_filter.mp hq).2; omega
      calc (1 / 2 : ℚ) * ∑ i ∈ Lout.image g, (1 / 2 : ℚ) ^ i
          ≤ (1 / 2 : ℚ) * ((1 / 2 : ℚ) ^ 10 / (1 - 1 / 2)) := mul_le_mul_of_nonneg_left hg10 (by norm_num)
        _ = 1 / (2 : ℚ) ^ 10 := by norm_num
    calc ∏ q ∈ Lout, weight q
        ≤ ∏ q ∈ Lout, (1 + (21 / 10 : ℚ) * ((1 : ℚ) / ((q : ℚ) + 1))) :=
          Finset.prod_le_prod
            (fun q hq => by
              obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
              exact weight_nonneg (eligible_of_prime hqp h7 h6 h5))
            (fun q hq => by
              have hqLB := (Finset.mem_filter.mp hq).1
              obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q (Finset.mem_filter.mp hqLB).1
              have hg10 : 10 ≤ g q := by have := (Finset.mem_filter.mp hq).2; omega
              have hpow : 2 ^ 11 ≤ 2 ^ (g q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have hqlo : 41 ≤ q := by have := hg_eq q hqLB; omega
              exact weight_le_tail21 (eligible_of_prime hqp h7 h6 h5) hqlo)
      _ ≤ 1 / (1 - (21 / 10 : ℚ) * (1 / (2 : ℚ) ^ 10)) :=
          prod_bound_by_sum Lout (fun q => (21 / 10 : ℚ) * ((1 : ℚ) / ((q : ℚ) + 1)))
            (fun _ _ => by positivity)
            (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by norm_num))
            (by norm_num)
  have hLB : ∏ q ∈ LB, weight q ≤
      (∏ i ∈ Finset.range 10, cap0 i) * (1 / (1 - (21 / 10 : ℚ) * (1 / (2 : ℚ) ^ 10))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not LB (fun q => g q < 10) weight]
    exact mul_le_mul hin hout
      (Finset.prod_nonneg fun q hq => by
        obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact weight_nonneg (eligible_of_prime hqp h7 h6 h5))
      (Finset.prod_nonneg fun i _ => by dsimp only [cap0]; split_ifs with h <;> [exact weight_nonneg h; norm_num])
  have hLtot : ∏ q ∈ L, weight q ≤
      (∏ i ∈ Finset.range 10, cap0 i) * (1 / (1 - (21 / 10 : ℚ) * (1 / (2 : ℚ) ^ 10))) *
        (1 / (1 - (4 / 3 : ℚ) * σ / (1 - σ) ^ 2)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ z ∈ S, z ∣ q + 1) weight, mul_comm]
    exact mul_le_mul hLB hLU
      (Finset.prod_nonneg fun q hq => by
        obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q (Finset.mem_filter.mp hq).1
        exact weight_nonneg (eligible_of_prime hqp h7 h6 h5))
      (mul_nonneg
        (Finset.prod_nonneg fun i _ => by dsimp only [cap0]; split_ifs with h <;> [exact weight_nonneg h; norm_num])
        (by norm_num))
  have h2le : (2 : ℚ) ≤ bound0 σ := by
    dsimp only [bound0]
    have hnnL : 0 ≤ ∏ q ∈ L, weight q := Finset.prod_nonneg fun q hq => by
      obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q hq
      exact weight_nonneg (eligible_of_prime hqp h7 h6 h5)
    have hK' : (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) ≤
        (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * (1 / (1 - σ ^ 2)) :=
      mul_le_mul_of_nonneg_left hK (by norm_num)
    have h1 := mul_le_mul hK' hLtot hnnL
      (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (by nlinarith)))
    have h2 := hineq.trans h1
    have heq : (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * (1 / (1 - σ ^ 2)) *
        ((∏ i ∈ Finset.range 10, cap0 i) * (1 / (1 - (21 / 10 : ℚ) * (1 / (2 : ℚ) ^ 10))) *
          (1 / (1 - (4 / 3 : ℚ) * σ / (1 - σ) ^ 2))) =
        (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * (1 / (1 - σ ^ 2)) * (∏ i ∈ Finset.range 10, cap0 i) /
          ((1 - (21 / 10 : ℚ) * (1 / (2 : ℚ) ^ 10)) * (1 - (4 / 3 : ℚ) * σ / (1 - σ) ^ 2)) :=
      mul_one_div_one_div _ _ _ _
    linarith
  linarith

-- Case 1: B = {p}
def cap1 (p : ℕ) (t : ℕ × ℕ) : ℚ :=
  let c := 2 ^ (t.1 + 1) * p ^ t.2 - 1
  if eligible c = true ∧ c ≠ p then weight c else 1

def bound1 (p : ℕ) (σ : ℚ) : ℚ :=
  let prod := ∏ t ∈ Finset.range 10 ×ˢ Finset.range 4, cap1 p t
  let pb : ℚ := (p : ℚ) / ((p : ℚ) - 1)
  let tm := (21 / 10 : ℚ) * pb * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 4)
  let δ := (4 / 3 : ℚ) * pb * σ / (1 - σ) ^ 2
  (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * (1 + 1 / (p : ℚ) ^ 2) * (1 / (1 - σ ^ 2)) * prod /
    ((1 - tm) * (1 - δ))

private theorem double_sum_bound {x y : ℚ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (F : Finset (ℕ × ℕ)) {a b : ℕ}
    (lo : ∀ t ∈ F, a ≤ t.1 ∧ b ≤ t.2) :
    ∑ t ∈ F, x ^ t.1 * y ^ t.2 ≤ (x ^ a / (1 - x)) * (y ^ b / (1 - y)) := by
  let X := F.image Prod.fst
  let Y := F.image Prod.snd
  have hcov : F ⊆ X ×ˢ Y := fun t ht =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ ht⟩
  have hx := geometric_sum hx0 hx1 X.card X a rfl fun i hi => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi; exact (lo t ht).1
  have hy := geometric_sum hy0 hy1 Y.card Y b rfl fun j hj => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj; exact (lo t ht).2
  calc ∑ t ∈ F, x ^ t.1 * y ^ t.2
      ≤ ∑ t ∈ X ×ˢ Y, x ^ t.1 * y ^ t.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ = (∑ i ∈ X, x ^ i) * (∑ j ∈ Y, y ^ j) := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul hx hy (Finset.sum_nonneg fun _ _ => by positivity)
        (div_nonneg (pow_nonneg hx0 a) (by linarith))

private theorem exclude1 {n p : ℕ} {S : Finset ℕ} {σ : ℚ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (h3S : 3 ∉ S) (h5S : 5 ∉ S)
    (ha_odd : padicValNat 2 n % 2 = 1) (ha7 : 7 ≤ padicValNat 2 n)
    (hpS : p ∈ S) (hp7 : 7 ≤ p)
    (hσ : ∑ z ∈ S.erase p, (1 : ℚ) / (z : ℚ) ≤ σ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 4)
    (hδ1 : (4 / 3 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * σ / (1 - σ) ^ 2 < 1)
    (htm1 : (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 4) < 1)
    (hcert : bound1 p σ < 2) : False := by
  classical
  have hSprime : ∀ z ∈ S, z.Prime ∧ z ≠ 2 := fun z hz => ⟨((hS z).mp hz).1, ((hS z).mp hz).2.1⟩
  have h2S : 2 ∉ S := fun h2 => (hSprime 2 h2).2 rfl
  have hsub : ({p} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hpS
  have hsdiff : S \ {p} = S.erase p := by ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
  obtain ⟨L, hL, hineq⟩ := leaf_product_bound h hS h3S h5S ha_odd ha7
  have hK := tail_K_bound (B := {p}) hsub (fun z hz => (hSprime z hz).1.two_le)
    (by rwa [hsdiff]) hσ0.le (by linarith)
  simp only [Finset.prod_singleton] at hK
  have hLU := tail_leaves_bound (B := {p}) hsub hSprime h3S hL (by rwa [hsdiff]) hσ0 hσ1 (by simpa using hδ1)
  simp only [Finset.prod_singleton, hsdiff] at hLU
  let U := S.erase p
  let LB := L.filter (fun q => ¬ ∃ z ∈ U, z ∣ q + 1)
  let LU := L.filter (fun q => ∃ z ∈ U, z ∣ q + 1)
  let g (q : ℕ) : ℕ × ℕ := ((q + 1).factorization 2 - 1, (q + 1).factorization p)
  have hg_eq : ∀ q ∈ LB, q + 1 = 2 ^ ((g q).1 + 1) * p ^ (g q).2 := fun q hq => by
    obtain ⟨hqL, hnoU⟩ := Finset.mem_filter.mp hq
    have hs := factor_split (B := {p}) hsub h2S (hL q hqL).2.2.2.2.2
    rw [Finset.prod_singleton, hsdiff] at hs
    have hprod1 : ∏ z ∈ U, z ^ (q + 1).factorization z = 1 := Finset.prod_eq_one fun z hz => by
      have hnd : ¬ z ∣ q + 1 := fun hd => hnoU ⟨z, hz, hd⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
    rw [hprod1, mul_one] at hs
    have h6 := (hL q hqL).2.2.1
    have hv1 : 1 ≤ (q + 1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    dsimp only [g]; rw [Nat.sub_add_cancel hv1]; exact hs
  let box := Finset.range 10 ×ˢ Finset.range 4
  let Lin := LB.filter (fun q => g q ∈ box)
  let Lout := LB.filter (fun q => g q ∉ box)
  have hin : ∏ q ∈ Lin, weight q ≤ ∏ t ∈ box, cap1 p t := by
    have hinj : Set.InjOn g (Lin : Set ℕ) := fun q₁ h₁ q₂ h₂ he => by
      have e₁ := hg_eq q₁ (Finset.mem_filter.mp h₁).1
      have e₂ := hg_eq q₂ (Finset.mem_filter.mp h₂).1
      rw [he] at e₁; omega
    calc ∏ q ∈ Lin, weight q
        = ∏ q ∈ Lin, cap1 p (g q) := Finset.prod_congr rfl fun q hq => by
            have hqLB := (Finset.mem_filter.mp hq).1
            obtain ⟨hqp, h7, h6, h5, hqS, _⟩ := hL q (Finset.mem_filter.mp hqLB).1
            have ec : 2 ^ ((g q).1 + 1) * p ^ (g q).2 - 1 = q := by have := hg_eq q hqLB; omega
            have hne : q ≠ p := fun hqp' => hqS (hqp' ▸ hpS)
            dsimp only [cap1]; rw [ec, if_pos ⟨eligible_of_prime hqp h7 h6 h5, hne⟩]
      _ = ∏ t ∈ Lin.image g, cap1 p t := (Finset.prod_image hinj).symm
      _ ≤ ∏ t ∈ box, cap1 p t :=
          Finset.prod_le_prod_of_subset_of_one_le
            (Finset.image_subset_iff.mpr fun q hq => (Finset.mem_filter.mp hq).2)
            (fun t _ => by dsimp only [cap1]; split_ifs with h <;> [exact weight_nonneg h.1; norm_num])
            (fun t _ _ => by dsimp only [cap1]; split_ifs with h <;> [exact one_le_weight h.1; exact le_rfl])
  have hout : ∏ q ∈ Lout, weight q ≤
      1 / (1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 4)) := by
    have hpq : (7 : ℚ) ≤ p := by exact_mod_cast hp7
    have hinv_lt : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hp_rat : (1 : ℚ) / (1 - 1 / (p : ℚ)) = (p : ℚ) / ((p : ℚ) - 1) := by
      field_simp [(by linarith : (p : ℚ) ≠ 0), (by linarith : (p : ℚ) - 1 ≠ 0)]
    have hsum : ∑ q ∈ Lout, (1 : ℚ) / ((q : ℚ) + 1) ≤
        ((p : ℚ) / ((p : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 4) := by
      have hinj : Set.InjOn g (Lout : Set ℕ) := fun q₁ h₁ q₂ h₂ he => by
        have e₁ := hg_eq q₁ (Finset.mem_filter.mp h₁).1
        have e₂ := hg_eq q₂ (Finset.mem_filter.mp h₂).1
        rw [he] at e₁; omega
      let F := Lout.image g
      have heq : ∑ q ∈ Lout, (1 : ℚ) / ((q : ℚ) + 1) =
          (1 / 2 : ℚ) * ∑ t ∈ F, (1 / 2 : ℚ) ^ t.1 * (1 / (p : ℚ)) ^ t.2 := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have h := congrArg (Nat.cast : ℕ → ℚ) (hg_eq q (Finset.mem_filter.mp hq).1)
        push_cast at h; rw [h, pow_succ']; simp [one_div, inv_pow, mul_assoc]; ring
      rw [heq]
      let F1 := F.filter fun t => 10 ≤ t.1
      let F2 := F.filter fun t => 4 ≤ t.2
      have hcov : ∑ t ∈ F, (1 / 2 : ℚ) ^ t.1 * (1 / (p : ℚ)) ^ t.2 ≤
          (∑ t ∈ F1, (1 / 2 : ℚ) ^ t.1 * (1 / (p : ℚ)) ^ t.2) +
          (∑ t ∈ F2, (1 / 2 : ℚ) ^ t.1 * (1 / (p : ℚ)) ^ t.2) := by
        simp only [F1, F2, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
        have hout' := (Finset.mem_filter.mp hq).2
        simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hout'
        have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (g q).1 * (1 / (p : ℚ)) ^ (g q).2 := by positivity
        split_ifs <;> first | linarith | omega
      have h1 := double_sum_bound (x := (1 / 2 : ℚ)) (y := 1 / (p : ℚ)) (by norm_num) (by norm_num)
        (by positivity) hinv_lt F1 (a := 10) (b := 0)
        fun t ht => ⟨(Finset.mem_filter.mp ht).2, Nat.zero_le _⟩
      have h2 := double_sum_bound (x := (1 / 2 : ℚ)) (y := 1 / (p : ℚ)) (by norm_num) (by norm_num)
        (by positivity) hinv_lt F2 (a := 0) (b := 4)
        fun t ht => ⟨Nat.zero_le _, (Finset.mem_filter.mp ht).2⟩
      rw [pow_zero, hp_rat] at h1
      rw [pow_zero] at h2
      have h2' : ((1 : ℚ) / (1 - 1 / 2)) * ((1 / (p : ℚ)) ^ 4 / (1 - 1 / (p : ℚ))) =
          2 * ((p : ℚ) / ((p : ℚ) - 1)) * (1 / (p : ℚ) ^ 4) := by
        rw [div_eq_mul_inv (a := (1 / (p : ℚ)) ^ 4), ← one_div, hp_rat]; norm_num; ring
      have h1' : ((1 / 2 : ℚ) ^ 10 / (1 - 1 / 2)) * ((p : ℚ) / ((p : ℚ) - 1)) =
          2 * ((p : ℚ) / ((p : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10) := by norm_num; ring
      linarith
    calc ∏ q ∈ Lout, weight q
        ≤ ∏ q ∈ Lout, (1 + (21 / 10 : ℚ) * ((1 : ℚ) / ((q : ℚ) + 1))) :=
          Finset.prod_le_prod
            (fun q hq => by
              obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
              exact weight_nonneg (eligible_of_prime hqp h7 h6 h5))
            (fun q hq => by
              have hqLB := (Finset.mem_filter.mp hq).1
              obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q (Finset.mem_filter.mp hqLB).1
              have hout' := (Finset.mem_filter.mp hq).2
              simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hout'
              have hqlo : 41 ≤ q := by
                have he := hg_eq q hqLB
                rcases hout' with h10 | h4
                · have : 2 ^ 11 ≤ 2 ^ ((g q).1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                  have : 1 ≤ p ^ (g q).2 := Nat.one_le_pow _ _ (by omega)
                  nlinarith
                · have : 7 ^ 4 ≤ p ^ (g q).2 :=
                    (Nat.pow_le_pow_left hp7 4).trans (Nat.pow_le_pow_right (by omega) h4)
                  have : 2 ≤ 2 ^ ((g q).1 + 1) := by
                    calc 2 = 2 ^ 1 := by norm_num
                      _ ≤ 2 ^ ((g q).1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                  nlinarith
              exact weight_le_tail21 (eligible_of_prime hqp h7 h6 h5) hqlo)
      _ ≤ 1 / (1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 4)) :=
          prod_bound_by_sum Lout (fun q => (21 / 10 : ℚ) * ((1 : ℚ) / ((q : ℚ) + 1)))
            (fun _ _ => by positivity)
            (by
              rw [← Finset.mul_sum]
              calc (21 / 10 : ℚ) * ∑ q ∈ Lout, (1 : ℚ) / ((q : ℚ) + 1)
                  ≤ (21 / 10 : ℚ) * (((p : ℚ) / ((p : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 4)) :=
                    mul_le_mul_of_nonneg_left hsum (by norm_num)
                _ = _ := by ring)
            htm1
  have hLB : ∏ q ∈ LB, weight q ≤ (∏ t ∈ box, cap1 p t) *
      (1 / (1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 4))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not LB (fun q => g q ∈ box) weight]
    exact mul_le_mul hin hout
      (Finset.prod_nonneg fun q hq => by
        obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact weight_nonneg (eligible_of_prime hqp h7 h6 h5))
      (Finset.prod_nonneg fun t _ => by dsimp only [cap1]; split_ifs with h <;> [exact weight_nonneg h.1; norm_num])
  have hLtot : ∏ q ∈ L, weight q ≤ (∏ t ∈ box, cap1 p t) *
      (1 / (1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 4))) *
      (1 / (1 - (4 / 3 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * σ / (1 - σ) ^ 2)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ z ∈ U, z ∣ q + 1) weight, mul_comm]
    exact mul_le_mul hLB hLU
      (Finset.prod_nonneg fun q hq => by
        obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q (Finset.mem_filter.mp hq).1
        exact weight_nonneg (eligible_of_prime hqp h7 h6 h5))
      (mul_nonneg
        (Finset.prod_nonneg fun t _ => by dsimp only [cap1]; split_ifs with h <;> [exact weight_nonneg h.1; norm_num])
        (div_nonneg (by norm_num) (by linarith)))
  have h2le : (2 : ℚ) ≤ bound1 p σ := by
    dsimp only [bound1]
    have hnnL : 0 ≤ ∏ q ∈ L, weight q := Finset.prod_nonneg fun q hq => by
      obtain ⟨hqp, h7, h6, h5, _, _⟩ := hL q hq
      exact weight_nonneg (eligible_of_prime hqp h7 h6 h5)
    have hK' : (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) ≤
        (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * ((1 + 1 / (p : ℚ) ^ 2) * (1 / (1 - σ ^ 2))) :=
      mul_le_mul_of_nonneg_left hK (by norm_num)
    have h1 := mul_le_mul hK' hLtot hnnL
      (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (div_nonneg (by norm_num) (by nlinarith))))
    have h2 := hineq.trans h1
    have heq : (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * ((1 + 1 / (p : ℚ) ^ 2) * (1 / (1 - σ ^ 2))) *
        ((∏ t ∈ box, cap1 p t) *
          (1 / (1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 4))) *
          (1 / (1 - (4 / 3 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * σ / (1 - σ) ^ 2))) =
        (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * (1 + 1 / (p : ℚ) ^ 2) * (1 / (1 - σ ^ 2)) *
          (∏ t ∈ box, cap1 p t) /
          ((1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 4)) *
            (1 - (4 / 3 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * σ / (1 - σ) ^ 2)) := by
      rw [mul_one_div_one_div]; congr 1; ring
    dsimp only [box] at heq h2
    linarith
  linarith

-- Case 2: B = {p, q}
def cap2 (p q : ℕ) (t : ℕ × ℕ × ℕ) : ℚ :=
  let c := 2 ^ (t.1 + 1) * p ^ t.2.1 * q ^ t.2.2 - 1
  if eligible c = true ∧ c ≠ p ∧ c ≠ q then weight c else 1

def bound2 (p q : ℕ) (σ : ℚ) : ℚ :=
  let prod := ∏ t ∈ Finset.range 10 ×ˢ (Finset.range 3 ×ˢ Finset.range 3), cap2 p q t
  let pb : ℚ := (p : ℚ) / ((p : ℚ) - 1)
  let qb : ℚ := (q : ℚ) / ((q : ℚ) - 1)
  let tm := (21 / 10 : ℚ) * pb * qb * (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 3 + 1 / (q : ℚ) ^ 3)
  let δ := (4 / 3 : ℚ) * (pb * qb) * σ / (1 - σ) ^ 2
  (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * ((1 + 1 / (p : ℚ) ^ 2) * (1 + 1 / (q : ℚ) ^ 2)) *
    (1 / (1 - σ ^ 2)) * prod / ((1 - tm) * (1 - δ))

private theorem triple_sum_bound {x y z : ℚ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (F : Finset (ℕ × ℕ × ℕ)) {a b c : ℕ}
    (lo : ∀ t ∈ F, a ≤ t.1 ∧ b ≤ t.2.1 ∧ c ≤ t.2.2) :
    ∑ t ∈ F, x ^ t.1 * y ^ t.2.1 * z ^ t.2.2 ≤
      (x ^ a / (1 - x)) * (y ^ b / (1 - y)) * (z ^ c / (1 - z)) := by
  let X := F.image fun t => t.1
  let Y := F.image fun t => t.2.1
  let Z := F.image fun t => t.2.2
  have hcov : F ⊆ X ×ˢ (Y ×ˢ Z) := fun t ht =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ ht⟩⟩
  have hx := geometric_sum hx0 hx1 X.card X a rfl fun i hi => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi; exact (lo t ht).1
  have hy := geometric_sum hy0 hy1 Y.card Y b rfl fun j hj => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj; exact (lo t ht).2.1
  have hz := geometric_sum hz0 hz1 Z.card Z c rfl fun k hk => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk; exact (lo t ht).2.2
  calc ∑ t ∈ F, x ^ t.1 * y ^ t.2.1 * z ^ t.2.2
      ≤ ∑ t ∈ X ×ˢ (Y ×ˢ Z), x ^ t.1 * y ^ t.2.1 * z ^ t.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ = (∑ i ∈ X, x ^ i) * (∑ j ∈ Y, y ^ j) * (∑ k ∈ Z, z ^ k) := by
        rw [mul_assoc, Finset.sum_mul_sum Y Z, Finset.sum_mul]
        simp only [Finset.sum_product, Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
        have h12 := mul_le_mul hx hy (Finset.sum_nonneg fun _ _ => by positivity)
          (div_nonneg (pow_nonneg hx0 a) (by linarith))
        exact mul_le_mul h12 hz (Finset.sum_nonneg fun _ _ => by positivity)
          (mul_nonneg (div_nonneg (pow_nonneg hx0 a) (by linarith))
            (div_nonneg (pow_nonneg hy0 b) (by linarith)))

private theorem exclude2 {n p q : ℕ} {S : Finset ℕ} {σ : ℚ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (h3S : 3 ∉ S) (h5S : 5 ∉ S)
    (ha_odd : padicValNat 2 n % 2 = 1) (ha7 : 7 ≤ padicValNat 2 n)
    (hpS : p ∈ S) (hqS : q ∈ S) (hp7 : 7 ≤ p) (hpq : p < q)
    (hσ : ∑ z ∈ S \ {p, q}, (1 : ℚ) / (z : ℚ) ≤ σ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 4)
    (hδ1 : (4 / 3 : ℚ) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) * σ / (1 - σ) ^ 2 < 1)
    (htm1 : (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
      (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 3 + 1 / (q : ℚ) ^ 3) < 1)
    (hcert : bound2 p q σ < 2) : False := by
  classical
  have hSprime : ∀ z ∈ S, z.Prime ∧ z ≠ 2 := fun z hz => ⟨((hS z).mp hz).1, ((hS z).mp hz).2.1⟩
  have h2S : 2 ∉ S := fun h2 => (hSprime 2 h2).2 rfl
  have hsub : ({p, q} : Finset ℕ) ⊆ S := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hpS
    · rw [Finset.mem_singleton.mp hx]; exact hqS
  have hne : p ≠ q := hpq.ne
  obtain ⟨L, hL, hineq⟩ := leaf_product_bound h hS h3S h5S ha_odd ha7
  have hK := tail_K_bound (B := {p, q}) hsub (fun z hz => (hSprime z hz).1.two_le)
    hσ hσ0.le (by linarith)
  rw [Finset.prod_pair hne] at hK
  have hLU := tail_leaves_bound (B := {p, q}) hsub hSprime h3S hL hσ hσ0 hσ1
    (by rw [Finset.prod_pair hne]; exact hδ1)
  rw [Finset.prod_pair hne] at hLU
  let U := S \ {p, q}
  let LB := L.filter (fun r => ¬ ∃ z ∈ U, z ∣ r + 1)
  let LU := L.filter (fun r => ∃ z ∈ U, z ∣ r + 1)
  let g (r : ℕ) : ℕ × ℕ × ℕ := ((r + 1).factorization 2 - 1, (r + 1).factorization p, (r + 1).factorization q)
  have hg_eq : ∀ r ∈ LB, r + 1 = 2 ^ ((g r).1 + 1) * p ^ (g r).2.1 * q ^ (g r).2.2 := fun r hr => by
    obtain ⟨hrL, hnoU⟩ := Finset.mem_filter.mp hr
    have hs := factor_split (B := {p, q}) hsub h2S (hL r hrL).2.2.2.2.2
    rw [Finset.prod_pair hne] at hs
    have hprod1 : ∏ z ∈ U, z ^ (r + 1).factorization z = 1 := Finset.prod_eq_one fun z hz => by
      have hnd : ¬ z ∣ r + 1 := fun hd => hnoU ⟨z, hz, hd⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
    rw [hprod1, mul_one] at hs
    have h6 := (hL r hrL).2.2.1
    have hv1 : 1 ≤ (r + 1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    dsimp only [g]; rw [Nat.sub_add_cancel hv1, mul_assoc]; exact hs
  let box := Finset.range 10 ×ˢ (Finset.range 3 ×ˢ Finset.range 3)
  let Lin := LB.filter (fun r => g r ∈ box)
  let Lout := LB.filter (fun r => g r ∉ box)
  have hin : ∏ r ∈ Lin, weight r ≤ ∏ t ∈ box, cap2 p q t := by
    have hinj : Set.InjOn g (Lin : Set ℕ) := fun r₁ h₁ r₂ h₂ he => by
      have e₁ := hg_eq r₁ (Finset.mem_filter.mp h₁).1
      have e₂ := hg_eq r₂ (Finset.mem_filter.mp h₂).1
      rw [he] at e₁; omega
    calc ∏ r ∈ Lin, weight r
        = ∏ r ∈ Lin, cap2 p q (g r) := Finset.prod_congr rfl fun r hr => by
            have hrLB := (Finset.mem_filter.mp hr).1
            obtain ⟨hrp, h7, h6, h5, hrS, _⟩ := hL r (Finset.mem_filter.mp hrLB).1
            have ec : 2 ^ ((g r).1 + 1) * p ^ (g r).2.1 * q ^ (g r).2.2 - 1 = r := by
              have := hg_eq r hrLB; omega
            have hnep : r ≠ p := fun e => hrS (e ▸ hpS)
            have hneq : r ≠ q := fun e => hrS (e ▸ hqS)
            dsimp only [cap2]; rw [ec, if_pos ⟨eligible_of_prime hrp h7 h6 h5, hnep, hneq⟩]
      _ = ∏ t ∈ Lin.image g, cap2 p q t := (Finset.prod_image hinj).symm
      _ ≤ ∏ t ∈ box, cap2 p q t :=
          Finset.prod_le_prod_of_subset_of_one_le
            (Finset.image_subset_iff.mpr fun r hr => (Finset.mem_filter.mp hr).2)
            (fun t _ => by dsimp only [cap2]; split_ifs with h <;> [exact weight_nonneg h.1; norm_num])
            (fun t _ _ => by dsimp only [cap2]; split_ifs with h <;> [exact one_le_weight h.1; exact le_rfl])
  have hout : ∏ r ∈ Lout, weight r ≤
      1 / (1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
        (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 3 + 1 / (q : ℚ) ^ 3)) := by
    have hpq' : (7 : ℚ) ≤ p := by exact_mod_cast hp7
    have hqq' : (7 : ℚ) ≤ q := by exact_mod_cast (by omega : 7 ≤ q)
    have hpinv : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hqinv : (1 : ℚ) / (q : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hp_rat : (1 : ℚ) / (1 - 1 / (p : ℚ)) = (p : ℚ) / ((p : ℚ) - 1) := by
      field_simp [(by linarith : (p : ℚ) ≠ 0), (by linarith : (p : ℚ) - 1 ≠ 0)]
    have hq_rat : (1 : ℚ) / (1 - 1 / (q : ℚ)) = (q : ℚ) / ((q : ℚ) - 1) := by
      field_simp [(by linarith : (q : ℚ) ≠ 0), (by linarith : (q : ℚ) - 1 ≠ 0)]
    have hsum : ∑ r ∈ Lout, (1 : ℚ) / ((r : ℚ) + 1) ≤
        ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
          (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 3 + 1 / (q : ℚ) ^ 3) := by
      have hinj : Set.InjOn g (Lout : Set ℕ) := fun r₁ h₁ r₂ h₂ he => by
        have e₁ := hg_eq r₁ (Finset.mem_filter.mp h₁).1
        have e₂ := hg_eq r₂ (Finset.mem_filter.mp h₂).1
        rw [he] at e₁; omega
      let F := Lout.image g
      have heq : ∑ r ∈ Lout, (1 : ℚ) / ((r : ℚ) + 1) =
          (1 / 2 : ℚ) * ∑ t ∈ F, (1 / 2 : ℚ) ^ t.1 * (1 / (p : ℚ)) ^ t.2.1 * (1 / (q : ℚ)) ^ t.2.2 := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have h := congrArg (Nat.cast : ℕ → ℚ) (hg_eq r (Finset.mem_filter.mp hr).1)
        push_cast at h; rw [h, pow_succ']; simp [one_div, inv_pow, mul_assoc]; ring
      rw [heq]
      let F1 := F.filter fun t => 10 ≤ t.1
      let F2 := F.filter fun t => 3 ≤ t.2.1
      let F3 := F.filter fun t => 3 ≤ t.2.2
      have hcov : ∑ t ∈ F, (1 / 2 : ℚ) ^ t.1 * (1 / (p : ℚ)) ^ t.2.1 * (1 / (q : ℚ)) ^ t.2.2 ≤
          (∑ t ∈ F1, (1 / 2 : ℚ) ^ t.1 * (1 / (p : ℚ)) ^ t.2.1 * (1 / (q : ℚ)) ^ t.2.2) +
          (∑ t ∈ F2, (1 / 2 : ℚ) ^ t.1 * (1 / (p : ℚ)) ^ t.2.1 * (1 / (q : ℚ)) ^ t.2.2) +
          (∑ t ∈ F3, (1 / 2 : ℚ) ^ t.1 * (1 / (p : ℚ)) ^ t.2.1 * (1 / (q : ℚ)) ^ t.2.2) := by
        simp only [F1, F2, F3, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
        have hout' := (Finset.mem_filter.mp hr).2
        simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hout'
        have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (g r).1 * (1 / (p : ℚ)) ^ (g r).2.1 * (1 / (q : ℚ)) ^ (g r).2.2 := by
          positivity
        split_ifs <;> first | linarith | omega
      have h1 := triple_sum_bound (x := (1 / 2 : ℚ)) (y := 1 / (p : ℚ)) (z := 1 / (q : ℚ))
        (by norm_num) (by norm_num) (by positivity) hpinv (by positivity) hqinv F1 (a := 10) (b := 0) (c := 0)
        fun t ht => ⟨(Finset.mem_filter.mp ht).2, Nat.zero_le _, Nat.zero_le _⟩
      have h2 := triple_sum_bound (x := (1 / 2 : ℚ)) (y := 1 / (p : ℚ)) (z := 1 / (q : ℚ))
        (by norm_num) (by norm_num) (by positivity) hpinv (by positivity) hqinv F2 (a := 0) (b := 3) (c := 0)
        fun t ht => ⟨Nat.zero_le _, (Finset.mem_filter.mp ht).2, Nat.zero_le _⟩
      have h3 := triple_sum_bound (x := (1 / 2 : ℚ)) (y := 1 / (p : ℚ)) (z := 1 / (q : ℚ))
        (by norm_num) (by norm_num) (by positivity) hpinv (by positivity) hqinv F3 (a := 0) (b := 0) (c := 3)
        fun t ht => ⟨Nat.zero_le _, Nat.zero_le _, (Finset.mem_filter.mp ht).2⟩
      rw [pow_zero, pow_zero, hp_rat, hq_rat] at h1
      rw [pow_zero, pow_zero, hq_rat] at h2
      rw [pow_zero, pow_zero, hp_rat] at h3
      have h1' : ((1 / 2 : ℚ) ^ 10 / (1 - 1 / 2)) * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) =
          2 * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) * (1 / (2 : ℚ) ^ 10) := by
        norm_num; ring
      have h2' : ((1 : ℚ) / (1 - 1 / 2)) * ((1 / (p : ℚ)) ^ 3 / (1 - 1 / (p : ℚ))) * ((q : ℚ) / ((q : ℚ) - 1)) =
          2 * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) * (1 / (p : ℚ) ^ 3) := by
        rw [div_eq_mul_inv (a := (1 / (p : ℚ)) ^ 3), ← one_div, hp_rat]; norm_num; ring
      have h3' : ((1 : ℚ) / (1 - 1 / 2)) * ((p : ℚ) / ((p : ℚ) - 1)) * ((1 / (q : ℚ)) ^ 3 / (1 - 1 / (q : ℚ))) =
          2 * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) * (1 / (q : ℚ) ^ 3) := by
        rw [div_eq_mul_inv (a := (1 / (q : ℚ)) ^ 3), ← one_div, hq_rat]; norm_num; ring
      linarith
    calc ∏ r ∈ Lout, weight r
        ≤ ∏ r ∈ Lout, (1 + (21 / 10 : ℚ) * ((1 : ℚ) / ((r : ℚ) + 1))) :=
          Finset.prod_le_prod
            (fun r hr => by
              obtain ⟨hrp, h7, h6, h5, _, _⟩ := hL r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
              exact weight_nonneg (eligible_of_prime hrp h7 h6 h5))
            (fun r hr => by
              have hrLB := (Finset.mem_filter.mp hr).1
              obtain ⟨hrp, h7, h6, h5, _, _⟩ := hL r (Finset.mem_filter.mp hrLB).1
              have hout' := (Finset.mem_filter.mp hr).2
              simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hout'
              have hrlo : 41 ≤ r := by
                have he := hg_eq r hrLB
                have h2ge : 2 ≤ 2 ^ ((g r).1 + 1) := by
                  calc 2 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ ((g r).1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                have hpge : 1 ≤ p ^ (g r).2.1 := Nat.one_le_pow _ _ (by omega)
                have hqge : 1 ≤ q ^ (g r).2.2 := Nat.one_le_pow _ _ (by omega)
                rcases hout' with h10 | h3 | h3
                · have hpow : 2 ^ 11 ≤ 2 ^ ((g r).1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                  have hm1 : 2 ^ 11 * 1 ≤ 2 ^ ((g r).1 + 1) * p ^ (g r).2.1 := Nat.mul_le_mul hpow hpge
                  have hm2 := Nat.mul_le_mul hm1 hqge
                  omega
                · have hpow : 7 ^ 3 ≤ p ^ (g r).2.1 :=
                    (Nat.pow_le_pow_left hp7 3).trans (Nat.pow_le_pow_right (by omega) h3)
                  have hm1 : 2 * 7 ^ 3 ≤ 2 ^ ((g r).1 + 1) * p ^ (g r).2.1 := Nat.mul_le_mul h2ge hpow
                  have hm2 := Nat.mul_le_mul hm1 hqge
                  omega
                · have hpow : 7 ^ 3 ≤ q ^ (g r).2.2 :=
                    (Nat.pow_le_pow_left (by omega : 7 ≤ q) 3).trans (Nat.pow_le_pow_right (by omega) h3)
                  have hm1 : 2 * 1 ≤ 2 ^ ((g r).1 + 1) * p ^ (g r).2.1 := Nat.mul_le_mul h2ge hpge
                  have hm2 := Nat.mul_le_mul hm1 hpow
                  omega
              exact weight_le_tail21 (eligible_of_prime hrp h7 h6 h5) hrlo)
      _ ≤ 1 / (1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
            (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 3 + 1 / (q : ℚ) ^ 3)) :=
          prod_bound_by_sum Lout (fun r => (21 / 10 : ℚ) * ((1 : ℚ) / ((r : ℚ) + 1)))
            (fun _ _ => by positivity)
            (by
              rw [← Finset.mul_sum]
              calc (21 / 10 : ℚ) * ∑ r ∈ Lout, (1 : ℚ) / ((r : ℚ) + 1)
                  ≤ (21 / 10 : ℚ) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
                      (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 3 + 1 / (q : ℚ) ^ 3)) :=
                    mul_le_mul_of_nonneg_left hsum (by norm_num)
                _ = _ := by ring)
            htm1
  have hLB : ∏ r ∈ LB, weight r ≤ (∏ t ∈ box, cap2 p q t) *
      (1 / (1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
        (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 3 + 1 / (q : ℚ) ^ 3))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not LB (fun r => g r ∈ box) weight]
    exact mul_le_mul hin hout
      (Finset.prod_nonneg fun r hr => by
        obtain ⟨hrp, h7, h6, h5, _, _⟩ := hL r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        exact weight_nonneg (eligible_of_prime hrp h7 h6 h5))
      (Finset.prod_nonneg fun t _ => by dsimp only [cap2]; split_ifs with h <;> [exact weight_nonneg h.1; norm_num])
  have hLtot : ∏ r ∈ L, weight r ≤ (∏ t ∈ box, cap2 p q t) *
      (1 / (1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
        (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 3 + 1 / (q : ℚ) ^ 3))) *
      (1 / (1 - (4 / 3 : ℚ) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) * σ / (1 - σ) ^ 2)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun r => ∃ z ∈ U, z ∣ r + 1) weight, mul_comm]
    exact mul_le_mul hLB hLU
      (Finset.prod_nonneg fun r hr => by
        obtain ⟨hrp, h7, h6, h5, _, _⟩ := hL r (Finset.mem_filter.mp hr).1
        exact weight_nonneg (eligible_of_prime hrp h7 h6 h5))
      (mul_nonneg
        (Finset.prod_nonneg fun t _ => by dsimp only [cap2]; split_ifs with h <;> [exact weight_nonneg h.1; norm_num])
        (div_nonneg (by norm_num) (by linarith)))
  have h2le : (2 : ℚ) ≤ bound2 p q σ := by
    dsimp only [bound2]
    have hnnL : 0 ≤ ∏ r ∈ L, weight r := Finset.prod_nonneg fun r hr => by
      obtain ⟨hrp, h7, h6, h5, _, _⟩ := hL r hr
      exact weight_nonneg (eligible_of_prime hrp h7 h6 h5)
    have hK' : (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) ≤
        (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) *
          ((1 + 1 / (p : ℚ) ^ 2) * (1 + 1 / (q : ℚ) ^ 2) * (1 / (1 - σ ^ 2))) :=
      mul_le_mul_of_nonneg_left hK (by norm_num)
    have h1 := mul_le_mul hK' hLtot hnnL
      (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (div_nonneg (by norm_num) (by nlinarith))))
    have h2 := hineq.trans h1
    have heq : (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) *
        ((1 + 1 / (p : ℚ) ^ 2) * (1 + 1 / (q : ℚ) ^ 2) * (1 / (1 - σ ^ 2))) *
        ((∏ t ∈ box, cap2 p q t) *
          (1 / (1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
            (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 3 + 1 / (q : ℚ) ^ 3))) *
          (1 / (1 - (4 / 3 : ℚ) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) * σ / (1 - σ) ^ 2))) =
        (1 + 1 / (2 : ℚ) ^ 7) * (4 / 3) * ((1 + 1 / (p : ℚ) ^ 2) * (1 + 1 / (q : ℚ) ^ 2)) *
          (1 / (1 - σ ^ 2)) * (∏ t ∈ box, cap2 p q t) /
          ((1 - (21 / 10 : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) *
            (1 / (2 : ℚ) ^ 10 + 1 / (p : ℚ) ^ 3 + 1 / (q : ℚ) ^ 3)) *
            (1 - (4 / 3 : ℚ) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) * σ / (1 - σ) ^ 2)) := by
      rw [mul_one_div_one_div]; congr 1; ring
    dsimp only [box] at heq h2
    linarith
  linarith

/- ### 6. The 19 verified rational certificates (`1 + 8 + 10`) -/

private theorem cert0 : bound0 (1 / 16) < 2 := by decide +kernel

private theorem cert1_7 : bound1 7 (1 / 13 + 1 / 256) < 2 := by decide +kernel
private theorem cert1_11 : bound1 11 (1 / 29 + 1 / 256) < 2 := by decide +kernel
private theorem cert1_13 : bound1 13 (1 / 23 + 1 / 256) < 2 := by decide +kernel
private theorem cert1_17 : bound1 17 (1 / 23 + 1 / 256) < 2 := by decide +kernel
private theorem cert1_19 : bound1 19 (1 / 31 + 1 / 256) < 2 := by decide +kernel
private theorem cert1_23 : bound1 23 (1 / 29 + 1 / 256) < 2 := by decide +kernel
private theorem cert1_29 : bound1 29 (1 / 31 + 1 / 256) < 2 := by decide +kernel
private theorem cert1_31 : bound1 31 (1 / 37 + 1 / 256) < 2 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2_7_11 : bound2 7 11 (1 / 256) < 2 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2_11_13 : bound2 11 13 (1 / 256) < 2 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2_11_17 : bound2 11 17 (1 / 256) < 2 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2_11_19 : bound2 11 19 (1 / 256) < 2 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2_11_23 : bound2 11 23 (1 / 256) < 2 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2_13_17 : bound2 13 17 (1 / 256) < 2 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2_13_19 : bound2 13 19 (1 / 256) < 2 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2_17_19 : bound2 17 19 (1 / 256) < 2 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2_19_23 : bound2 19 23 (1 / 256) < 2 := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2_19_29 : bound2 19 29 (1 / 256) < 2 := by decide +kernel

/- ### 7. Main theorem -/

private theorem prime_ge7 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : 7 ≤ p := by
  by_contra hlt
  have : p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp

private theorem prime_cases_lt23 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hlt : p < 23) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  by_contra h
  have : p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 18 ∨ p = 20 ∨ p = 21 ∨ p = 22 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

private theorem prime_cases_lt37 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hlt : p < 37) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
  by_contra h
  have : p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 18 ∨
      p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨
      p = 30 ∨ p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 ∨ p = 36 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

private theorem main_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R2.H1 := by
  intro n S h hS h3S h5S ha_odd ha7
  have hSge7 : ∀ z ∈ S, 7 ≤ z := fun z hz =>
    prime_ge7 ((hS z).mp hz).1 ((hS z).mp hz).2.1 (fun e => h3S (e ▸ hz)) (fun e => h5S (e ▸ hz))
  -- Step 1: p ∈ S with p < 16 * S.card
  have hex_p : ∃ t ∈ S, t < 16 * S.card := by
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have hsum := sum_inv_le_of_lower_bound (U := S) (C := 16) (by decide) hall
    exact exclude0 h hS h3S h5S ha_odd ha7 hsum (by norm_num) (by norm_num) (by norm_num) cert0
  have hSne : S.Nonempty := by obtain ⟨t, ht, _⟩ := hex_p; exact ⟨t, ht⟩
  obtain ⟨p, hpS, hp_min⟩ : ∃ p ∈ S, ∀ t ∈ S, p ≤ t :=
    ⟨S.min' hSne, S.min'_mem hSne, fun t ht => S.min'_le t ht⟩
  have hp_lt : p < 16 * S.card := by
    obtain ⟨t, ht, hlt⟩ := hex_p
    exact lt_of_le_of_lt (hp_min t ht) hlt
  have hp_prime : p.Prime := ((hS p).mp hpS).1
  have hp7 : 7 ≤ p := hSge7 p hpS
  -- Step 2: q ∈ S.erase p with q < 64 * (S.card - 1)
  have hex_q : ∃ t ∈ S.erase p, t < 64 * (S.card - 1) := by
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have hcard_er : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hpS
    have hsum_er : ∑ z ∈ S.erase p, (1 : ℚ) / (z : ℚ) ≤ 1 / 64 := by
      have := sum_inv_le_of_lower_bound (U := S.erase p) (C := 64) (by decide) (by rwa [hcard_er])
      simpa using this
    by_cases hp23 : 23 ≤ p
    · have hsumS : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ 1 / 16 := by
        rw [← Finset.add_sum_erase S (fun z => (1 : ℚ) / (z : ℚ)) hpS]
        have hp_inv : (1 : ℚ) / (p : ℚ) ≤ 1 / 23 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp23)
        linarith
      exact exclude0 h hS h3S h5S ha_odd ha7 hsumS (by norm_num) (by norm_num) (by norm_num) cert0
    · rcases prime_cases_lt23 hp_prime hp7 (by omega) with rfl | rfl | rfl | rfl | rfl
      · exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 (hsum_er.trans (by norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_7
      · exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 (hsum_er.trans (by norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_11
      · exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 (hsum_er.trans (by norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_13
      · exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 (hsum_er.trans (by norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_17
      · exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 (hsum_er.trans (by norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_19
  have hS1ne : (S.erase p).Nonempty := by obtain ⟨t, ht, _⟩ := hex_q; exact ⟨t, ht⟩
  obtain ⟨q, hqS1, hq_min⟩ : ∃ q ∈ S.erase p, ∀ t ∈ S.erase p, q ≤ t :=
    ⟨(S.erase p).min' hS1ne, (S.erase p).min'_mem hS1ne, fun t ht => (S.erase p).min'_le t ht⟩
  have hqS : q ∈ S := Finset.mem_of_mem_erase hqS1
  have hpq_ne : p ≠ q := (Finset.ne_of_mem_erase hqS1).symm
  have hpq : p < q := lt_of_le_of_ne (hp_min q hqS) hpq_ne
  have hq_lt : q < 64 * (S.card - 1) := by
    obtain ⟨t, ht, hlt⟩ := hex_q
    exact lt_of_le_of_lt (hq_min t ht) hlt
  have hq_prime : q.Prime := ((hS q).mp hqS).1
  -- Step 3: r ∈ S \ {p, q} with r < 256 * (S.card - 2)
  have hsdiff_eq : S \ {p, q} = (S.erase p).erase q := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; tauto
  have hcard_sdiff : (S \ {p, q}).card = S.card - 2 := by
    rw [hsdiff_eq, Finset.card_erase_of_mem hqS1, Finset.card_erase_of_mem hpS]; omega
  have hex_r : ∃ t ∈ S \ {p, q}, t < 256 * (S.card - 2) := by
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have hsum_sdiff : ∑ z ∈ S \ {p, q}, (1 : ℚ) / (z : ℚ) ≤ 1 / 256 := by
      have := sum_inv_le_of_lower_bound (U := S \ {p, q}) (C := 256) (by decide) (by rwa [hcard_sdiff])
      simpa using this
    have hsum_er_split : ∑ z ∈ S.erase p, (1 : ℚ) / (z : ℚ) =
        1 / (q : ℚ) + ∑ z ∈ S \ {p, q}, (1 : ℚ) / (z : ℚ) := by
      rw [hsdiff_eq, Finset.add_sum_erase (S.erase p) (fun z => (1 : ℚ) / (z : ℚ)) hqS1]
    by_cases hp37 : 37 ≤ p
    · have hsumS : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ 1 / 16 := by
        rw [← Finset.add_sum_erase S (fun z => (1 : ℚ) / (z : ℚ)) hpS, hsum_er_split]
        have hp_inv : (1 : ℚ) / (p : ℚ) ≤ 1 / 37 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp37)
        have hq_inv : (1 : ℚ) / (q : ℚ) ≤ 1 / 38 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 38 ≤ q))
        linarith
      exact exclude0 h hS h3S h5S ha_odd ha7 hsumS (by norm_num) (by norm_num) (by norm_num) cert0
    · rcases prime_cases_lt37 hp_prime hp7 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · by_cases hq13 : 13 ≤ q
        · have hle : ∑ z ∈ S.erase 7, (1 : ℚ) / (z : ℚ) ≤ 1 / 13 + 1 / 256 := by
            rw [hsum_er_split]
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 13) (by exact_mod_cast hq13 : (13 : ℚ) ≤ q)
            linarith
          exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 hle
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_7
        · have hq11 : q = 11 := by
            by_contra hne11
            have : q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 12 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> norm_num at hq_prime
          subst hq11
          exact exclude2 h hS h3S h5S ha_odd ha7 hpS hqS hp7 hpq hsum_sdiff
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_7_11
      · by_cases hq29 : 29 ≤ q
        · have hle : ∑ z ∈ S.erase 11, (1 : ℚ) / (z : ℚ) ≤ 1 / 29 + 1 / 256 := by
            rw [hsum_er_split]
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 29) (by exact_mod_cast hq29 : (29 : ℚ) ≤ q)
            linarith
          exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 hle
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_11
        · have hqcs : q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
            rcases prime_cases_lt37 hq_prime (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rcases hqcs with rfl | rfl | rfl | rfl
          · exact exclude2 h hS h3S h5S ha_odd ha7 hpS hqS hp7 hpq hsum_sdiff
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_11_13
          · exact exclude2 h hS h3S h5S ha_odd ha7 hpS hqS hp7 hpq hsum_sdiff
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_11_17
          · exact exclude2 h hS h3S h5S ha_odd ha7 hpS hqS hp7 hpq hsum_sdiff
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_11_19
          · exact exclude2 h hS h3S h5S ha_odd ha7 hpS hqS hp7 hpq hsum_sdiff
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_11_23
      · by_cases hq23 : 23 ≤ q
        · have hle : ∑ z ∈ S.erase 13, (1 : ℚ) / (z : ℚ) ≤ 1 / 23 + 1 / 256 := by
            rw [hsum_er_split]
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 23) (by exact_mod_cast hq23 : (23 : ℚ) ≤ q)
            linarith
          exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 hle
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_13
        · have hqcs : q = 17 ∨ q = 19 := by
            rcases prime_cases_lt23 hq_prime (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
          rcases hqcs with rfl | rfl
          · exact exclude2 h hS h3S h5S ha_odd ha7 hpS hqS hp7 hpq hsum_sdiff
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_13_17
          · exact exclude2 h hS h3S h5S ha_odd ha7 hpS hqS hp7 hpq hsum_sdiff
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_13_19
      · by_cases hq23 : 23 ≤ q
        · have hle : ∑ z ∈ S.erase 17, (1 : ℚ) / (z : ℚ) ≤ 1 / 23 + 1 / 256 := by
            rw [hsum_er_split]
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 23) (by exact_mod_cast hq23 : (23 : ℚ) ≤ q)
            linarith
          exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 hle
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_17
        · have hq19 : q = 19 := by
            rcases prime_cases_lt23 hq_prime (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
          subst hq19
          exact exclude2 h hS h3S h5S ha_odd ha7 hpS hqS hp7 hpq hsum_sdiff
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_17_19
      · by_cases hq31 : 31 ≤ q
        · have hle : ∑ z ∈ S.erase 19, (1 : ℚ) / (z : ℚ) ≤ 1 / 31 + 1 / 256 := by
            rw [hsum_er_split]
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 31) (by exact_mod_cast hq31 : (31 : ℚ) ≤ q)
            linarith
          exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 hle
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_19
        · have hqcs : q = 23 ∨ q = 29 := by
            rcases prime_cases_lt37 hq_prime (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rcases hqcs with rfl | rfl
          · exact exclude2 h hS h3S h5S ha_odd ha7 hpS hqS hp7 hpq hsum_sdiff
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_19_23
          · exact exclude2 h hS h3S h5S ha_odd ha7 hpS hqS hp7 hpq hsum_sdiff
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2_19_29
      · have hq29 : 29 ≤ q := by
          by_contra hlt
          rcases prime_cases_lt37 hq_prime (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hle : ∑ z ∈ S.erase 23, (1 : ℚ) / (z : ℚ) ≤ 1 / 29 + 1 / 256 := by
          rw [hsum_er_split]
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 29) (by exact_mod_cast hq29 : (29 : ℚ) ≤ q)
          linarith
        exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 hle
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_23
      · have hq31 : 31 ≤ q := by
          by_contra hlt
          rcases prime_cases_lt37 hq_prime (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hle : ∑ z ∈ S.erase 29, (1 : ℚ) / (z : ℚ) ≤ 1 / 31 + 1 / 256 := by
          rw [hsum_er_split]
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 31) (by exact_mod_cast hq31 : (31 : ℚ) ≤ q)
          linarith
        exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 hle
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_29
      · have hq37 : 37 ≤ q := by
          by_contra hlt
          rcases prime_cases_lt37 hq_prime (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hle : ∑ z ∈ S.erase 31, (1 : ℚ) / (z : ℚ) ≤ 1 / 37 + 1 / 256 := by
          rw [hsum_er_split]
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 37) (by exact_mod_cast hq37 : (37 : ℚ) ≤ q)
          linarith
        exact exclude1 h hS h3S h5S ha_odd ha7 hpS hp7 hle
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1_31
  have hS2ne : (S \ {p, q}).Nonempty := by obtain ⟨t, ht, _⟩ := hex_r; exact ⟨t, ht⟩
  let r := (S \ {p, q}).min' hS2ne
  have hrS2 : r ∈ S \ {p, q} := (S \ {p, q}).min'_mem hS2ne
  have hrS1 : r ∈ S.erase p := by rw [hsdiff_eq] at hrS2; exact Finset.mem_of_mem_erase hrS2
  have hrS : r ∈ S := Finset.mem_of_mem_erase hrS1
  have hqr_ne : q ≠ r := by rw [hsdiff_eq] at hrS2; exact (Finset.ne_of_mem_erase hrS2).symm
  have hqr : q < r := lt_of_le_of_ne (hq_min r hrS1) hqr_ne
  have hr_min : ∀ t ∈ S \ {p, q}, r ≤ t := fun t ht => (S \ {p, q}).min'_le t ht
  have hr_lt : r < 256 * (S.card - 2) := by
    obtain ⟨t, ht, hlt⟩ := hex_r
    exact lt_of_le_of_lt (hr_min t ht) hlt
  exact ⟨p, hpS, q, hqS, r, hrS, hpq, hqr, hp_min, hq_min, hr_min, hp_lt, hq_lt, hr_lt⟩

end OMA.E1052ThreeLeast

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R2.H1 :=
  OMA.E1052ThreeLeast.main_proof
