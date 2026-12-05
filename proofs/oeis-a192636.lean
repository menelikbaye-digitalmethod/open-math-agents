import OMAStatements.S_oeis_a192636

/-!
# Disproof of the proposed quadratic coefficient for A192636
Credit: @mwbimh

Every distinct sequence value is powerful and admits a representation as a square
times a cube. Bounding the number of such pairs up to B by (8/3) sqrt(B)
forces a quadratic asymptotic coefficient of at least 9/64. The stated interval
lies below this lower bound.

Browning and Van Valckenborgh count primitive ordered triples with a given
height bound (arXiv:1106.4472, Conjecture 1). The OEIS sequence enumerates
distinct sums.
-/

open Finset Filter Asymptotics
namespace SquarefulCount

lemma representation {n : ℕ} (hn : 1 ≤ n)
    (he : n = 1 ∨ ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x^2 * y^3 := by
  rcases he with rfl | he
  · exact ⟨1, 1, by decide, by decide, by decide⟩
  let e := n.factorization
  let f := fun p => (e p - 3 * (e p % 2)) / 2
  let g := fun p => e p % 2
  refine ⟨∏ p ∈ n.primeFactors, p ^ f p, ∏ p ∈ n.primeFactors, p ^ g p,
    prod_pos (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _),
    prod_pos (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _), ?_⟩
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  apply (Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)).trans
  apply prod_congr rfl
  intro p hp
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have h := he p hp
  dsimp [e, f, g]
  omega

noncomputable def w (j : ℕ) : ℝ := 1 / (j * Real.sqrt j)

lemma weight_step (j : ℕ) (hj : 0 < j) :
    w (j+1) ≤ 2 / Real.sqrt j - 2 / Real.sqrt (j+1 : ℕ) := by
  let a := Real.sqrt j
  let b := Real.sqrt (j+1 : ℕ)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hj)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have haa : a^2 = j := Real.sq_sqrt (by positivity)
  have hbb : b^2 = (j+1 : ℕ) := Real.sq_sqrt (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast j.le_succ)
  have hd : (b-a)*(b+a) = 1 := by push_cast at hbb; nlinarith
  have hcmp : a*(b+a) ≤ 2*b^2 := by
    calc a*(b+a) ≤ b*(b+b) := by gcongr
         _ = _ := by ring
  change 1 / ((↑(j+1) : ℝ) * b) ≤ 2/a - 2/b
  rw [← hbb]
  field_simp
  apply le_of_mul_le_mul_right (a := b+a) _ (by positivity)
  nlinarith [congrArg (fun z : ℝ => 2*b^2*z) hd]

lemma weights_base : (∑ j ∈ Icc 1 5, w j) + 2 / Real.sqrt 5 ≤ 8/3 := by
  have h2 : (141/100 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h3 : (173/100 : ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h5 : (223/100 : ℝ) ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by norm_num
  have hset : Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) := by decide
  rw [hset]
  have i2 := inv_anti₀ (by norm_num : (0:ℝ) < 141/100) h2
  have i3 := inv_anti₀ (by norm_num : (0:ℝ) < 173/100) h3
  have i5 := inv_anti₀ (by norm_num : (0:ℝ) < 223/100) h5
  norm_num [w, h4, div_eq_mul_inv]
  linarith

lemma weights_le (B : ℕ) : (∑ j ∈ Icc 1 B, w j) ≤ 8/3 := by
  have H (m : ℕ) (hm : 5 ≤ m) : (∑ j ∈ Icc 1 m, w j) + 2 / Real.sqrt m ≤ 8/3 := by
    induction m, hm using Nat.le_induction with
    | base => exact weights_base
    | succ m hm ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ m+1)]
      linarith [weight_step m (by omega)]
  let M := max 5 B
  have hsum : (∑ j ∈ Icc 1 B, w j) ≤ ∑ j ∈ Icc 1 M, w j := by
    apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (le_max_right _ _))
    intro j _ _; unfold w; positivity
  linarith [H M (le_max_left _ _), show 0 ≤ 2/Real.sqrt M by positivity]

lemma count_le (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ n, P n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x^2*y^3) (B : ℕ) :
    (Nat.count P (B+1) : ℝ) ≤ (8/3) * Real.sqrt B := by
  let top := fun y : ℕ => Nat.sqrt (B / y^3)
  let values := fun y : ℕ => (Icc 1 (top y)).image (fun x => x^2*y^3)
  have cover : (range (B+1)).filter P ⊆ (Icc 1 B).biUnion values := by
    intro n hn
    obtain ⟨hnB, hnP⟩ := mem_filter.mp hn
    obtain ⟨x,y,hx,hy,rfl⟩ := hp n hnP
    have hB : x^2*y^3 ≤ B := Nat.lt_succ_iff.mp (mem_range.mp hnB)
    have hY : y ≤ y^3 := Nat.le_self_pow (by decide) y
    have hYB := (Nat.le_mul_of_pos_left (y^3) (by positivity : 0 < x^2)).trans hB
    refine mem_biUnion.mpr ⟨y, mem_Icc.mpr ⟨hy, hY.trans hYB⟩, mem_image.mpr ⟨x, ?_, rfl⟩⟩
    exact mem_Icc.mpr ⟨hx, Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (by positivity)).mpr hB)⟩
  have hnat : Nat.count P (B+1) ≤ ∑ y ∈ Icc 1 B, top y := by
    rw [Nat.count_eq_card_filter_range]
    refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum ?_))
    intro y _
    simpa [values] using (card_image_le (s := Icc 1 (top y)) (f := fun x => x^2*y^3))
  have hreal : (Nat.count P (B+1) : ℝ) ≤ ∑ y ∈ Icc 1 B, (top y : ℝ) := by exact_mod_cast hnat
  apply hreal.trans
  calc ∑ y ∈ Icc 1 B, (top y : ℝ) ≤ ∑ y ∈ Icc 1 B, Real.sqrt B * w y := by
         apply sum_le_sum
         intro y hy
         have hy' : 0 < y := (mem_Icc.mp hy).1
         have hnat' : (top y)^2 * y^3 ≤ B := (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.le_sqrt'.mp le_rfl)
         have hsq : (top y : ℝ)^2 * (y : ℝ)^3 ≤ B := by exact_mod_cast hnat'
         have hsqrt : (Real.sqrt y)^2 = y := Real.sq_sqrt (by positivity)
         have hcast : (0 : ℝ) < y := by exact_mod_cast hy'
         rw [w, mul_one_div, le_div_iff₀ (by positivity)]
         apply Real.le_sqrt_of_sq_le
         calc ((top y : ℝ) * ((y : ℝ) * Real.sqrt y))^2
             = (top y : ℝ)^2 * (y : ℝ)^2 * (Real.sqrt y)^2 := by ring
           _ ≤ _ := by rw [hsqrt]; linarith
       _ = Real.sqrt B * ∑ y ∈ Icc 1 B, w y := (mul_sum ..).symm
       _ ≤ _ := by rw [mul_comm (8/3 : ℝ)]; gcongr; exact weights_le B

theorem disproof (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ n, P n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x^2*y^3) :
    ¬ ∃ k : ℝ, 0.139485 ≤ k ∧ k < 0.139486 ∧
      IsEquivalent atTop (fun n : ℕ => (Nat.nth P (n-1) : ℝ)) (fun n : ℕ => k * n^2) := by
  rintro ⟨k,hk₀,hk₁,he⟩
  have hh := he.isLittleO.bound (by norm_num : (0 : ℝ) < 1/1000)
  obtain ⟨n, hn, hnpos⟩ := (hh.and (eventually_ge_atTop 1)).exists
  let z := Nat.nth P (n-1)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change ‖(z : ℝ) - k * (n : ℝ)^2‖ ≤ (1/1000) * ‖k * (n : ℝ)^2‖ at hn
  have hkpos : 0 < k := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ k * (n:ℝ)^2), abs_le] at hn
  have hz : 0 < z := by
    have : 0 < k*(n:ℝ)^2 := by positivity
    have : 0 < (z:ℝ) := by linarith [hn.1]
    exact_mod_cast this
  have hindex : ∀ hf : (Set.ofPred P).Finite, n-1 < hf.toFinset.card := by
    intro hf
    by_contra! hl
    exact hz.ne' (Nat.nth_of_card_le hf hl)
  have hcount : Nat.count P (z+1) = n := (Nat.count_nth_succ hindex).trans (by omega)
  have hs := count_le P hp z
  rw [hcount] at hs
  have hscaled := mul_self_le_mul_self hn'.le hs
  have hzsq := Real.sq_sqrt (Nat.cast_nonneg z)
  have hupper := mul_lt_mul_of_pos_right hk₁ (by positivity : 0 < (n:ℝ)^2)
  nlinarith [hn.2]

end SquarefulCount

open OMA.S_oeis_a192636 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192636.main) := by
  apply SquarefulCount.disproof mem
  intro n hn
  exact SquarefulCount.representation hn.1.1 hn.1.2
