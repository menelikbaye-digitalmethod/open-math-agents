import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1

/-!
Proof of `H1` for `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1.H3.R1.H3.R1`:
constructs a common rational forest weight `w : ℕ → ℚ` for eligible primes with `13` excluded
and verifies the product bound `< 2` for both 5-prime supports `{11,17,19,41,79}` and
`{11,17,19,53,79}` using a finite 6-coordinate smooth box up to `10000` plus a 6D geometric
projection-sum remainder.
(Related desk notes: #398439, #398544, #400538, #400895.)
-/

namespace FiveRepeatNo13

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B B_step B_anti two_mul_le)

private def eligible (p : ℕ) : Bool :=
  decide (7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ≠ 13) &&
    [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].all (fun d => decide (p = d ∨ p % d ≠ 0))

private def weight (p : ℕ) : ℚ :=
  match p with
  | 7 => 896 / 771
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
  | 163 => 656 / 651
  | 181 => 728 / 723
  | 193 => 776 / 771
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem eligible_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p % 6 = 1)
    (h5 : p % 5 ≠ 4) (h13 : p ≠ 13) : eligible p := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨h7, h6, h5, h13⟩, ?_⟩
  intro d hd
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
private theorem small_weights : ∀ p : Fin 201, eligible p.val →
    (1 + 1 / (p.val : ℚ) ≤ weight p.val) ∧
    weight p.val ≤ ((p.val : ℚ) + 1) / ((p.val : ℚ) - 1) ∧
    (1 + 1 / (p.val : ℚ)) * ((3002 : ℚ) / 3000) ≤ weight p.val := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem small_edges : ∀ c : Fin 201, eligible c.val → ∀ t : Fin 72,
    let p := (6 * t.val + 2) * c.val - 1
    p ≤ 3000 → eligible p → (1 + 1 / (c.val : ℚ)) * weight p ≤ weight c.val := by decide +kernel

private theorem weight_bounds {p : ℕ} (el : eligible p) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : 200 < p
  · rw [weight_large h]
    exact ⟨one_add_le_B (by omega), le_rfl⟩
  · have H := small_weights ⟨p, by omega⟩ el
    exact ⟨H.1, H.2.1⟩

private theorem weight_step {c p : ℕ} (cp : c.Prime) (cb : 7 ≤ c) (cm : c % 6 = 1)
    (cf : c % 5 ≠ 4) (c13 : c ≠ 13) (pp : p.Prime) (pb : 7 ≤ p) (pm : p % 6 = 1)
    (pf : p % 5 ≠ 4) (p13 : p ≠ 13) (div : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have ec := eligible_of_prime cp cb cm cf c13
  have ep := eligible_of_prime pp pb pm pf p13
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
    simpa using eq.symm
  have huB : u ≤ 429 := by
    nlinarith [Nat.sub_add_cancel cb, Nat.zero_le (c - 7),
      mul_nonneg (by omega : 0 ≤ c - 7) (Nat.zero_le u)]
  let t : Fin 72 := ⟨u / 6, by omega⟩
  have et : 6 * t.val + 2 = u := by dsimp [t]; omega
  have pe : (6 * t.val + 2) * c - 1 = p := by rw [et, mul_comm, ← hu]; omega
  have tab := small_edges ⟨c, by omega⟩ ec t
  dsimp only at tab
  rw [pe] at tab
  exact tab (by omega) ep

set_option maxHeartbeats 800000 in
private theorem geometric_sum {x : ℚ} (hx : 0 ≤ x) (hlt : x < 1) (n : ℕ) :
    ∀ (s : Finset ℕ) (a : ℕ), s.card = n → (∀ i ∈ s, a ≤ i) → ∑ i ∈ s, x ^ i ≤ x ^ a / (1 - x) := by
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
      _ = x ^ m / (1 - x) := by rw [pow_succ]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx hlt.le ham) (by linarith)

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
      have pos : 0 ≤ ∏ i ∈ G, (1 + x i) := Finset.prod_nonneg fun i hi => by have := hx i (g hi); linarith
      have step : (1 - (x t + ∑ i ∈ G, x i)) * (1 + x t) ≤ 1 - ∑ i ∈ G, x i := by
        nlinarith [mul_nonneg v s, sq_nonneg (x t)]
      rw [Finset.sum_insert ht, Finset.prod_insert ht, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right step pos).trans (ih g)
  have pos : 0 ≤ ∏ i ∈ F, (1 + x i) := Finset.prod_nonneg fun i hi => by have := hx i hi; linarith
  apply (le_div_iff₀ (by linarith : 0 < 1 - C)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith) pos).trans (main F (Finset.Subset.refl F))

private theorem product_of_projection_sums {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (α × β)) (u : α → ℚ) (v : β → ℚ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) :
    ∑ t ∈ F, u t.1 * v t.2 ≤
      (∑ a ∈ F.image Prod.fst, u a) * (∑ b ∈ F.image Prod.snd, v b) := by
  have sub : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd :=
    fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht, mem_image_of_mem _ ht⟩
  calc
    _ ≤ ∑ t ∈ F.image Prod.fst ×ˢ F.image Prod.snd, u t.1 * v t.2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => mul_nonneg (hu _) (hv _))
    _ = _ := by rw [Finset.sum_mul_sum, Finset.sum_product]

private theorem pair_sum (F : Finset (ℕ × ℕ)) {x y : ℚ} (xp : 0 ≤ x) (xl : x < 1)
    (yp : 0 ≤ y) (yl : y < 1) :
    ∑ a ∈ F, x ^ a.1 * y ^ a.2 ≤ (1 / (1 - x)) * (1 / (1 - y)) := by
  have hx := geometric_sum xp xl (F.image Prod.fst).card (F.image Prod.fst) 0 rfl (fun _ _ => Nat.zero_le _)
  have hy := geometric_sum yp yl (F.image Prod.snd).card (F.image Prod.snd) 0 rfl (fun _ _ => Nat.zero_le _)
  simp only [pow_zero] at hx hy
  have h := product_of_projection_sums F (fun i => x ^ i) (fun i => y ^ i)
    (fun _ => pow_nonneg xp _) (fun _ => pow_nonneg yp _)
  exact h.trans (mul_le_mul hx hy (sum_nonneg fun _ _ => pow_nonneg yp _) (by positivity))

private abbrev Index := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

private def cell (x : ℕ) (v : Index) : ℕ :=
  2 ^ (v.1.1.1 + 1) * 11 ^ v.1.1.2 * 17 ^ v.1.2.1 * 19 ^ v.1.2.2 * x ^ v.2.1 * 79 ^ v.2.2

private def mass (x : ℕ) : ℚ :=
  (11 / 10 : ℚ) * (17 / 16) * (19 / 18) * ((x : ℚ) / ((x : ℚ) - 1)) * (79 / 78)

private theorem six_form {p x : ℕ} (hp : Odd p) (hx : x = 41 ∨ x = 53)
    (h : ∀ d : ℕ, d.Prime → d ∣ p + 1 → d = 2 ∨ d ∈ ({11, 17, 19, x, 79} : Finset ℕ)) :
    ∃ v : Index, p + 1 = cell x v := by
  classical
  let s : Finset ℕ := {2, 11, 17, 19, x, 79}
  let f := (p + 1).factorization
  have h0 : p + 1 ≠ 0 := by omega
  have sub : (p + 1).primeFactors ⊆ s := by
    intro d hd
    obtain ⟨dp, dd, _⟩ := Nat.mem_primeFactors.mp hd
    simpa [s] using h d dp dd
  have eq : (∏ q ∈ (p + 1).primeFactors, q ^ f q) = ∏ q ∈ s, q ^ f q := by
    apply Finset.prod_subset sub
    intro q _ hnq
    have zero : f q = 0 := by
      by_contra hh
      exact hnq (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hh)
    simp [zero]
  have hd : 2 ∣ p + 1 := by obtain ⟨v, hv⟩ := hp; exact ⟨v + 1, by omega⟩
  have pos : 1 ≤ f 2 := (Nat.prime_two.pow_dvd_iff_le_factorization h0).mp (by simpa using hd)
  refine ⟨(((f 2 - 1, f 11), (f 17, f 19)), (f x, f 79)), ?_⟩
  have eq2 := (Nat.prod_primeFactors_pow_factorization h0).trans eq
  rcases hx with rfl | rfl
  · dsimp only [s] at eq2
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton] at eq2
    dsimp only [cell]
    rw [Nat.sub_add_cancel pos]
    exact eq2.trans (by ring)
  · dsimp only [s] at eq2
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton] at eq2
    dsimp only [cell]
    rw [Nat.sub_add_cancel pos]
    exact eq2.trans (by ring)

private theorem total (F : Finset Index) {x : ℕ} (hx : x = 41 ∨ x = 53) :
    ∑ v ∈ F, (1 : ℚ) / (cell x v) ≤ mass x := by
  rcases hx with rfl | rfl
  · let f1 := fun a : ℕ × ℕ => (1 / 2 : ℚ) ^ a.1 * (1 / 11 : ℚ) ^ a.2
    let f2 := fun b : ℕ × ℕ => (1 / 17 : ℚ) ^ b.1 * (1 / 19 : ℚ) ^ b.2
    let g1 := fun u : (ℕ × ℕ) × (ℕ × ℕ) => f1 u.1 * f2 u.2
    let g2 := fun w : ℕ × ℕ => (1 / 41 : ℚ) ^ w.1 * (1 / 79 : ℚ) ^ w.2
    have top := product_of_projection_sums F g1 g2
      (fun _ => by dsimp [g1, f1, f2]; positivity) (fun _ => by dsimp [g2]; positivity)
    have mid := product_of_projection_sums (F.image Prod.fst) f1 f2
      (fun _ => by dsimp [f1]; positivity) (fun _ => by dsimp [f2]; positivity)
    have p1 := pair_sum ((F.image Prod.fst).image Prod.fst)
      (x := 1 / 2) (y := 1 / 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p2 := pair_sum ((F.image Prod.fst).image Prod.snd)
      (x := 1 / 17) (y := 1 / 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p3 := pair_sum (F.image Prod.snd)
      (x := 1 / 41) (y := 1 / 79) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have m12 := mid.trans (mul_le_mul p1 p2
      (sum_nonneg fun _ _ => by dsimp [f2]; positivity) (by norm_num))
    have all := top.trans (mul_le_mul m12 p3
      (sum_nonneg fun _ _ => by dsimp [g2]; positivity) (by norm_num))
    have eq (v : Index) : (1 : ℚ) / cell 41 v = (1 / 2) * (g1 v.1 * g2 v.2) := by
      simp only [cell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, g1, g2, f1, f2, div_pow, one_pow]
      ring
    simp_rw [eq]
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left all (by norm_num : (0 : ℚ) ≤ 1 / 2)).trans
    unfold mass
    norm_num
  · let f1 := fun a : ℕ × ℕ => (1 / 2 : ℚ) ^ a.1 * (1 / 11 : ℚ) ^ a.2
    let f2 := fun b : ℕ × ℕ => (1 / 17 : ℚ) ^ b.1 * (1 / 19 : ℚ) ^ b.2
    let g1 := fun u : (ℕ × ℕ) × (ℕ × ℕ) => f1 u.1 * f2 u.2
    let g2 := fun w : ℕ × ℕ => (1 / 53 : ℚ) ^ w.1 * (1 / 79 : ℚ) ^ w.2
    have top := product_of_projection_sums F g1 g2
      (fun _ => by dsimp [g1, f1, f2]; positivity) (fun _ => by dsimp [g2]; positivity)
    have mid := product_of_projection_sums (F.image Prod.fst) f1 f2
      (fun _ => by dsimp [f1]; positivity) (fun _ => by dsimp [f2]; positivity)
    have p1 := pair_sum ((F.image Prod.fst).image Prod.fst)
      (x := 1 / 2) (y := 1 / 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p2 := pair_sum ((F.image Prod.fst).image Prod.snd)
      (x := 1 / 17) (y := 1 / 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p3 := pair_sum (F.image Prod.snd)
      (x := 1 / 53) (y := 1 / 79) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have m12 := mid.trans (mul_le_mul p1 p2
      (sum_nonneg fun _ _ => by dsimp [f2]; positivity) (by norm_num))
    have all := top.trans (mul_le_mul m12 p3
      (sum_nonneg fun _ _ => by dsimp [g2]; positivity) (by norm_num))
    have eq (v : Index) : (1 : ℚ) / cell 53 v = (1 / 2) * (g1 v.1 * g2 v.2) := by
      simp only [cell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, g1, g2, f1, f2, div_pow, one_pow]
      ring
    simp_rw [eq]
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left all (by norm_num : (0 : ℚ) ≤ 1 / 2)).trans
    unfold mass
    norm_num

private theorem grid_bound {α : Type*} [DecidableEq α] (T U : Finset α)
    (w cap cost : α → ℚ) (totalCost : ℚ)
    (total_le : ∀ F : Finset α, ∑ v ∈ F, cost v ≤ totalCost)
    (nonneg : ∀ v ∈ T, 1 ≤ w v) (cap_lo : ∀ v ∈ U, 1 ≤ cap v)
    (inside : ∀ v ∈ T, v ∈ U → w v ≤ cap v)
    (outside : ∀ v ∈ T, v ∉ U → w v - 1 ≤ 3 * cost v)
    (small : 3 * (totalCost - ∑ v ∈ U, cost v) < 1) :
    ∏ v ∈ T, w v ≤ (∏ v ∈ U, cap v) / (1 - 3 * (totalCost - ∑ v ∈ U, cost v)) := by
  classical
  let A := T.filter fun v => v ∈ U
  let B := T.filter fun v => v ∉ U
  have sub (v) (h : v ∈ A) := (mem_filter.mp h).2
  have i1 : (∏ v ∈ A, w v) ≤ ∏ v ∈ U, cap v := by
    apply (prod_le_prod (s := A) (fun v hv => zero_le_one.trans (nonneg v (mem_filter.mp hv).1))
      (fun v hv => inside v (mem_filter.mp hv).1 (sub v hv))).trans
    exact prod_le_prod_of_subset_of_one_le sub
      (fun v hv => zero_le_one.trans (cap_lo v (sub v hv))) (fun v hv _ => cap_lo v hv)
  have dis : Disjoint B U := disjoint_left.mpr (fun _ h e => (mem_filter.mp h).2 e)
  have costs := total_le (B ∪ U)
  rw [sum_union dis] at costs
  have mx : ∑ v ∈ B, (w v - 1) ≤ 3 * (totalCost - ∑ v ∈ U, cost v) := by
    have h := sum_le_sum (s := B) (fun v hv => outside v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
    rw [← mul_sum] at h
    linarith
  have i2 := prod_bound_by_sum B (fun v => w v - 1)
    (fun v hv => sub_nonneg.mpr (nonneg v (mem_filter.mp hv).1)) mx small
  simp only [add_sub_cancel] at i2
  rw [← prod_filter_mul_prod_filter_not T (fun v => v ∈ U) w]
  change (∏ v ∈ A, w v) * (∏ v ∈ B, w v) ≤ _
  simpa only [mul_one_div] using mul_le_mul i1 i2
    (prod_nonneg fun v hv => zero_le_one.trans (nonneg v (mem_filter.mp hv).1))
    (prod_nonneg fun v hv => zero_le_one.trans (cap_lo v hv))

private def exps (a K m : ℕ) : List ℕ :=
  (List.range 15).takeWhile fun i => decide (m * a ^ i ≤ K)

private def cells (x K : ℕ) : Finset Index :=
  ((exps 2 K 2).flatMap fun i =>
    let b := 2 ^ (i + 1)
    (exps 11 K b).flatMap fun j =>
      let c := b * 11 ^ j
      (exps 17 K c).flatMap fun k =>
        let d := c * 17 ^ k
        (exps 19 K d).flatMap fun l =>
          let e := d * 19 ^ l
          (exps x K e).flatMap fun u =>
            (exps 79 K (e * x ^ u)).map fun v => (((i, j), (k, l)), (u, v))).toFinset

private def slotCap (x : ℕ) (v : Index) : ℚ :=
  let p := cell x v - 1
  if eligible p then max 1 (weight p) else 1

private def delta (x : ℕ) (U : Finset Index) : ℚ :=
  3 * (mass x - ∑ v ∈ U, (1 : ℚ) / cell x v)

private def leading (x : ℕ) : ℚ :=
  (1 + (1 : ℚ) / 2 ^ 25) * (4 / 3) *
    ((1 + 1 / (11 : ℚ) ^ 2) * (1 + 1 / (17 : ℚ) ^ 2) * (1 + 1 / (19 : ℚ) ^ 2) *
      (1 + 1 / (x : ℚ) ^ 2) * (1 + 1 / (79 : ℚ) ^ 2))

private def checked (x K : ℕ) : Bool :=
  let U := cells x K
  let d := delta x U
  decide (d < 1 ∧ leading x * (∏ v ∈ U, slotCap x v) < 2 * (1 - d))

private theorem slot_ge_one (x : ℕ) (v : Index) : 1 ≤ slotCap x v := by
  simp only [slotCap]
  split <;> [exact le_max_left ..; exact le_rfl]

private theorem root_tail {x p : ℕ} (v : Index) (ep : eligible p) (pb : 7 ≤ p)
    (form : p + 1 = cell x v) :
    weight p - 1 ≤ 3 * ((1 : ℚ) / cell x v) := by
  have pq : (7 : ℚ) ≤ p := by exact_mod_cast pb
  have b : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 1 + 3 / ((p : ℚ) + 1) := by
    field_simp [(show (0 : ℚ) < p - 1 by linarith), (show (0 : ℚ) < p + 1 by linarith)]
    nlinarith
  have eqc : (cell x v : ℚ) = (p : ℚ) + 1 := by exact_mod_cast form.symm
  rw [eqc, mul_one_div]
  linarith [(weight_bounds ep).2]

private theorem support_product {x K : ℕ} (hx : x = 41 ∨ x = 53) (ok : checked x K)
    (L : Finset ℕ)
    (roots : ∀ p ∈ L, eligible p ∧ 7 ≤ p ∧ ∃ v : Index, p + 1 = cell x v) :
    leading x * (∏ p ∈ L, weight p) < 2 := by
  classical
  let U := cells x K
  let d := delta x U
  have checked' : d < 1 ∧ leading x * (∏ v ∈ U, slotCap x v) < 2 * (1 - d) := by
    simpa only [checked, U, d, decide_eq_true_eq] using ok
  have ex : ∀ p, ∃ v : Index, p ∈ L → p + 1 = cell x v := by
    intro p
    by_cases hp : p ∈ L
    · obtain ⟨v, f⟩ := (roots p hp).2.2
      exact ⟨v, fun _ => f⟩
    · exact ⟨(((0, 0), (0, 0)), (0, 0)), fun h => (hp h).elim⟩
  choose g form using ex
  let F := L.image g
  let w := fun v => weight (cell x v - 1)
  have eqp {p} (hp : p ∈ L) : cell x (g p) - 1 = p := by have := form p hp; omega
  have bij : (∏ v ∈ F, w v) = (∏ p ∈ L, weight p) := by
    dsimp only [F]
    rw [prod_image (by
      intro p hp q hq eq
      have f := form p hp
      rw [eq, ← form q hq] at f
      omega)]
    exact prod_congr rfl (fun p hp => by simp [w, eqp hp])
  have cap := grid_bound F U w (slotCap x) (fun v => (1 : ℚ) / cell x v) (mass x)
    (fun A => total A hx)
    (by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      simp only [w, eqp hp]
      exact (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / p)).trans (weight_bounds (roots p hp).1).1)
    (fun v _ => slot_ge_one x v)
    (by
      intro v hv _
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      obtain ⟨el, _, _⟩ := roots p hp
      simp only [w, slotCap, eqp hp, if_pos el]
      exact le_max_right ..)
    (by
      intro v hv _
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      simpa only [w, eqp hp] using root_tail (g p) (roots p hp).1 (roots p hp).2.1 (form p hp))
    checked'.1
  rw [bij] at cap
  change _ ≤ (∏ v ∈ U, slotCap x v) / (1 - d) at cap
  have hlead0 : 0 ≤ leading x := by unfold leading; positivity
  have b := mul_le_mul_of_nonneg_left cap hlead0
  apply lt_of_le_of_lt b
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (by linarith [checked'.1])).mpr checked'.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
private theorem cert_41 : checked 41 10000 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
private theorem cert_53 : checked 53 10000 := by decide +kernel

end FiveRepeatNo13

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro S hS
  refine ⟨FiveRepeatNo13.weight, ?_, ?_, ?_⟩
  · intro q hq h7 h6 h5 h13
    exact (FiveRepeatNo13.weight_bounds (FiveRepeatNo13.eligible_of_prime hq h7 h6 h5 h13)).1
  · intro q p hq q7 q6 q5 q13 hp p7 p6 p5 p13 hdiv
    exact FiveRepeatNo13.weight_step hq q7 q6 q5 q13 hp p7 p6 p5 p13 hdiv
  · intro L hL
    rcases hS with rfl | rfl
    · have hbound := FiveRepeatNo13.support_product (x := 41) (K := 10000) (Or.inl rfl)
        FiveRepeatNo13.cert_41 L (fun p hp => by
          obtain ⟨pp, p7, p6, p5, p13, hsup⟩ := hL p hp
          exact ⟨FiveRepeatNo13.eligible_of_prime pp p7 p6 p5 p13, p7,
            FiveRepeatNo13.six_form (pp.odd_of_ne_two (by omega)) (Or.inl rfl) hsup⟩)
      have hlead : (1 + (1 : ℚ) / 2 ^ 25) * (4 / 3) *
          (∏ q ∈ ({11, 17, 19, 41, 79} : Finset ℕ), (1 + 1 / (q : ℚ) ^ 2)) =
          FiveRepeatNo13.leading 41 := by
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_singleton]
        unfold FiveRepeatNo13.leading
        ring
      simpa only [hlead] using hbound
    · have hbound := FiveRepeatNo13.support_product (x := 53) (K := 10000) (Or.inr rfl)
        FiveRepeatNo13.cert_53 L (fun p hp => by
          obtain ⟨pp, p7, p6, p5, p13, hsup⟩ := hL p hp
          exact ⟨FiveRepeatNo13.eligible_of_prime pp p7 p6 p5 p13, p7,
            FiveRepeatNo13.six_form (pp.odd_of_ne_two (by omega)) (Or.inr rfl) hsup⟩)
      have hlead : (1 + (1 : ℚ) / 2 ^ 25) * (4 / 3) *
          (∏ q ∈ ({11, 17, 19, 53, 79} : Finset ℕ), (1 + 1 / (q : ℚ) ^ 2)) =
          FiveRepeatNo13.leading 53 := by
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_singleton]
        unfold FiveRepeatNo13.leading
        ring
      simpa only [hlead] using hbound
