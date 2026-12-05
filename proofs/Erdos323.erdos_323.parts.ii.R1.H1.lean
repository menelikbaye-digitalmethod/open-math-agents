import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1
import Mathlib

/-!
# Erdős Problem 323 (ii), Binary Case (m = 2, k ≥ 3)

-- Credit: @carterleffen

We prove `OMA.R_Erdos323_erdos_323_parts_ii_R1.H1`: for every integer `k > 2`,
the number `Erdos323.f k 2 x` of integers `n ≤ x` representable as a sum of two
nonnegative `k`-th powers satisfies `x ^ (2 / k) =O[atTop] f k 2 x`.

## Proof Overview

1. **Cauchy-Schwarz reduction:** Restricting to pairs `(a, b) ∈ [1, B]^2` with
   `B = ⌊(x / 2) ^ (1 / k)⌋`, Cauchy-Schwarz reduces the problem to proving
   `N_k^{(0)}(B) = O_k(B^2)`, where `N_k^{(0)}(B)` counts strictly ordered
   nontrivial solutions `1 ≤ x < y ≤ z < w ≤ B` of `w^k + x^k = y^k + z^k`.
2. **The case `k = 3` (Wooley 1995):** Using the cubic identity
   `h (3 (v₁ - v₂ + v₃ + h)^2 + h^2) = 12 v₁ v₂ v₃` with `h = y + z - w - x > 0`,
   `v₁ = w + x`, `v₂ = z - x`, `v₃ = w - z`, divisor splitting and a unified
   elementary dyadic Pell-type bound for `X^2 - D Y^2 = N` yield
   `N_3^{(0)}(B) ≪ B^(11/6) = o(B^2)`.
3. **The case `k ≥ 4` (elementary Browning-Heath-Brown + p-adic determinant method):**
   Setting `v₁ = z - x`, `v₂ = z + x`, the odd square-free kernel `ξ = ξ(v₁)`
   divides `w^k - y^k`. Covering by `≤ k^(ω(ξ))` CRT lattices and applying 2D
   Gauss lattice reduction yields a curve `F(r, s) = p(r) - q(s) = 0`.
   Irreducibility follows elementarily from Ehrenfeucht's weighted-degree argument
   when `a₁^k ≠ a₂^k`, and from projective smoothness outside a finite critical
   set `Λ_k` (plus absence of linear factors and UFD factorization in `ℤ[r][s]`)
   when `a₁^k = a₂^k`. Since `q'(s) > 0` never vanishes at any solution, a
   purely elementary square-box `p`-adic determinant method over `ℤ / p^E ℤ`
   with `k^2 + k` Bertrand primes gives `N_k^{(0)}(X) ≪_k X^(23/12) = o(X^2)`.
-/

namespace Erdos323Binary

open Filter Asymptotics Finset Polynomial

/- ### Section 1: Cauchy-Schwarz Reduction -/

/-- Strictly ordered nontrivial solutions `1 ≤ x < y ≤ z < w ≤ B` of `w^k + x^k = y^k + z^k`. -/
def Nontriv (k B : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (((Icc 1 B ×ˢ Icc 1 B) ×ˢ Icc 1 B) ×ˢ Icc 1 B).image
    (fun t => (t.1.1.1, t.1.1.2, t.1.2, t.2)) |>.filter
    (fun q => q.1 < q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      q.2.2.2 ^ k + q.1 ^ k = q.2.1 ^ k + q.2.2.1 ^ k)

lemma mem_nontriv {k B : ℕ} {x y z w : ℕ} :
    (x, y, z, w) ∈ Nontriv k B ↔
      1 ≤ x ∧ x ≤ B ∧ 1 ≤ y ∧ y ≤ B ∧ 1 ≤ z ∧ z ≤ B ∧ 1 ≤ w ∧ w ≤ B ∧
      x < y ∧ y ≤ z ∧ z < w ∧ w ^ k + x ^ k = y ^ k + z ^ k := by
  simp only [Nontriv, mem_filter, mem_image, mem_product, mem_Icc, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b, c, d, ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, rfl, rfl, rfl, rfl⟩, h1, h2, h3, h4⟩
    exact ⟨ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, h1, h2, h3, h4⟩
  · rintro ⟨hx1, hx2, hy1, hy2, hz1, hz2, hw1, hw2, h1, h2, h3, h4⟩
    exact ⟨⟨x, y, z, w, ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨hz1, hz2⟩⟩, ⟨hw1, hw2⟩⟩,
      rfl, rfl, rfl, rfl⟩, h1, h2, h3, h4⟩

/-- Energy count `E_k(B) = #{(a, b, c, d) ∈ [1, B]^4 : a^k + b^k = c^k + d^k}`. -/
def Energy (k B : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B)).filter
    (fun p => p.1.1 ^ k + p.1.2 ^ k = p.2.1 ^ k + p.2.2 ^ k)

/-- Splitting energy into trivial (`≤ 2 B^2`) and nontrivial (`≤ 8 * Nontriv`) quadruples. -/
lemma energy_card_le (k B : ℕ) (hk : 1 ≤ k) :
    (Energy k B).card ≤ 2 * B ^ 2 + 8 * (Nontriv k B).card := by
  let S := Icc 1 B ×ˢ Icc 1 B
  let Triv1 : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := S.image (fun p => (p, p))
  let Triv2 : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := S.image (fun p => (p, (p.2, p.1)))
  let maps : Fin 8 → (ℕ × ℕ × ℕ × ℕ) → ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ![fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1)),
      fun q => ((q.1, q.2.2.2), (q.2.2.1, q.2.1)),
      fun q => ((q.2.2.2, q.1), (q.2.1, q.2.2.1)),
      fun q => ((q.2.2.2, q.1), (q.2.2.1, q.2.1)),
      fun q => ((q.2.1, q.2.2.1), (q.1, q.2.2.2)),
      fun q => ((q.2.1, q.2.2.1), (q.2.2.2, q.1)),
      fun q => ((q.2.2.1, q.2.1), (q.1, q.2.2.2)),
      fun q => ((q.2.2.1, q.2.1), (q.2.2.2, q.1))]
  let NImg : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    Finset.univ.biUnion (fun i : Fin 8 => (Nontriv k B).image (maps i))
  have hsub : Energy k B ⊆ (Triv1 ∪ Triv2) ∪ NImg := by
    intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hmem
    simp only [Energy, mem_filter, mem_product, mem_Icc] at hmem
    rcases hmem with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, heq⟩
    by_cases htriv : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
    · refine mem_union_left _ ?_
      rcases htriv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_union_left _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨mem_Icc.mpr ha, mem_Icc.mpr hb⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨mem_Icc.mpr ha, mem_Icc.mpr hb⟩, rfl⟩)
    · refine mem_union_right _ ?_
      have hk0 : k ≠ 0 := by omega
      have hpow_lt : ∀ u v : ℕ, u ^ k < v ^ k ↔ u < v := fun u v =>
        Nat.pow_lt_pow_iff_left hk0
      have hpow_eq : ∀ u v : ℕ, u ^ k = v ^ k ↔ u = v := fun u v =>
        ⟨fun h => Nat.pow_left_injective hk0 h, fun h => h ▸ rfl⟩
      -- Helper to close membership in NImg given ordered quadruple
      have hmem_of : ∀ (x y z w : ℕ), (x, y, z, w) ∈ Nontriv k B →
          (((a = x ∧ b = w) ∨ (a = w ∧ b = x)) ∧ ((c = y ∧ d = z) ∨ (c = z ∧ d = y))) ∨
          (((a = y ∧ b = z) ∨ (a = z ∧ b = y)) ∧ ((c = x ∧ d = w) ∨ (c = w ∧ d = x))) →
          ((a, b), (c, d)) ∈ NImg := by
        intro x y z w hnt hcases
        simp only [NImg, mem_biUnion, mem_univ, true_and, mem_image]
        rcases hcases with ⟨⟨ha1, hb1⟩ | ⟨ha1, hb1⟩, ⟨hc1, hd1⟩ | ⟨hc1, hd1⟩⟩ |
                           ⟨⟨ha1, hb1⟩ | ⟨ha1, hb1⟩, ⟨hc1, hd1⟩ | ⟨hc1, hd1⟩⟩
        · exact ⟨0, (x, y, z, w), hnt, by simp [maps, ha1, hb1, hc1, hd1]⟩
        · exact ⟨1, (x, y, z, w), hnt, by simp [maps, ha1, hb1, hc1, hd1]⟩
        · exact ⟨2, (x, y, z, w), hnt, by simp [maps, ha1, hb1, hc1, hd1]⟩
        · exact ⟨3, (x, y, z, w), hnt, by simp [maps, ha1, hb1, hc1, hd1]⟩
        · exact ⟨4, (x, y, z, w), hnt, by simp [maps, ha1, hb1, hc1, hd1]⟩
        · exact ⟨5, (x, y, z, w), hnt, by simp [maps, ha1, hb1, hc1, hd1]⟩
        · exact ⟨6, (x, y, z, w), hnt, by simp [maps, ha1, hb1, hc1, hd1]⟩
        · exact ⟨7, (x, y, z, w), hnt, by simp [maps, ha1, hb1, hc1, hd1]⟩
      let x1 := min a b
      let w1 := max a b
      let y1 := min c d
      let z1 := max c d
      have hab_eq : x1 ^ k + w1 ^ k = a ^ k + b ^ k := by
        rcases le_total a b with h | h <;> simp [x1, w1, h, add_comm]
      have hcd_eq : y1 ^ k + z1 ^ k = c ^ k + d ^ k := by
        rcases le_total c d with h | h <;> simp [y1, z1, h, add_comm]
      have hsum : x1 ^ k + w1 ^ k = y1 ^ k + z1 ^ k := by omega
      have hx1 : 1 ≤ x1 ∧ x1 ≤ B := by simp [x1]; omega
      have hw1 : 1 ≤ w1 ∧ w1 ≤ B := by simp [w1]; omega
      have hy1 : 1 ≤ y1 ∧ y1 ≤ B := by simp [y1]; omega
      have hz1 : 1 ≤ z1 ∧ z1 ≤ B := by simp [z1]; omega
      have hab_cases : (a = x1 ∧ b = w1) ∨ (a = w1 ∧ b = x1) := by
        rcases le_total a b with h | h <;> simp [x1, w1, h]
      have hcd_cases : (c = y1 ∧ d = z1) ∨ (c = z1 ∧ d = y1) := by
        rcases le_total c d with h | h <;> simp [y1, z1, h]
      have hne_wz : w1 ≠ z1 := by
        intro hwz
        have hpow_xy : x1 ^ k = y1 ^ k := by rw [hwz] at hsum; omega
        have hxy : x1 = y1 := (hpow_eq x1 y1).mp hpow_xy
        omega
      rcases lt_or_gt_of_ne hne_wz with hw_lt | hz_lt
      · -- w1 < z1, so y1 < x1 ≤ w1 < z1
        have hpow_wz : w1 ^ k < z1 ^ k := (hpow_lt w1 z1).mpr hw_lt
        have hpow_yx : y1 ^ k < x1 ^ k := by omega
        have hyx : y1 < x1 := (hpow_lt y1 x1).mp hpow_yx
        have hxw : x1 ≤ w1 := min_le_max
        refine hmem_of y1 x1 w1 z1 ?_ (Or.inr ⟨hab_cases, hcd_cases⟩)
        rw [mem_nontriv]
        exact ⟨hy1.1, hy1.2, hx1.1, hx1.2, hw1.1, hw1.2, hz1.1, hz1.2, hyx, hxw, hw_lt, by omega⟩
      · -- z1 < w1, so x1 < y1 ≤ z1 < w1
        have hpow_zw : z1 ^ k < w1 ^ k := (hpow_lt z1 w1).mpr hz_lt
        have hpow_xy : x1 ^ k < y1 ^ k := by omega
        have hxy : x1 < y1 := (hpow_lt x1 y1).mp hpow_xy
        have hyz : y1 ≤ z1 := min_le_max
        refine hmem_of x1 y1 z1 w1 ?_ (Or.inl ⟨hab_cases, hcd_cases⟩)
        rw [mem_nontriv]
        exact ⟨hx1.1, hx1.2, hy1.1, hy1.2, hz1.1, hz1.2, hw1.1, hw1.2, hxy, hyz, hz_lt, by omega⟩
  calc (Energy k B).card
      ≤ ((Triv1 ∪ Triv2) ∪ NImg).card := card_le_card hsub
    _ ≤ (Triv1 ∪ Triv2).card + NImg.card := card_union_le _ _
    _ ≤ Triv1.card + Triv2.card + ∑ i : Fin 8, ((Nontriv k B).image (maps i)).card := by
        gcongr
        · exact card_union_le _ _
        · exact card_biUnion_le
    _ ≤ S.card + S.card + ∑ _i : Fin 8, (Nontriv k B).card := by
        gcongr
        · exact card_image_le
        · exact card_image_le
        · exact card_image_le
    _ = 2 * B ^ 2 + 8 * (Nontriv k B).card := by
        have hS : S.card = B ^ 2 := by simp [S, Nat.card_Icc, sq]
        simp [hS]
        ring

/-- Cauchy-Schwarz reduction: `Nontriv k B = O_k(B^2)` implies `x^(2/k) =O[atTop] f k 2 x`. -/
lemma reduction_to_nontriv (k : ℕ) (hk : 2 < k)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ, 1 ≤ B → ((Nontriv k B).card : ℝ) ≤ C * (B : ℝ) ^ 2) :
    (fun (x : ℕ) ↦ (x : ℝ) ^ ((2 : ℝ) / (k : ℝ))) =O[atTop]
      (fun (x : ℕ) ↦ (Erdos323.f k 2 x : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hbound
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  refine IsBigO.of_bound (16 * (2 + 8 * C)) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * 2 ^ k)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]
  set r : ℝ := ((x : ℝ) / 2) ^ ((k : ℝ)⁻¹) with hr_def
  have hr0 : 0 ≤ r := by positivity
  set B : ℕ := ⌊r⌋₊ with hB_def
  have h2le : (2 : ℝ) ≤ r := by
    have h1 : (2 : ℝ) ^ k ≤ (x : ℝ) / 2 := by
      have hxR : (2 * 2 ^ k : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    have h2 : ((2 : ℝ) ^ k) ^ ((k : ℝ)⁻¹) ≤ ((x : ℝ) / 2) ^ ((k : ℝ)⁻¹) := by
      gcongr
    have h3 : ((2 : ℝ) ^ k) ^ ((k : ℝ)⁻¹) = 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp [hk0]
    linarith
  have hB1 : 1 ≤ B := by
    have : 2 ≤ B := Nat.le_floor h2le
    omega
  have hBk : 2 * B ^ k ≤ x := by
    have h1 : (B : ℝ) ≤ r := Nat.floor_le hr0
    have h2 : (B : ℝ) ^ k ≤ r ^ k := by gcongr
    have h3 : r ^ k = (x : ℝ) / 2 :=
      Real.rpow_inv_natCast_pow (by positivity) hk0
    rw [h3] at h2
    have h4 : (2 * (B : ℝ) ^ k) ≤ (x : ℝ) := by linarith
    exact_mod_cast h4
  -- Image of [1, B]^2 under (a, b) ↦ a^k + b^k lies inside the counted set for f k 2 x
  let S := Icc 1 B ×ˢ Icc 1 B
  let φ : ℕ × ℕ → ℕ := fun p => p.1 ^ k + p.2 ^ k
  let T := S.image φ
  have hsub : (T : Set ℕ) ⊆ {n : ℕ | n ≤ x ∧ ∃ (v : Fin 2 → ℕ), n = ∑ i, v i ^ k} := by
    intro n hn
    simp only [T, S, coe_image, Set.mem_image, mem_coe, mem_product, mem_Icc] at hn
    obtain ⟨⟨a, b⟩, ⟨⟨_, ha⟩, ⟨_, hb⟩⟩, rfl⟩ := hn
    refine ⟨?_, ![a, b], ?_⟩
    · have ha' : a ^ k ≤ B ^ k := Nat.pow_le_pow_left ha k
      have hb' : b ^ k ≤ B ^ k := Nat.pow_le_pow_left hb k
      simp only [φ]
      omega
    · simp [φ, Fin.sum_univ_two]
  have hfin : {n : ℕ | n ≤ x ∧ ∃ (v : Fin 2 → ℕ), n = ∑ i, v i ^ k}.Finite :=
    (Set.finite_Iic x).subset fun _ hn => hn.1
  have hTf : T.card ≤ Erdos323.f k 2 x := by
    have h := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at h
    exact h
  -- Representation counts and Cauchy-Schwarz
  let rep : ℕ → ℕ := fun n => (S.filter (fun p => φ p = n)).card
  have hsum_rep : ∑ n ∈ T, rep n = B ^ 2 := by
    have h1 : ∑ n ∈ T, (S.filter (fun p => φ p = n)).card = S.card := by
      rw [← card_biUnion]
      · congr 1
        ext p
        simp only [mem_biUnion, mem_filter, T, mem_image]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro hp; exact ⟨φ p, ⟨p, hp, rfl⟩, hp, rfl⟩
      · intro n1 _ n2 _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_filter] at hp1 hp2
        exact hne (hp1.2.symm.trans hp2.2)
    have hS : S.card = B ^ 2 := by simp [S, Nat.card_Icc, sq]
    simpa [rep, hS] using h1
  have hsum_sq : ∑ n ∈ T, (rep n) ^ 2 = (Energy k B).card := by
    have h1 : Energy k B = T.biUnion (fun n => S.filter (fun p => φ p = n) ×ˢ S.filter (fun p => φ p = n)) := by
      ext ⟨p, q⟩
      simp only [Energy, mem_filter, mem_biUnion, mem_product, S, T, φ, mem_image]
      constructor
      · rintro ⟨⟨hp, hq⟩, heq⟩
        exact ⟨p.1 ^ k + p.2 ^ k, ⟨p, hp, rfl⟩, ⟨hp, rfl⟩, ⟨hq, heq.symm⟩⟩
      · rintro ⟨n, _, ⟨hp, hpn⟩, ⟨hq, hqn⟩⟩
        exact ⟨⟨hp, hq⟩, hpn.trans hqn.symm⟩
    rw [h1, card_biUnion]
    · refine sum_congr rfl fun n _ => ?_
      simp [rep, sq]
    · intro n1 _ n2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro pq hpq1 hpq2
      simp only [mem_product, mem_filter] at hpq1 hpq2
      exact hne (hpq1.1.2.symm.trans hpq2.1.2)
  have hCS : (∑ n ∈ T, (rep n : ℝ)) ^ 2 ≤ (T.card : ℝ) * ∑ n ∈ T, ((rep n : ℝ)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun n => (rep n : ℝ))
    simpa using h
  have hsum_repR : ∑ n ∈ T, (rep n : ℝ) = (B : ℝ) ^ 2 := by exact_mod_cast hsum_rep
  have hsum_sqR : ∑ n ∈ T, ((rep n : ℝ)) ^ 2 = ((Energy k B).card : ℝ) := by exact_mod_cast hsum_sq
  rw [hsum_repR, hsum_sqR] at hCS
  have hE : ((Energy k B).card : ℝ) ≤ (2 + 8 * C) * (B : ℝ) ^ 2 := by
    have hE1 : ((Energy k B).card : ℝ) ≤ 2 * (B : ℝ) ^ 2 + 8 * ((Nontriv k B).card : ℝ) := by
      exact_mod_cast energy_card_le k B (by omega)
    have hNt := hC B hB1
    nlinarith
  have hBpos : (0 : ℝ) < (B : ℝ) ^ 2 := by positivity
  have hB2_le : (B : ℝ) ^ 2 ≤ (2 + 8 * C) * (Erdos323.f k 2 x : ℝ) := by
    have hTle : (T.card : ℝ) ≤ (Erdos323.f k 2 x : ℝ) := by exact_mod_cast hTf
    have h1 : ((B : ℝ) ^ 2) ^ 2 ≤ (Erdos323.f k 2 x : ℝ) * ((2 + 8 * C) * (B : ℝ) ^ 2) :=
      calc ((B : ℝ) ^ 2) ^ 2 ≤ (T.card : ℝ) * ((Energy k B).card : ℝ) := hCS
        _ ≤ (Erdos323.f k 2 x : ℝ) * ((2 + 8 * C) * (B : ℝ) ^ 2) := by
          gcongr
    nlinarith
  -- Relate x^(2/k) to B^2
  have hxr : (x : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≤ 16 * (B : ℝ) ^ 2 := by
    have hrlt : r < (B : ℝ) + 1 := Nat.lt_floor_add_one r
    have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have hrle : r ≤ 2 * (B : ℝ) := by linarith
    have hr2 : r ^ (2 : ℝ) ≤ (2 * (B : ℝ)) ^ (2 : ℝ) := by gcongr
    have hpow_r : r ^ (2 : ℝ) = ((x : ℝ) / 2) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [hr_def, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have hpow_2 : (2 : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≤ 4 := by
      have hle2 : (2 : ℝ) / (k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hkpos]
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      calc (2 : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hle2
        _ = 4 := by norm_num
    have hdiv : ((x : ℝ) / 2) ^ ((2 : ℝ) / (k : ℝ)) =
        (x : ℝ) ^ ((2 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ ((2 : ℝ) / (k : ℝ)) :=
      Real.div_rpow (Nat.cast_nonneg x) (by norm_num) _
    have hr2' : (x : ℝ) ^ ((2 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≤ 4 * (B : ℝ) ^ 2 := by
      rw [← hdiv, ← hpow_r]
      calc r ^ (2 : ℝ) ≤ (2 * (B : ℝ)) ^ (2 : ℝ) := hr2
        _ = 4 * (B : ℝ) ^ 2 := by rw [Real.rpow_two]; ring
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by positivity
    rw [div_le_iff₀ hpos2] at hr2'
    nlinarith
  nlinarith

/- ### Section 2: Elementary Arithmetic Helpers -/

/-- For any `c ≥ 1` and `ε > 0`, a multiplicative function bounded on prime powers `p^e` by
`c * (e + 1)` is bounded by `C * n ^ ε`. -/
lemma prod_primeFactors_pow_bound (c : ℝ) (hc : 1 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∏ p ∈ n.primeFactors, (c * ((n.factorization p : ℝ) + 1)) ≤ C * (n : ℝ) ^ ε := by
  -- For any prime p and e ≥ 1, c * (e + 1) / p^(e * ε) ≤ 1 once p is sufficiently large.
  -- More concretely, choose P0 such that for all p ≥ P0 and e ≥ 1, c * (e + 1) ≤ p^(e * ε).
  -- Using 1 + x ≤ exp x: (p^ε)^e = exp(e * ε * log p) ≥ 1 + e * ε * log p + (e * ε * log p)^2 / 2.
  -- In fact exp(e * ε * log p) ≥ e * (ε * log p) ≥ 2 * c * e ≥ c * (e + 1) once ε * log p ≥ 2 * c!
  set M : ℝ := max 2 (Real.exp (2 * c / ε)) with hM_def
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  -- For each prime p ≥ 2 and e ≥ 1, bound c * (e + 1) / p^(e * ε) uniformly:
  -- Using x ≤ exp x: e * ε * log 2 ≤ exp(e * ε * log 2) = 2^(e * ε) ≤ p^(e * ε),
  -- so c * (e + 1) / p^(e * ε) ≤ 2 * c * e / (e * ε * log 2) = 2 * c / (ε * log 2).
  let B : ℝ := max 1 (2 * c / (ε * Real.log 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hsmall : ∀ p e : ℕ, 2 ≤ p → 1 ≤ e →
      c * ((e : ℝ) + 1) / ((p : ℝ) ^ e) ^ ε ≤ B := by
    intro p e hp he
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    have hpe : (2 : ℝ) ^ (e * ε) ≤ ((p : ℝ) ^ e) ^ ε := by
      rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hp2 (by positivity)
    have hexp : (e : ℝ) * ε * Real.log 2 ≤ (2 : ℝ) ^ ((e : ℝ) * ε) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := Real.add_one_le_exp (Real.log 2 * ((e : ℝ) * ε))
      linarith
    have hden_pos : 0 < ((p : ℝ) ^ e) ^ ε := by positivity
    rw [div_le_iff₀ hden_pos]
    calc c * ((e : ℝ) + 1) ≤ 2 * c * (e : ℝ) := by nlinarith
      _ = (2 * c / (ε * Real.log 2)) * ((e : ℝ) * ε * Real.log 2) := by
          field_simp
      _ ≤ B * ((e : ℝ) * ε * Real.log 2) := by
          gcongr
          exact le_max_right _ _
      _ ≤ B * (2 : ℝ) ^ ((e : ℝ) * ε) := by gcongr
      _ ≤ B * ((p : ℝ) ^ e) ^ ε := by gcongr
  have hlarge : ∀ p e : ℕ, M ≤ (p : ℝ) → 1 ≤ e →
      c * ((e : ℝ) + 1) / ((p : ℝ) ^ e) ^ ε ≤ 1 := by
    intro p e hpM he
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hM_pos hpM
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    have hlogp : 2 * c / ε ≤ Real.log (p : ℝ) := by
      have h1 : Real.exp (2 * c / ε) ≤ (p : ℝ) := le_trans (le_max_right _ _) hpM
      calc 2 * c / ε = Real.log (Real.exp (2 * c / ε)) := (Real.log_exp _).symm
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos _) h1
    have hden_pos : 0 < ((p : ℝ) ^ e) ^ ε := by positivity
    rw [div_le_iff₀ hden_pos, one_mul]
    have hpow_eq : ((p : ℝ) ^ e) ^ ε = Real.exp (Real.log (p : ℝ) * ((e : ℝ) * ε)) := by
      rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos]
    rw [hpow_eq]
    have h1 := Real.add_one_le_exp (Real.log (p : ℝ) * ((e : ℝ) * ε))
    have h2 : 2 * c * (e : ℝ) ≤ Real.log (p : ℝ) * ((e : ℝ) * ε) := by
      have h3 : 2 * c ≤ Real.log (p : ℝ) * ε := by rwa [div_le_iff₀ hε] at hlogp
      nlinarith
    nlinarith
  let N0 : ℕ := ⌊M⌋₊
  refine ⟨B ^ (N0 + 1), by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hfact : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    symm
    rw [← Nat.support_factorization, ← Finsupp.prod, Nat.prod_factorization_pow_eq_self hn0]
  have hnrpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε := by
    conv_lhs => rw [hfact]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine prod_congr rfl fun p _ => ?_
    simp
  rw [hnrpow]
  have hpos_prod : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε :=
    prod_pos fun p hp => by
      have hp' := Nat.pos_of_mem_primeFactors hp
      positivity
  rw [← div_le_iff₀ hpos_prod, ← Finset.prod_div_distrib]
  let S_small := n.primeFactors.filter (fun p => p ≤ N0)
  let S_large := n.primeFactors.filter (fun p => ¬ p ≤ N0)
  have hsplit : ∏ p ∈ n.primeFactors, (c * ((n.factorization p : ℝ) + 1)) /
        ((p : ℝ) ^ n.factorization p) ^ ε =
      (∏ p ∈ S_small, (c * ((n.factorization p : ℝ) + 1)) / ((p : ℝ) ^ n.factorization p) ^ ε) *
      (∏ p ∈ S_large, (c * ((n.factorization p : ℝ) + 1)) / ((p : ℝ) ^ n.factorization p) ^ ε) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit]
  have h1 : ∏ p ∈ S_large, (c * ((n.factorization p : ℝ) + 1)) /
      ((p : ℝ) ^ n.factorization p) ^ ε ≤ 1 := by
    refine prod_le_one (fun p hp => by positivity) (fun p hp => ?_)
    simp only [S_large, mem_filter] at hp
    have hMle : M ≤ (p : ℝ) := by
      have : N0 + 1 ≤ p := by omega
      have hlt : M < (N0 : ℝ) + 1 := Nat.lt_floor_add_one M
      have hcast : (N0 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have he1 : 1 ≤ n.factorization p := by
      have hp' : p ∈ n.factorization.support := by rw [Nat.support_factorization]; exact hp.1
      have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp'
      omega
    exact hlarge p (n.factorization p) hMle he1
  have h2 : ∏ p ∈ S_small, (c * ((n.factorization p : ℝ) + 1)) /
      ((p : ℝ) ^ n.factorization p) ^ ε ≤ B ^ S_small.card := by
    calc ∏ p ∈ S_small, (c * ((n.factorization p : ℝ) + 1)) /
            ((p : ℝ) ^ n.factorization p) ^ ε
        ≤ ∏ _p ∈ S_small, B := by
          refine prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
          simp only [S_small, mem_filter] at hp
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp.1).two_le
          have he1 : 1 ≤ n.factorization p := by
            have hp' : p ∈ n.factorization.support := by rw [Nat.support_factorization]; exact hp.1
            have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp'
            omega
          exact hsmall p (n.factorization p) hp2 he1
      _ = B ^ S_small.card := by simp
  have hcard : S_small.card ≤ N0 + 1 := by
    have hsub : S_small ⊆ range (N0 + 1) := by
      intro p hp
      simp only [S_small, mem_filter] at hp
      exact mem_range.mpr (by omega)
    exact (card_le_card hsub).trans (by simp)
  have h3 : B ^ S_small.card ≤ B ^ (N0 + 1) :=
    pow_le_pow_right₀ hB1 hcard
  have hnonneg : 0 ≤ ∏ p ∈ S_small, (c * ((n.factorization p : ℝ) + 1)) /
      ((p : ℝ) ^ n.factorization p) ^ ε := prod_nonneg fun _ _ => by positivity
  nlinarith

/-- Elementary divisor bound: `τ(n) ≤ C * n ^ ε`. -/
lemma divisors_card_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC0, hC⟩ := prod_primeFactors_pow_bound 1 le_rfl ε hε
  refine ⟨C, hC0, fun n hn => ?_⟩
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors (by omega)
  rw [hcard, Nat.cast_prod]
  simpa using hC n hn

/-- Elementary prime-factor bound: `k ^ ω(n) ≤ C * n ^ ε`. -/
lemma pow_omega_bound (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (k : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC0, hC⟩ := prod_primeFactors_pow_bound (k : ℝ) (by exact_mod_cast hk) ε hε
  refine ⟨C, hC0, fun n hn => ?_⟩
  calc (k : ℝ) ^ n.primeFactors.card
      = ∏ _p ∈ n.primeFactors, (k : ℝ) := by simp
    _ ≤ ∏ p ∈ n.primeFactors, ((k : ℝ) * ((n.factorization p : ℝ) + 1)) := by
        refine prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
        have h1 : (1 : ℝ) ≤ (n.factorization p : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (n.factorization p : ℝ) := Nat.cast_nonneg _
          linarith
        nlinarith
    _ ≤ C * (n : ℝ) ^ ε := hC n hn

/-- Odd square-free kernel `ξ(n) = ∏_{p ∣ n, p ≠ 2} p`. -/
def oddSqfreeKernel (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≠ 2), p

lemma oddSqfreeKernel_pos (n : ℕ) : 1 ≤ oddSqfreeKernel n := by
  unfold oddSqfreeKernel
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)

lemma oddSqfreeKernel_dvd (n : ℕ) : oddSqfreeKernel n ∣ n := by
  by_cases hn : n = 0
  · subst hn; exact dvd_zero _
  unfold oddSqfreeKernel
  have hfact : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization, ← Finsupp.prod, Nat.prod_factorization_pow_eq_self hn]
  have hprod : ∏ p ∈ n.primeFactors.filter (· ≠ 2), p ∣
      ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    calc ∏ p ∈ n.primeFactors.filter (· ≠ 2), p
        ∣ ∏ p ∈ n.primeFactors.filter (· ≠ 2), p ^ n.factorization p := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
          have hmem := (mem_filter.mp hp).1
          have hpos : 1 ≤ n.factorization p := by
            have hp' : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
            have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp'
            omega
          exact dvd_pow_self p (by omega)
      _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  rwa [hfact] at hprod

lemma oddSqfreeKernel_odd (n : ℕ) : Odd (oddSqfreeKernel n) := by
  unfold oddSqfreeKernel
  rw [Nat.odd_iff]
  have h : ¬ 2 ∣ ∏ p ∈ n.primeFactors.filter (· ≠ 2), p := by
    intro h2
    obtain ⟨p, hp, h2p⟩ := Prime.exists_mem_finset_dvd Nat.prime_two.prime h2
    have hp' := mem_filter.mp hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p
    exact hp'.2 this.symm
  omega

lemma oddSqfreeKernel_squarefree (n : ℕ) : Squarefree (oddSqfreeKernel n) := by
  unfold oddSqfreeKernel
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have h1 : p ∣ ∏ q ∈ n.primeFactors.filter (· ≠ 2), q := dvd_trans (dvd_mul_left p p) hsq
  obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd h1
  have hq_prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
  subst hpeq
  have hmul : ∏ r ∈ n.primeFactors.filter (· ≠ 2), r =
      p * ∏ r ∈ (n.primeFactors.filter (· ≠ 2)).erase p, r := (Finset.mul_prod_erase _ _ hq).symm
  rw [hmul] at hsq
  have h2 : p ∣ ∏ r ∈ (n.primeFactors.filter (· ≠ 2)).erase p, r :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
  obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd h2
  have hr_mem := mem_erase.mp hr
  have hr_prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hr_mem.2).1
  have := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr
  exact hr_mem.1 this.symm

lemma oddSqfreeKernel_two_mul_ge_rad (n : ℕ) :
    ∏ p ∈ n.primeFactors, p ≤ 2 * oddSqfreeKernel n := by
  unfold oddSqfreeKernel
  by_cases h2 : 2 ∈ n.primeFactors
  · have hsplit : ∏ p ∈ n.primeFactors, p =
        (∏ p ∈ n.primeFactors.filter (· = 2), p) *
        (∏ p ∈ n.primeFactors.filter (· ≠ 2), p) :=
      (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    rw [hsplit]
    have hfilt : n.primeFactors.filter (· = 2) = {2} := by
      ext p
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ h2, h⟩⟩
    rw [hfilt, prod_singleton]
  · have hfilt : n.primeFactors.filter (· ≠ 2) = n.primeFactors :=
      Finset.filter_true_of_mem fun p hp heq => h2 (heq ▸ hp)
    rw [hfilt]
    omega

/-- Rankin + finite Euler product bound:
`∑_{n=1}^X ξ(n)^(-1/2) ≤ C * X^(1/2 + 1/60)`. -/
lemma sum_oddSqfreeKernel_inv_sqrt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Icc 1 X, ((oddSqfreeKernel n : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
        C * (X : ℝ) ^ ((1 / 2 : ℝ) + (1 / 60 : ℝ)) := by
  set ε : ℝ := 1 / 60 with hε_def
  have hε : 0 < ε := by positivity
  have hsumm : Summable (fun m : ℕ => ((m : ℝ) ^ (1 + ε))⁻¹) := by
    rw [Real.summable_nat_rpow_inv]
    linarith
  set S_inf : ℝ := ∑' m : ℕ, ((m : ℝ) ^ (1 + ε))⁻¹ with hS_inf_def
  have hS_inf_nonneg : 0 ≤ S_inf := tsum_nonneg fun m => by positivity
  refine ⟨Real.sqrt 2 * Real.exp (4 * S_inf), by positivity, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  -- Step 1: replace oddSqfreeKernel by full radical rad(n) = ∏_{p ∈ n.primeFactors} p
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_pos : ∀ n : ℕ, 1 ≤ rad n := fun n =>
    Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hstep1 : ∑ n ∈ Icc 1 X, ((oddSqfreeKernel n : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt 2 * ∑ n ∈ Icc 1 X, ((rad n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun n _ => ?_
    have hle : (rad n : ℝ) ≤ 2 * (oddSqfreeKernel n : ℝ) := by
      exact_mod_cast oddSqfreeKernel_two_mul_ge_rad n
    have hkpos : (0 : ℝ) < (oddSqfreeKernel n : ℝ) := by
      exact_mod_cast oddSqfreeKernel_pos n
    have hrpos : (0 : ℝ) < (rad n : ℝ) := by exact_mod_cast hrad_pos n
    have h1 : (2 * (oddSqfreeKernel n : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ ((rad n : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hrpos hle (by norm_num)
    have h2 : (2 * (oddSqfreeKernel n : ℝ)) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt 2)⁻¹ * ((oddSqfreeKernel n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hkpos.le, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow]
    rw [h2] at h1
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc ((oddSqfreeKernel n : ℝ)) ^ (-(1 / 2 : ℝ))
        = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * ((oddSqfreeKernel n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
          field_simp
      _ ≤ Real.sqrt 2 * ((rad n : ℝ)) ^ (-(1 / 2 : ℝ)) := by gcongr
  -- Step 2: Rankin's trick: 1 ≤ (X / n)^(1/2 + ε)
  let f : ℕ → ℝ := fun n => ((rad n : ℝ)) ^ (-(1 / 2 : ℝ)) * ((n : ℝ)) ^ (-((1 / 2 : ℝ) + ε))
  have hstep2 : ∑ n ∈ Icc 1 X, ((rad n : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
      (X : ℝ) ^ ((1 / 2 : ℝ) + ε) * ∑ n ∈ Icc 1 X, f n := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnX : n ≤ X := (mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle : (n : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤ (X : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hnX) (by positivity)
    have h1 : 1 ≤ (X : ℝ) ^ ((1 / 2 : ℝ) + ε) * (n : ℝ) ^ (-((1 / 2 : ℝ) + ε)) := by
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact hle
    have hrnonneg : 0 ≤ ((rad n : ℝ)) ^ (-(1 / 2 : ℝ)) := by positivity
    calc ((rad n : ℝ)) ^ (-(1 / 2 : ℝ))
        = ((rad n : ℝ)) ^ (-(1 / 2 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ((rad n : ℝ)) ^ (-(1 / 2 : ℝ)) *
            ((X : ℝ) ^ ((1 / 2 : ℝ) + ε) * (n : ℝ) ^ (-((1 / 2 : ℝ) + ε))) := by gcongr
      _ = (X : ℝ) ^ ((1 / 2 : ℝ) + ε) * f n := by simp only [f]; ring
  -- Step 3: Finite Euler product expansion
  let Pset : Finset ℕ := (Icc 1 X).filter Nat.Prime
  let g : ℕ → ℕ → ℝ := fun p e =>
    if e = 0 then 1 else ((p : ℝ)) ^ (-(1 / 2 : ℝ)) * ((p : ℝ) ^ e) ^ (-((1 / 2 : ℝ) + ε))
  have hf_eq_prod : ∀ n ∈ Icc 1 X, f n = ∏ p ∈ Pset, g p (n.factorization p) := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnX : n ≤ X := (mem_Icc.mp hn).2
    have hn0 : n ≠ 0 := by omega
    have hsub : n.primeFactors ⊆ Pset := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hple : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le, hple.trans hnX⟩, hpp⟩
    have hprod_eq : ∏ p ∈ Pset, g p (n.factorization p) =
        ∏ p ∈ n.primeFactors, g p (n.factorization p) := by
      symm
      refine Finset.prod_subset hsub fun p _ hpnot => ?_
      have hz : n.factorization p = 0 := by
        rw [← Nat.support_factorization] at hpnot
        exact Finsupp.notMem_support_iff.mp hpnot
      simp [g, hz]
    rw [hprod_eq]
    have h1 : ∏ p ∈ n.primeFactors, g p (n.factorization p) =
        (∏ p ∈ n.primeFactors, ((p : ℝ)) ^ (-(1 / 2 : ℝ))) *
        (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ (-((1 / 2 : ℝ) + ε))) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hne : n.factorization p ≠ 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.mem_support_iff.mp hp
      simp [g, hne]
    rw [h1]
    have hrad_rpow : ((rad n : ℝ)) ^ (-(1 / 2 : ℝ)) =
        ∏ p ∈ n.primeFactors, ((p : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      simp only [rad, Nat.cast_prod]
      exact (Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p) _).symm
    have hfact_n : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      symm
      rw [← Nat.support_factorization, ← Finsupp.prod, Nat.prod_factorization_pow_eq_self hn0]
    have hn_rpow : ((n : ℝ)) ^ (-((1 / 2 : ℝ) + ε)) =
        ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ (-((1 / 2 : ℝ) + ε)) := by
      conv_lhs => rw [hfact_n]
      rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
      refine prod_congr rfl fun p _ => ?_
      simp
    dsimp only [f]
    rw [hrad_rpow, hn_rpow]
  have hstep3 : ∑ n ∈ Icc 1 X, f n ≤
      ∏ p ∈ Pset, ∑ e ∈ range (X + 1), g p e := by
    rw [Finset.prod_sum]
    let ι : ℕ → (p : Pset) → ℕ := fun n p => n.factorization p.1
    have hmem_pi : ∀ n ∈ Icc 1 X, ι n ∈ Fintype.piFinset (fun _ : Pset => range (X + 1)) := by
      intro n hn
      rw [Fintype.mem_piFinset]
      intro ⟨p, hp⟩
      rw [mem_range]
      have hpp := (mem_filter.mp hp).2
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hnX : n ≤ X := (mem_Icc.mp hn).2
      have hpow : p ^ n.factorization p ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have h2 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
      have h3 : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
        Nat.pow_le_pow_left hpp.two_le _
      show n.factorization p < X + 1
      omega
    have hinj : Set.InjOn ι (Icc 1 X : Set ℕ) := by
      intro n1 hn1 n2 hn2 hEq
      have h1 : 1 ≤ n1 ∧ n1 ≤ X := mem_Icc.mp hn1
      have h2 : 1 ≤ n2 ∧ n2 ≤ X := mem_Icc.mp hn2
      refine Nat.eq_of_factorization_eq (by omega) (by omega) fun p => ?_
      by_cases hp : p ∈ Pset
      · exact congr_fun hEq ⟨p, hp⟩
      · have hnot : ∀ m : ℕ, 1 ≤ m → m ≤ X → m.factorization p = 0 := by
          intro m hm1 hmX
          by_contra hne
          have hmem : p ∈ m.primeFactors := by
            rw [← Nat.support_factorization]
            exact Finsupp.mem_support_iff.mpr hne
          have hpp := Nat.prime_of_mem_primeFactors hmem
          have hple := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hmem)
          exact hp (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le, hple.trans hmX⟩, hpp⟩)
        rw [hnot n1 h1.1 h1.2, hnot n2 h2.1 h2.2]
    calc ∑ n ∈ Icc 1 X, f n
        = ∑ n ∈ Icc 1 X, ∏ p ∈ Pset.attach, g p.1 (ι n p) := by
          refine sum_congr rfl fun n hn => ?_
          rw [hf_eq_prod n hn]
          exact (Finset.prod_attach Pset (fun p => g p (n.factorization p))).symm
      _ = ∑ φ ∈ (Icc 1 X).image ι, ∏ p ∈ Pset.attach, g p.1 (φ p) := by
          rw [Finset.sum_image (fun n1 hn1 n2 hn2 h => hinj hn1 hn2 h)]
      _ ≤ ∑ φ ∈ Fintype.piFinset (fun _ : Pset => range (X + 1)),
            ∏ p ∈ Pset.attach, g p.1 (φ p) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun φ _ _ => ?_
          · intro φ hφ
            obtain ⟨n, hn, rfl⟩ := mem_image.mp hφ
            exact hmem_pi n hn
          · refine prod_nonneg fun p _ => ?_
            simp only [g]
            split_ifs <;> positivity
      _ = ∑ φ ∈ Finset.pi Pset (fun _ => range (X + 1)),
            ∏ p ∈ Pset.attach, g p.1 (φ p.1 p.2) := by
          let e : ((p : Pset) → ℕ) ≃ ((p : ℕ) → p ∈ Pset → ℕ) :=
            { toFun := fun f p hp => f ⟨p, hp⟩
              invFun := fun f p => f p.1 p.2
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          refine Finset.sum_bij (fun φ _ => e φ) ?_ ?_ ?_ ?_
          · intro φ hφ
            rw [Finset.mem_pi]
            intro p hp
            exact (Fintype.mem_piFinset.mp hφ) ⟨p, hp⟩
          · intro φ1 _ φ2 _ h
            exact e.injective h
          · intro ψ hψ
            refine ⟨e.symm ψ, ?_, e.apply_symm_apply ψ⟩
            rw [Fintype.mem_piFinset]
            intro ⟨p, hp⟩
            exact (Finset.mem_pi.mp hψ) p hp
          · intro φ _; rfl
  -- Step 4: Bound each prime factor ∑_{e=0}^X g p e ≤ 1 + 4 * p^(-(1 + ε)) ≤ exp(4 * p^(-(1 + ε)))
  have hstep4 : ∏ p ∈ Pset, ∑ e ∈ range (X + 1), g p e ≤ Real.exp (4 * S_inf) := by
    have hfactor : ∀ p ∈ Pset, ∑ e ∈ range (X + 1), g p e ≤ Real.exp (4 * ((p : ℝ) ^ (1 + ε))⁻¹) := by
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [Finset.sum_range_succ']
      simp only [g, ↓reduceIte, Nat.succ_ne_zero]
      -- Bound ∑_{e=0}^{X-1} p^(-1/2) * (p^(e+1))^(-(1/2 + ε))
      set q : ℝ := (p : ℝ) ^ (-((1 / 2 : ℝ) + ε)) with hq_def
      have hq_nonneg : 0 ≤ q := by positivity
      have hq_le : q ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc q = (p : ℝ) ^ (-((1 / 2 : ℝ) + ε)) := rfl
          _ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
      have hq_lt1 : q < 1 := by
        have h2lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
          rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
          right
          exact Real.one_lt_rpow (by norm_num) (by norm_num)
        linarith
      have hterm : ∀ e : ℕ,
          ((p : ℝ)) ^ (-(1 / 2 : ℝ)) * ((p : ℝ) ^ (e + 1)) ^ (-((1 / 2 : ℝ) + ε)) =
          ((p : ℝ) ^ (1 + ε))⁻¹ * q ^ e := by
        intro e
        rw [hq_def, ← Real.rpow_natCast (p : ℝ) (e + 1), ← Real.rpow_mul hp_pos.le,
          ← Real.rpow_mul_natCast hp_pos.le, ← Real.rpow_add hp_pos, ← Real.rpow_neg hp_pos.le,
          ← Real.rpow_add hp_pos]
        congr 1
        push_cast
        ring
      have hgeom : ∑ e ∈ range X, ((p : ℝ)) ^ (-(1 / 2 : ℝ)) *
            ((p : ℝ) ^ (e + 1)) ^ (-((1 / 2 : ℝ) + ε)) ≤
          4 * ((p : ℝ) ^ (1 + ε))⁻¹ := by
        simp_rw [hterm, ← Finset.mul_sum]
        have hgs : ∑ e ∈ range X, q ^ e ≤ (1 - q)⁻¹ := by
          rw [geom_sum_eq (ne_of_lt hq_lt1)]
          have h1q : 0 < 1 - q := by linarith
          rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1q, inv_mul_cancel₀ h1q.ne']
          have : 0 ≤ q ^ X := pow_nonneg hq_nonneg X
          linarith
        have h4 : (1 - q)⁻¹ ≤ 4 := by
          have h2inv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
            have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
              norm_num
            nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))]
          have h1q : (1 / 4 : ℝ) ≤ 1 - q := by linarith
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
        have hp_inv_nonneg : 0 ≤ ((p : ℝ) ^ (1 + ε))⁻¹ := by positivity
        calc ((p : ℝ) ^ (1 + ε))⁻¹ * ∑ e ∈ range X, q ^ e
            ≤ ((p : ℝ) ^ (1 + ε))⁻¹ * (1 - q)⁻¹ := by gcongr
          _ ≤ ((p : ℝ) ^ (1 + ε))⁻¹ * 4 := by gcongr
          _ = 4 * ((p : ℝ) ^ (1 + ε))⁻¹ := mul_comm _ _
      calc ∑ e ∈ range X, ((p : ℝ)) ^ (-(1 / 2 : ℝ)) *
              ((p : ℝ) ^ (e + 1)) ^ (-((1 / 2 : ℝ) + ε)) + 1
          ≤ 4 * ((p : ℝ) ^ (1 + ε))⁻¹ + 1 := by linarith
        _ ≤ Real.exp (4 * ((p : ℝ) ^ (1 + ε))⁻¹) := Real.add_one_le_exp _
    calc ∏ p ∈ Pset, ∑ e ∈ range (X + 1), g p e
        ≤ ∏ p ∈ Pset, Real.exp (4 * ((p : ℝ) ^ (1 + ε))⁻¹) := by
          refine prod_le_prod (fun p _ => sum_nonneg fun e _ => ?_) hfactor
          simp only [g]; split_ifs <;> positivity
      _ = Real.exp (∑ p ∈ Pset, 4 * ((p : ℝ) ^ (1 + ε))⁻¹) := (Real.exp_sum _ _).symm
      _ = Real.exp (4 * ∑ p ∈ Pset, ((p : ℝ) ^ (1 + ε))⁻¹) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (4 * S_inf) := by
          gcongr
          exact Summable.sum_le_tsum Pset (fun _ _ => by positivity) hsumm
  calc ∑ n ∈ Icc 1 X, ((oddSqfreeKernel n : ℝ)) ^ (-(1 / 2 : ℝ))
      ≤ Real.sqrt 2 * ∑ n ∈ Icc 1 X, ((rad n : ℝ)) ^ (-(1 / 2 : ℝ)) := hstep1
    _ ≤ Real.sqrt 2 * ((X : ℝ) ^ ((1 / 2 : ℝ) + ε) * ∑ n ∈ Icc 1 X, f n) := by gcongr
    _ ≤ Real.sqrt 2 * ((X : ℝ) ^ ((1 / 2 : ℝ) + ε) * ∏ p ∈ Pset, ∑ e ∈ range (X + 1), g p e) := by
        gcongr
    _ ≤ Real.sqrt 2 * ((X : ℝ) ^ ((1 / 2 : ℝ) + ε) * Real.exp (4 * S_inf)) := by gcongr
    _ = Real.sqrt 2 * Real.exp (4 * S_inf) * (X : ℝ) ^ ((1 / 2 : ℝ) + (1 / 60 : ℝ)) := by ring

/-- Repeated Bertrand's postulate: for any `L ≥ 1` and `P ≥ 1`, there exist `L` strictly increasing
primes `p : Fin L → ℕ` with `P < p i ≤ 2^L * P`. -/
lemma bertrand_primes (L P : ℕ) (hP : 1 ≤ P) :
    ∃ p : Fin L → ℕ, (∀ i, Nat.Prime (p i)) ∧ StrictMono p ∧
      ∀ i, P < p i ∧ p i ≤ 2 ^ L * P := by
  induction L with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ L ih =>
    obtain ⟨p, hprime, hmono, hbound⟩ := ih
    let Q : ℕ := 2 ^ L * P
    have hQ : Q ≠ 0 := by positivity
    obtain ⟨q, hq_prime, hQ_lt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul Q hQ
    refine ⟨Fin.snoc p q, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hq_prime
      · simpa using hprime j
    · intro i j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hij; exact (lt_irrefl _ hij).elim
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact lt_of_le_of_lt (hbound i').2 hQ_lt
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
        · intro hij
          simp only [Fin.snoc_castSucc]
          exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        have hP_le_Q : P ≤ Q := by
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          exact Nat.le_mul_of_pos_left P this
        refine ⟨lt_of_le_of_lt hP_le_Q hQ_lt, ?_⟩
        calc q ≤ 2 * Q := hq_le
          _ = 2 ^ (L + 1) * P := by simp [Q, pow_succ]; ring
      · simp only [Fin.snoc_castSucc]
        refine ⟨(hbound j).1, (hbound j).2.trans ?_⟩
        have : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Nat.mul_le_mul_right P this


/- ### Section 3: Case k = 3 (Wooley 1995 + Binary Quadratic Bound) -/

/-- Number of square roots of `d` in `ZMod (p ^ e)` for an odd prime `p ∤ d`. -/
lemma card_sq_eq_mod_odd_prime_pow {p e d : ℕ} [NeZero (p ^ e)] (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) (hnd : ¬ p ∣ d) :
    (Finset.univ.filter (fun x : ZMod (p ^ e) => x ^ 2 = (d : ZMod (p ^ e)))).card ≤ 2 := by
  set S := Finset.univ.filter (fun x : ZMod (p ^ e) => x ^ 2 = (d : ZMod (p ^ e)))
  by_cases hne : S.Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hr2 : r ^ 2 = (d : ZMod (p ^ e)) := (mem_filter.mp hr).2
    have hsub : S ⊆ {r, -r} := by
      intro x hx
      have hx2 : x ^ 2 = (d : ZMod (p ^ e)) := (mem_filter.mp hx).2
      have hdiff : ((p ^ e : ℕ) : ℤ) ∣ ((x.val : ℤ) - (r.val : ℤ)) * ((x.val : ℤ) + (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; simp only [ZMod.natCast_zmod_val]; linear_combination hx2 - hr2
      have hnotboth : ¬ ((p : ℤ) ∣ ((x.val : ℤ) - (r.val : ℤ)) ∧ (p : ℤ) ∣ ((x.val : ℤ) + (r.val : ℤ))) := by
        rintro ⟨h1, h2⟩
        have hsum : (p : ℤ) ∣ 2 * (x.val : ℤ) := by
          have : 2 * (x.val : ℤ) = ((x.val : ℤ) - (r.val : ℤ)) + ((x.val : ℤ) + (r.val : ℤ)) := by ring
          rw [this]; exact dvd_add h1 h2
        have hcop : IsCoprime (p : ℤ) 2 := by
          have : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h =>
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
          exact_mod_cast this.isCoprime
        have hpx : (p : ℤ) ∣ (x.val : ℤ) := hcop.dvd_of_dvd_mul_left hsum
        have hxd : ((p ^ e : ℕ) : ℤ) ∣ ((x.val : ℤ) ^ 2 - (d : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [hx2]
        have hpd_sub : (p : ℤ) ∣ ((x.val : ℤ) ^ 2 - (d : ℤ)) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) hxd
        have hpd : (p : ℤ) ∣ (d : ℤ) := by
          have : (d : ℤ) = (x.val : ℤ) ^ 2 - ((x.val : ℤ) ^ 2 - (d : ℤ)) := by ring
          rw [this]; exact dvd_sub (dvd_trans hpx (dvd_pow_self _ (by norm_num))) hpd_sub
        exact hnd (Int.natCast_dvd_natCast.mp hpd)
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      have hcop_or : IsCoprime ((p ^ e : ℕ) : ℤ) ((x.val : ℤ) - (r.val : ℤ)) ∨
          IsCoprime ((p ^ e : ℕ) : ℤ) ((x.val : ℤ) + (r.val : ℤ)) := by
        rcases not_and_or.mp hnotboth with h | h
        · left; simpa [Nat.cast_pow] using (hpZ.coprime_iff_not_dvd.mpr h).pow_left (m := e)
        · right; simpa [Nat.cast_pow] using (hpZ.coprime_iff_not_dvd.mpr h).pow_left (m := e)
      simp only [mem_insert, mem_singleton]
      rcases hcop_or with hc | hc
      · right
        have h0 : ((((x.val : ℤ) + (r.val : ℤ)) : ℤ) : ZMod (p ^ e)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc.dvd_of_dvd_mul_left hdiff)
        rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val] at h0
        exact eq_neg_of_add_eq_zero_left h0
      · left
        have h0 : ((((x.val : ℤ) - (r.val : ℤ)) : ℤ) : ZMod (p ^ e)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc.dvd_of_dvd_mul_right hdiff)
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val] at h0
        exact sub_eq_zero.mp h0
    exact (card_le_card hsub).trans card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Number of square roots of odd `d` in `ZMod (2 ^ e)` is at most `4`. -/
lemma card_sq_eq_mod_two_pow {e d : ℕ} [NeZero (2 ^ e)] (he : 1 ≤ e) (hnd : ¬ 2 ∣ d) :
    (Finset.univ.filter (fun x : ZMod (2 ^ e) => x ^ 2 = (d : ZMod (2 ^ e)))).card ≤ 4 := by
  set S := Finset.univ.filter (fun x : ZMod (2 ^ e) => x ^ 2 = (d : ZMod (2 ^ e)))
  by_cases he1 : e = 1
  · subst he1
    exact (card_le_univ S).trans (by simp)
  have he2 : 2 ≤ e := by omega
  by_cases hne : S.Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hr2 : r ^ 2 = (d : ZMod (2 ^ e)) := (mem_filter.mp hr).2
    let half : ZMod (2 ^ e) := ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e))
    have h2half : (2 : ZMod (2 ^ e)) * half = 0 := by
      have hmul : 2 * 2 ^ (e - 1) = 2 ^ e := by
        conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
      have hcast : ((2 * 2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) = 0 := by rw [hmul]; simp
      simpa [half, Nat.cast_mul] using hcast
    have hodd_root : ∀ z : ZMod (2 ^ e), z ^ 2 = (d : ZMod (2 ^ e)) → ¬ (2 : ℤ) ∣ (z.val : ℤ) := by
      intro z hz2 h2z
      have hzd : ((2 ^ e : ℕ) : ℤ) ∣ ((z.val : ℤ) ^ 2 - (d : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [hz2]
      have h2d_sub : (2 : ℤ) ∣ ((z.val : ℤ) ^ 2 - (d : ℤ)) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self 2 (by omega))) hzd
      have h2d : (2 : ℤ) ∣ (d : ℤ) := by
        have : (d : ℤ) = (z.val : ℤ) ^ 2 - ((z.val : ℤ) ^ 2 - (d : ℤ)) := by ring
        rw [this]; exact dvd_sub (dvd_trans h2z (dvd_pow_self _ (by norm_num))) h2d_sub
      exact hnd (Int.natCast_dvd_natCast.mp h2d)
    have hr_odd := hodd_root r hr2
    have hsub : S ⊆ {r, r + half, -r, -r + half} := by
      intro x hx
      have hx2 : x ^ 2 = (d : ZMod (2 ^ e)) := (mem_filter.mp hx).2
      have hx_odd := hodd_root x hx2
      have hdiff : ((2 ^ e : ℕ) : ℤ) ∣ ((x.val : ℤ) - (r.val : ℤ)) * ((x.val : ℤ) + (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; simp only [ZMod.natCast_zmod_val]; linear_combination hx2 - hr2
      obtain ⟨u, hu⟩ : (2 : ℤ) ∣ ((x.val : ℤ) - (r.val : ℤ)) := by omega
      obtain ⟨v, hv⟩ : (2 : ℤ) ∣ ((x.val : ℤ) + (r.val : ℤ)) := by omega
      have hnot4 : ¬ ((2 : ℤ) ∣ u ∧ (2 : ℤ) ∣ v) := by
        rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        exact hr_odd ⟨b - a, by omega⟩
      have h2e : ((2 ^ e : ℕ) : ℤ) = 4 * ((2 ^ (e - 2) : ℕ) : ℤ) := by
        have : 2 ^ e = 4 * 2 ^ (e - 2) := by
          conv_lhs => rw [show e = (e - 2) + 2 by omega, pow_add, mul_comm]; norm_num
        exact_mod_cast this
      have h2em1 : ((2 ^ (e - 1) : ℕ) : ℤ) = 2 * ((2 ^ (e - 2) : ℕ) : ℤ) := by
        have : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
          conv_lhs => rw [show e - 1 = (e - 2) + 1 by omega, pow_succ, mul_comm]
        exact_mod_cast this
      have h4div : ((2 ^ (e - 2) : ℕ) : ℤ) ∣ u * v := by
        have h1 : 4 * ((2 ^ (e - 2) : ℕ) : ℤ) ∣ 4 * (u * v) := by
          rw [← h2e]; convert hdiff using 1; rw [hu, hv]; ring
        exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp h1
      have h2Z : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      have hdiv_em1 : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ ((x.val : ℤ) - (r.val : ℤ)) ∨
          ((2 ^ (e - 1) : ℕ) : ℤ) ∣ ((x.val : ℤ) + (r.val : ℤ)) := by
        rcases not_and_or.mp hnot4 with hu_odd | hv_odd
        · right
          have hc : IsCoprime ((2 ^ (e - 2) : ℕ) : ℤ) u := by
            simpa [Nat.cast_pow] using (h2Z.coprime_iff_not_dvd.mpr hu_odd).pow_left (m := e - 2)
          rw [hv, h2em1]; exact mul_dvd_mul_left 2 (hc.dvd_of_dvd_mul_left h4div)
        · left
          have hc : IsCoprime ((2 ^ (e - 2) : ℕ) : ℤ) v := by
            simpa [Nat.cast_pow] using (h2Z.coprime_iff_not_dvd.mpr hv_odd).pow_left (m := e - 2)
          rw [hu, h2em1]; exact mul_dvd_mul_left 2 (hc.dvd_of_dvd_mul_right h4div)
      have hmul_half : ∀ k : ℤ, (k : ZMod (2 ^ e)) * half = 0 ∨ (k : ZMod (2 ^ e)) * half = half := by
        intro k
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · left
          push_cast
          calc ((m : ZMod (2 ^ e)) + (m : ZMod (2 ^ e))) * half
              = (m : ZMod (2 ^ e)) * ((2 : ZMod (2 ^ e)) * half) := by ring
            _ = 0 := by rw [h2half, mul_zero]
        · right
          push_cast
          calc ((2 : ZMod (2 ^ e)) * (m : ZMod (2 ^ e)) + 1) * half
              = (m : ZMod (2 ^ e)) * ((2 : ZMod (2 ^ e)) * half) + half := by ring
            _ = half := by rw [h2half, mul_zero, zero_add]
      simp only [mem_insert, mem_singleton]
      rcases hdiv_em1 with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hcast : x - r = (k : ZMod (2 ^ e)) * half := by
          have := congr_arg (Int.cast (R := ZMod (2 ^ e))) hk
          push_cast at this; simpa [half, mul_comm] using this
        rcases hmul_half k with h0 | h1
        · left; rw [h0] at hcast; exact sub_eq_zero.mp hcast
        · right; left; rw [h1] at hcast; linear_combination hcast
      · have hcast : x + r = (k : ZMod (2 ^ e)) * half := by
          have := congr_arg (Int.cast (R := ZMod (2 ^ e))) hk
          push_cast at this; simpa [half, mul_comm] using this
        rcases hmul_half k with h0 | h1
        · right; right; left; rw [h0] at hcast; exact eq_neg_of_add_eq_zero_left hcast
        · right; right; right; rw [h1] at hcast; linear_combination hcast
    calc S.card ≤ ({r, r + half, -r, -r + half} : Finset (ZMod (2 ^ e))).card := card_le_card hsub
      _ ≤ 4 := by
        refine (card_insert_le _ _).trans ?_
        have h3 : ({r + half, -r, -r + half} : Finset (ZMod (2 ^ e))).card ≤ 3 :=
          (card_insert_le _ _).trans (by have := card_le_two (a := -r) (b := -r + half); omega)
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Number of square roots of `0` in `ZMod p` for a prime `p` is `≤ 1`. -/
lemma card_sq_eq_zero_mod_prime {p d : ℕ} [NeZero p] (hp : p.Prime) (hd : p ∣ d) :
    (Finset.univ.filter (fun x : ZMod p => x ^ 2 = (d : ZMod p))).card ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hd
  have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = (d : ZMod p)) ⊆ {0} := by
    intro x hx
    have hx2 : x ^ 2 = 0 := by rw [← hd0]; exact (mem_filter.mp hx).2
    exact mem_singleton.mpr (sq_eq_zero_iff.mp hx2)
  exact (card_le_card hsub).trans (by simp)

lemma card_sq_eq_congr {m1 m2 d : ℕ} [NeZero m1] [NeZero m2] (h : m1 = m2) :
    (Finset.univ.filter (fun x : ZMod m1 => x ^ 2 = (d : ZMod m1))).card =
    (Finset.univ.filter (fun x : ZMod m2 => x ^ 2 = (d : ZMod m2))).card := by
  subst h; rfl

/-- CRT count of square roots of `d` in `ZMod m` when no `p^2 ∣ gcd(d, m)`. -/
lemma card_sq_eq_mod_zmod :
    ∀ m : ℕ, [NeZero m] → ∀ d : ℕ, (∀ p : ℕ, p.Prime → p ∣ d → ¬ p ^ 2 ∣ m) →
      (Finset.univ.filter (fun x : ZMod m => x ^ 2 = (d : ZMod m))).card ≤
        (if 2 ∣ m then 2 else 1) * m.divisors.card := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm d hsq
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    by_cases hmeq1 : m = 1
    · subst hmeq1
      calc (Finset.univ.filter (fun x : ZMod 1 => x ^ 2 = (d : ZMod 1))).card
          ≤ (Finset.univ : Finset (ZMod 1)).card := card_filter_le _ _
        _ = 1 := by simp
        _ ≤ (if 2 ∣ 1 then 2 else 1) * (1 : ℕ).divisors.card := by simp
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    set e := m.factorization p
    have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization (by omega)).mp hpm
    set a := p ^ e
    set b := m / a
    have hab : a * b = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    have hcop : Nat.Coprime a b :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).pow_left e
    have hb_pos : 1 ≤ b :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)) (pow_pos hp.pos e)
    have hb_lt : b < m := by
      have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt (by omega)
      calc b = 1 * b := (one_mul b).symm
        _ < a * b := Nat.mul_lt_mul_of_pos_right ha_gt1 (by omega)
        _ = m := hab
    have hsq_b : ∀ q : ℕ, q.Prime → q ∣ d → ¬ q ^ 2 ∣ b := fun q hq hqd hq2b =>
      hsq q hq hqd (dvd_trans hq2b (hab ▸ dvd_mul_left b a))
    have : NeZero a := ⟨pow_ne_zero e hp.ne_zero⟩
    have : NeZero b := ⟨by omega⟩
    have ihb := ih b hb_lt d hsq_b
    let crt : ZMod m ≃+* ZMod a × ZMod b :=
      (ZMod.ringEquivCongr hab.symm).trans (ZMod.chineseRemainder hcop)
    set Sm := Finset.univ.filter (fun x : ZMod m => x ^ 2 = (d : ZMod m))
    set Sa := Finset.univ.filter (fun x : ZMod a => x ^ 2 = (d : ZMod a))
    set Sb := Finset.univ.filter (fun x : ZMod b => x ^ 2 = (d : ZMod b))
    have hcard_eq : Sm.card = Sa.card * Sb.card := by
      rw [← card_product]
      refine Finset.card_bij (fun x _ => crt x) ?_ ?_ ?_
      · intro x hx
        have hmap := congr_arg crt (mem_filter.mp hx).2
        rw [map_pow, map_natCast] at hmap
        simp only [mem_product, Sa, Sb, mem_filter, mem_univ, true_and]
        exact ⟨congr_arg Prod.fst hmap, congr_arg Prod.snd hmap⟩
      · intro x1 _ x2 _ h; exact crt.injective h
      · intro y hy
        simp only [mem_product, Sa, Sb, mem_filter, mem_univ, true_and] at hy
        refine ⟨crt.symm y, ?_, crt.apply_symm_apply y⟩
        simp only [Sm, mem_filter, mem_univ, true_and]
        apply crt.injective
        rw [map_pow, crt.apply_symm_apply, map_natCast]
        exact Prod.ext hy.1 hy.2
    have hdiv_mul : m.divisors.card = a.divisors.card * b.divisors.card := by
      rw [← hab]; exact hcop.card_divisors_mul
    have ha_div : a.divisors.card = e + 1 := by
      rw [show a = p ^ e from rfl, Nat.divisors_prime_pow hp]; simp
    have hSa : Sa.card ≤ (if p = 2 then 2 else 1) * (e + 1) := by
      by_cases hp2 : p = 2
      · simp only [hp2, ↓reduceIte]
        by_cases h2d : 2 ∣ d
        · have he1 : e = 1 := by
            by_contra hne
            have h22 : 2 ^ 2 ∣ a := by rw [show a = 2 ^ e by rw [← hp2]]; exact Nat.pow_dvd_pow 2 (by omega)
            exact hsq 2 Nat.prime_two h2d (dvd_trans h22 (hab ▸ dvd_mul_right a b))
          have ha2 : a = 2 := by simp [a, hp2, he1]
          have h1 : Sa.card ≤ 1 := by
            rw [show Sa.card = _ from card_sq_eq_congr (d := d) ha2]
            exact card_sq_eq_zero_mod_prime Nat.prime_two h2d
          omega
        · have ha2e : a = 2 ^ e := by simp [a, hp2]
          have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
          have h4 : Sa.card ≤ 4 := by
            rw [show Sa.card = _ from card_sq_eq_congr (d := d) ha2e]
            exact card_sq_eq_mod_two_pow he h2d
          by_cases he1 : e = 1
          · have ha2 : a = 2 := by simp [ha2e, he1]
            have h2 : Sa.card ≤ 2 := by
              calc Sa.card ≤ (Finset.univ : Finset (ZMod a)).card := card_filter_le _ _
                _ = 2 := by simp [ha2]
            omega
          · omega
      · simp only [hp2, ↓reduceIte, one_mul]
        by_cases hpd : p ∣ d
        · have he1 : e = 1 := by
            by_contra hne
            exact hsq p hp hpd (dvd_trans (Nat.pow_dvd_pow p (by omega)) (hab ▸ dvd_mul_right a b))
          have hap : a = p := by simp [a, he1]
          have : NeZero p := ⟨hp.ne_zero⟩
          have h1 : Sa.card ≤ 1 := by
            rw [show Sa.card = _ from card_sq_eq_congr (d := d) hap]
            exact card_sq_eq_zero_mod_prime hp hpd
          omega
        · have h2 : Sa.card ≤ 2 := card_sq_eq_mod_odd_prime_pow hp hp2 he hpd
          omega
    have h2_split : (if p = 2 then 2 else 1) * (if 2 ∣ b then 2 else 1) =
        if 2 ∣ m then 2 else 1 := by
      by_cases hp2 : p = 2
      · have h2m : 2 ∣ m := hp2 ▸ hpm
        have h2nb : ¬ 2 ∣ b := by
          intro h2b
          have h2a : 2 ∣ a := by rw [show a = 2 ^ e by rw [← hp2]]; exact dvd_pow_self 2 (by omega)
          have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
          rw [hcop.gcd_eq_one] at h2g; omega
        simp [hp2, h2m, h2nb]
      · have h2mb : 2 ∣ m ↔ 2 ∣ b := by
          rw [← hab]
          have hcop2a : Nat.Coprime 2 a :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
              hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_right e
          exact hcop2a.dvd_mul_left
        simp [hp2, h2mb]
    calc Sm.card = Sa.card * Sb.card := hcard_eq
      _ ≤ ((if p = 2 then 2 else 1) * (e + 1)) * ((if 2 ∣ b then 2 else 1) * b.divisors.card) :=
          Nat.mul_le_mul hSa ihb
      _ = ((if p = 2 then 2 else 1) * (if 2 ∣ b then 2 else 1)) * ((e + 1) * b.divisors.card) := by ring
      _ = (if 2 ∣ m then 2 else 1) * m.divisors.card := by rw [h2_split, hdiv_mul, ha_div]

/-- Every positive natural number factors as `f^2 * D0` with `D0` squarefree. -/
lemma squarefree_part_of_pos :
    ∀ D : ℕ, 1 ≤ D → ∃ f D0 : ℕ, 1 ≤ f ∧ 1 ≤ D0 ∧ Squarefree D0 ∧ D = f ^ 2 * D0 := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD
    by_cases hsf : Squarefree D
    · exact ⟨1, D, le_rfl, hD, hsf, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, hdiv⟩ := hsf
      obtain ⟨D', hD'⟩ : p ^ 2 ∣ D := by simpa [sq] using hdiv
      have hD'pos : 1 ≤ D' := Nat.one_le_iff_ne_zero.mpr fun h0 => by
        rw [h0, mul_zero] at hD'; omega
      have hD'lt : D' < D := by
        have hp2_gt1 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by norm_num)
        calc D' = 1 * D' := (one_mul D').symm
          _ < p ^ 2 * D' := Nat.mul_lt_mul_of_pos_right hp2_gt1 (by omega)
          _ = D := hD'.symm
      obtain ⟨f', D0, hf', hD0, hsf0, heq⟩ := ih D' hD'lt hD'pos
      refine ⟨p * f', D0, by nlinarith [hp.two_le], hD0, hsf0, ?_⟩
      rw [hD', heq]; ring

/-- A finite set of reals in `(1, R]` with pairwise factor `> 2` has size `≤ Nat.log 2 R + 2`. -/
lemma card_le_log_of_double_gap (R : ℕ) (A : Finset ℝ)
    (hmem : ∀ a ∈ A, 1 < a ∧ a ≤ (R : ℝ))
    (hgap : ∀ a ∈ A, ∀ b ∈ A, a < b → 2 * a < b) :
    A.card ≤ Nat.log 2 R + 2 := by
  by_cases hA : A.card ≤ 1
  · omega
  suffices hpow : ∀ n : ℕ, ∀ B : Finset ℝ, B.card = n → 1 ≤ n →
      (∀ a ∈ B, 1 < a) → (∀ a ∈ B, ∀ b ∈ B, a < b → 2 * a < b) →
      ∃ m ∈ B, (2 : ℝ) ^ (n - 1) < m by
    obtain ⟨m, hm, h2lt⟩ := hpow A.card A rfl (by omega) (fun a ha => (hmem a ha).1) hgap
    have h2R : (2 : ℝ) ^ (A.card - 1) < (R : ℝ) := lt_of_lt_of_le h2lt (hmem m hm).2
    have h2RN : 2 ^ (A.card - 1) < R := by exact_mod_cast h2R
    have h1 : 1 ≤ 2 ^ (A.card - 1) := Nat.one_le_two_pow
    have hRpos : R ≠ 0 := by omega
    have hle : A.card - 1 ≤ Nat.log 2 R :=
      (Nat.le_log_iff_pow_le (by norm_num) hRpos).mpr (le_of_lt h2RN)
    omega
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro B hcard _ hgt1 hbgap
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact ⟨m, hm, by simpa using hgt1 m hm⟩
    · have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      let M := B.max' hBne
      have hM : M ∈ B := Finset.max'_mem B hBne
      let B' := B.erase M
      have hB'card : B'.card = n := by rw [card_erase_of_mem hM, hcard]; omega
      obtain ⟨m', hm', hm'gt⟩ := ih B' hB'card (by omega)
        (fun a ha => hgt1 a (mem_of_mem_erase ha))
        (fun a ha b hb => hbgap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      have hm'B : m' ∈ B := mem_of_mem_erase hm'
      have hm'lt : m' < M := lt_of_le_of_ne (Finset.le_max' B m' hm'B) (ne_of_mem_erase hm')
      have h2m' : 2 * m' < M := hbgap m' hm'B M hM hm'lt
      refine ⟨M, hM, ?_⟩
      have hpow_eq : (2 : ℝ) ^ (n + 1 - 1) = 2 * (2 : ℝ) ^ (n - 1) := by
        have : n + 1 - 1 = (n - 1) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      rw [hpow_eq]; linarith

/-- Irrationality of `√D0` for squarefree `D0 ≥ 2`: `x₁ + y₁ √D0 = x₂ + y₂ √D0 → (x₁, y₁) = (x₂, y₂)`. -/
lemma sqrt_squarefree_lin_indep {D0 : ℕ} (hD0 : 2 ≤ D0) (hsf : Squarefree D0)
    {x1 y1 x2 y2 : ℤ}
    (h : (x1 : ℝ) + (y1 : ℝ) * Real.sqrt (D0 : ℝ) = (x2 : ℝ) + (y2 : ℝ) * Real.sqrt (D0 : ℝ)) :
    x1 = x2 ∧ y1 = y2 := by
  have hdiff : ((x1 - x2 : ℤ) : ℝ) = ((y2 - y1 : ℤ) : ℝ) * Real.sqrt (D0 : ℝ) := by
    push_cast; linarith
  have hy_eq : y1 = y2 := by
    by_contra hne
    have hsqR : ((x1 - x2 : ℤ) : ℝ) ^ 2 = (D0 : ℝ) * ((y2 - y1 : ℤ) : ℝ) ^ 2 := by
      rw [hdiff, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsqZ : (x1 - x2) ^ 2 = (D0 : ℤ) * (y2 - y1) ^ 2 := by exact_mod_cast hsqR
    have hsqN : (x1 - x2).natAbs ^ 2 = D0 * (y2 - y1).natAbs ^ 2 := by
      have := congr_arg Int.natAbs hsqZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    let q := D0.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqD0 : q ∣ D0 := Nat.minFac_dvd D0
    have hq_val : D0.factorization q = 1 := by
      have hge1 : 1 ≤ D0.factorization q := (hq.dvd_iff_one_le_factorization (by omega)).mp hqD0
      have hlt2 : D0.factorization q < 2 := by
        by_contra hge2
        have hq2 : q ^ 2 ∣ D0 := (hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
        exact Nat.squarefree_iff_prime_squarefree.mp hsf q hq (by simpa [sq] using hq2)
      omega
    have hne_y : (y2 - y1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hval := congr_arg (fun t => t.factorization q) hsqN
    rw [Nat.factorization_pow, Nat.factorization_mul (by omega) (pow_ne_zero 2 hne_y),
      Nat.factorization_pow] at hval
    simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, hq_val] at hval
    omega
  have hx_eq : x1 = x2 := by
    subst hy_eq
    simp only [sub_self, Int.cast_zero, zero_mul] at hdiff
    have : (x1 : ℝ) = (x2 : ℝ) := by push_cast at hdiff; linarith
    exact_mod_cast this
  exact ⟨hx_eq, hy_eq⟩

/-- Coprime positive solutions `(x, y) ∈ [0, M] × [1, F]` of `x^2 - D0 * y^2 = n` for
squarefree `D0 ≥ 2` and `n ≠ 0`. -/
lemma pell_coprime_solutions_le {D0 M F : ℕ} (hD0 : 2 ≤ D0) (hsf : Squarefree D0)
    (n : ℤ) (hn0 : n ≠ 0) :
    ((Icc (0 : ℤ) M ×ˢ Icc (1 : ℤ) F).filter
      (fun p => p.1 ^ 2 - (D0 : ℤ) * p.2 ^ 2 = n ∧ Nat.Coprime p.1.natAbs p.2.natAbs)).card ≤
      2 * n.natAbs.divisors.card * (Nat.log 2 (M + F * D0) + 2) := by
  set S := (Icc (0 : ℤ) M ×ˢ Icc (1 : ℤ) F).filter
    (fun p => p.1 ^ 2 - (D0 : ℤ) * p.2 ^ 2 = n ∧ Nat.Coprime p.1.natAbs p.2.natAbs)
  by_cases hne : S.Nonempty
  · set m := n.natAbs
    have hm1 : 1 ≤ m := Int.natAbs_pos.mpr hn0
    have : NeZero m := ⟨by omega⟩
    -- Helper: for any p ∈ S, gcd(p.2.natAbs, m) = 1
    have hcop_ym : ∀ p ∈ S, Nat.Coprime p.2.natAbs m := by
      intro p hp
      have hpm := (mem_filter.mp hp).2
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      let q := (Nat.gcd p.2.natAbs m).minFac
      have hq : q.Prime := Nat.minFac_prime hne1
      have hqy : q ∣ p.2.natAbs := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hqm : q ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hqn : (q : ℤ) ∣ n := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hqm)
      have hqyZ : (q : ℤ) ∣ p.2 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hqy)
      have hqx2 : (q : ℤ) ∣ p.1 ^ 2 := by
        have : p.1 ^ 2 = (D0 : ℤ) * p.2 ^ 2 + n := by linarith [hpm.1]
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_trans hqyZ (dvd_pow_self _ (by norm_num))) _) hqn
      have hqx : q ∣ p.1.natAbs := hq.dvd_of_dvd_pow (n := 2)
        (Int.natCast_dvd_natCast.mp (by rw [Nat.cast_pow, Int.natAbs_sq]; exact hqx2))
      have := Nat.dvd_gcd hqx hqy
      rw [hpm.2.gcd_eq_one] at this
      exact hq.not_dvd_one this
    -- Use a witness p0 ∈ S to prove ¬ q^2 ∣ m for every prime q ∣ D0
    obtain ⟨p0, hp0⟩ := hne
    have hsq_m : ∀ q : ℕ, q.Prime → q ∣ D0 → ¬ q ^ 2 ∣ m := by
      intro q hq hqD0 hq2m
      have hp0m := (mem_filter.mp hp0).2
      have hqn : (q : ℤ) ^ 2 ∣ n := by
        have h1 : ((q ^ 2 : ℕ) : ℤ) ∣ (n.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hq2m
        rw [Nat.cast_pow] at h1
        exact Int.dvd_natAbs.mp h1
      have hqx2 : (q : ℤ) ∣ p0.1 ^ 2 := by
        have : p0.1 ^ 2 = (D0 : ℤ) * p0.2 ^ 2 + n := by linarith [hp0m.1]
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hqD0) _)
          (dvd_trans (dvd_pow_self _ (by norm_num)) hqn)
      have hqx : q ∣ p0.1.natAbs := hq.dvd_of_dvd_pow (n := 2)
        (Int.natCast_dvd_natCast.mp (by rw [Nat.cast_pow, Int.natAbs_sq]; exact hqx2))
      have hqny : ¬ q ∣ p0.2.natAbs := fun hqy => by
        have := Nat.dvd_gcd hqx hqy; rw [hp0m.2.gcd_eq_one] at this; exact hq.not_dvd_one this
      have hq2Dy2 : (q : ℤ) ^ 2 ∣ (D0 : ℤ) * p0.2 ^ 2 := by
        have hq2x2 : (q : ℤ) ^ 2 ∣ p0.1 ^ 2 :=
          pow_dvd_pow_of_dvd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hqx)) 2
        have : (D0 : ℤ) * p0.2 ^ 2 = p0.1 ^ 2 - n := by linarith [hp0m.1]
        rw [this]; exact dvd_sub hq2x2 hqn
      have hq2Dy2N : q ^ 2 ∣ D0 * p0.2.natAbs ^ 2 := by
        have : ((D0 * p0.2.natAbs ^ 2 : ℕ) : ℤ) = (D0 : ℤ) * p0.2 ^ 2 := by
          push_cast; rw [sq_abs]
        exact Int.natCast_dvd_natCast.mp (by simpa [this] using hq2Dy2)
      have hq2D0 : q ^ 2 ∣ D0 :=
        (((hq.coprime_iff_not_dvd.mpr hqny).pow_left 2).pow_right 2).dvd_of_dvd_mul_right hq2Dy2N
      exact Nat.squarefree_iff_prime_squarefree.mp hsf q hq (by simpa [sq] using hq2D0)
    -- Root count in ZMod m
    let Roots := Finset.univ.filter (fun lam : ZMod m => lam ^ 2 = (D0 : ZMod m))
    have hRoots_card : Roots.card ≤ 2 * m.divisors.card := by
      have h1 := card_sq_eq_mod_zmod m D0 hsq_m
      have h2 : (if 2 ∣ m then 2 else 1) ≤ 2 := by split_ifs <;> omega
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    let lamOf : ℤ × ℤ → ZMod m := fun p => (p.1 : ZMod m) * (p.2 : ZMod m)⁻¹
    have hy_unit : ∀ p ∈ S, IsUnit (p.2 : ZMod m) := by
      intro p hp
      have hy1 : 1 ≤ p.2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).2).1
      have h1 := (ZMod.isUnit_iff_coprime p.2.natAbs m).mpr (hcop_ym p hp)
      have hyna : (p.2.natAbs : ℤ) = p.2 := Int.natAbs_of_nonneg (by omega)
      rwa [← hyna, Int.cast_natCast]
    have hS_sub : S ⊆ Roots.biUnion (fun lam => S.filter (fun p => lamOf p = lam)) := by
      intro p hp
      have hpm := (mem_filter.mp hp).2
      have hcast : ((p.1 : ZMod m)) ^ 2 - (D0 : ZMod m) * ((p.2 : ZMod m)) ^ 2 = 0 := by
        have hmn : (n : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_natAbs.mp (dvd_refl _))
        have := congr_arg (Int.cast (R := ZMod m)) hpm.1
        push_cast at this; rw [hmn] at this; exact this
      have hyinv : (p.2 : ZMod m) * (p.2 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit _ (hy_unit p hp)
      have hlam_mem : lamOf p ∈ Roots := by
        simp only [Roots, mem_filter, mem_univ, true_and, lamOf]
        calc ((p.1 : ZMod m) * (p.2 : ZMod m)⁻¹) ^ 2
            = (p.1 : ZMod m) ^ 2 * ((p.2 : ZMod m)⁻¹) ^ 2 := mul_pow _ _ 2
          _ = ((D0 : ZMod m) * (p.2 : ZMod m) ^ 2) * ((p.2 : ZMod m)⁻¹) ^ 2 := by rw [sub_eq_zero.mp hcast]
          _ = (D0 : ZMod m) * ((p.2 : ZMod m) * (p.2 : ZMod m)⁻¹) ^ 2 := by ring
          _ = (D0 : ZMod m) := by rw [hyinv, one_pow, mul_one]
      exact mem_biUnion.mpr ⟨lamOf p, hlam_mem, mem_filter.mpr ⟨hp, rfl⟩⟩
    -- Bound each fiber via double-gap lemma
    have hfiber : ∀ lam ∈ Roots, (S.filter (fun p => lamOf p = lam)).card ≤ Nat.log 2 (M + F * D0) + 2 := by
      intro lam hlam
      have hlam2 : lam ^ 2 = (D0 : ZMod m) := (mem_filter.mp hlam).2
      set Sl := S.filter (fun p => lamOf p = lam)
      let α : ℤ × ℤ → ℝ := fun p => (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt (D0 : ℝ)
      have hα_inj : Set.InjOn α (Sl : Set (ℤ × ℤ)) := fun p1 _ p2 _ hEq => by
        obtain ⟨hx, hy⟩ := sqrt_squarefree_lin_indep hD0 hsf hEq
        exact Prod.ext hx hy
      rw [← card_image_of_injOn hα_inj]
      refine card_le_log_of_double_gap (M + F * D0) (Sl.image α) ?_ ?_
      · intro a ha
        obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
        have hpS := (mem_filter.mp hp).1
        have hb := mem_product.mp (mem_filter.mp hpS).1
        have hxI := mem_Icc.mp hb.1; have hyI := mem_Icc.mp hb.2
        have hsq2 : (1 : ℝ) < Real.sqrt (D0 : ℝ) := by
          rw [Real.lt_sqrt (by norm_num)]
          have : (2 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast hD0
          linarith
        have hsq_le : Real.sqrt (D0 : ℝ) ≤ (D0 : ℝ) := by
          rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          have : (2 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast hD0
          nlinarith
        have hx0R : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hxI.1
        have hxMR : (p.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hxI.2
        have hy1R : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hyI.1
        have hyFR : (p.2 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hyI.2
        dsimp only [α]
        refine ⟨by nlinarith, ?_⟩
        push_cast; nlinarith
      · intro a ha b hb hab
        obtain ⟨p1, hp1, rfl⟩ := mem_image.mp ha
        obtain ⟨p2, hp2, rfl⟩ := mem_image.mp hb
        have hlam_eq : ∀ p ∈ Sl, (p.1 : ZMod m) = lam * (p.2 : ZMod m) := fun p hp => by
          have hpS := (mem_filter.mp hp).1
          have hyinv : (p.2 : ZMod m)⁻¹ * (p.2 : ZMod m) = 1 := by
            rw [mul_comm]; exact ZMod.mul_inv_of_unit _ (hy_unit p hpS)
          calc (p.1 : ZMod m) = ((p.1 : ZMod m) * (p.2 : ZMod m)⁻¹) * (p.2 : ZMod m) := by
                rw [mul_assoc, hyinv, mul_one]
            _ = lamOf p * (p.2 : ZMod m) := rfl
            _ = lam * (p.2 : ZMod m) := by rw [(mem_filter.mp hp).2]
        have hl1 := hlam_eq p1 hp1; have hl2 := hlam_eq p2 hp2
        have heq1 := (mem_filter.mp (mem_filter.mp hp1).1).2.1
        have heq2 := (mem_filter.mp (mem_filter.mp hp2).1).2.1
        have hdvd_u : n ∣ (p1.1 * p2.1 - (D0 : ℤ) * p1.2 * p2.2) := by
          have h0 : ((p1.1 * p2.1 - (D0 : ℤ) * p1.2 * p2.2 : ℤ) : ZMod m) = 0 := by
            push_cast; rw [hl1, hl2]; linear_combination (p1.2 : ZMod m) * (p2.2 : ZMod m) * hlam2
          exact Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
        have hdvd_v : n ∣ (p1.1 * p2.2 - p2.1 * p1.2) := by
          have h0 : ((p1.1 * p2.2 - p2.1 * p1.2 : ℤ) : ZMod m) = 0 := by
            push_cast; rw [hl1, hl2]; ring
          exact Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
        obtain ⟨u, hu⟩ := hdvd_u
        obtain ⟨v, hv⟩ := hdvd_v
        have hnorm : u ^ 2 - (D0 : ℤ) * v ^ 2 = 1 := by
          have h1 : n ^ 2 * (u ^ 2 - (D0 : ℤ) * v ^ 2) = n ^ 2 * 1 := by
            have hid : (p1.1 * p2.1 - (D0 : ℤ) * p1.2 * p2.2) ^ 2 -
                (D0 : ℤ) * (p1.1 * p2.2 - p2.1 * p1.2) ^ 2 =
                (p1.1 ^ 2 - (D0 : ℤ) * p1.2 ^ 2) * (p2.1 ^ 2 - (D0 : ℤ) * p2.2 ^ 2) := by ring
            rw [hu, hv, heq1, heq2] at hid; linear_combination hid
          exact mul_left_cancel₀ (pow_ne_zero 2 hn0) h1
        have hsqD0 : Real.sqrt (D0 : ℝ) ^ 2 = (D0 : ℝ) := Real.sq_sqrt (by positivity)
        have hratio : α p2 = α p1 * ((u : ℝ) + (v : ℝ) * Real.sqrt (D0 : ℝ)) := by
          have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
          have huR : (n : ℝ) * (u : ℝ) = (p1.1 : ℝ) * (p2.1 : ℝ) - (D0 : ℝ) * (p1.2 : ℝ) * (p2.2 : ℝ) := by
            exact_mod_cast hu.symm
          have hvR : (n : ℝ) * (v : ℝ) = (p1.1 : ℝ) * (p2.2 : ℝ) - (p2.1 : ℝ) * (p1.2 : ℝ) := by
            exact_mod_cast hv.symm
          have heq1R : (p1.1 : ℝ) ^ 2 - (D0 : ℝ) * (p1.2 : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast heq1
          apply mul_left_cancel₀ hnR
          dsimp only [α]
          calc (n : ℝ) * ((p2.1 : ℝ) + (p2.2 : ℝ) * Real.sqrt (D0 : ℝ))
              = ((p1.1 : ℝ) ^ 2 - (D0 : ℝ) * (p1.2 : ℝ) ^ 2) * ((p2.1 : ℝ) + (p2.2 : ℝ) * Real.sqrt (D0 : ℝ)) := by
                rw [heq1R]
            _ = ((p1.1 : ℝ) + (p1.2 : ℝ) * Real.sqrt (D0 : ℝ)) *
                  (((p1.1 : ℝ) * (p2.1 : ℝ) - (D0 : ℝ) * (p1.2 : ℝ) * (p2.2 : ℝ)) +
                   ((p1.1 : ℝ) * (p2.2 : ℝ) - (p2.1 : ℝ) * (p1.2 : ℝ)) * Real.sqrt (D0 : ℝ)) := by
                linear_combination -((p1.2 : ℝ) * ((p1.1 : ℝ) * (p2.2 : ℝ) - (p2.1 : ℝ) * (p1.2 : ℝ))) * hsqD0
            _ = (n : ℝ) * (((p1.1 : ℝ) + (p1.2 : ℝ) * Real.sqrt (D0 : ℝ)) *
                  ((u : ℝ) + (v : ℝ) * Real.sqrt (D0 : ℝ))) := by rw [← huR, ← hvR]; ring
        have hα1_pos : 0 < α p1 := by
          have hb := mem_product.mp (mem_filter.mp (mem_filter.mp hp1).1).1
          have hx0R : (0 : ℝ) ≤ (p1.1 : ℝ) := by exact_mod_cast (mem_Icc.mp hb.1).1
          have hy1R : (1 : ℝ) ≤ (p1.2 : ℝ) := by exact_mod_cast (mem_Icc.mp hb.2).1
          have hs : 0 < Real.sqrt (D0 : ℝ) := Real.sqrt_pos.mpr (by positivity)
          dsimp only [α]; nlinarith
        have hunit_gt1 : 1 < (u : ℝ) + (v : ℝ) * Real.sqrt (D0 : ℝ) := by nlinarith
        have hconj : ((u : ℝ) + (v : ℝ) * Real.sqrt (D0 : ℝ)) *
            ((u : ℝ) - (v : ℝ) * Real.sqrt (D0 : ℝ)) = 1 := by
          have hnormR : (u : ℝ) ^ 2 - (D0 : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hnorm
          linear_combination hnormR - (v : ℝ) ^ 2 * hsqD0
        have hconj_pos : 0 < (u : ℝ) - (v : ℝ) * Real.sqrt (D0 : ℝ) := by nlinarith
        have hconj_lt1 : (u : ℝ) - (v : ℝ) * Real.sqrt (D0 : ℝ) < 1 := by nlinarith
        have hu_pos : 1 ≤ u := by
          have : (0 : ℝ) < (u : ℝ) := by linarith
          have : 0 < u := by exact_mod_cast this
          omega
        have hv_pos : 1 ≤ v := by
          have hs : 0 < Real.sqrt (D0 : ℝ) := Real.sqrt_pos.mpr (by positivity)
          have : (0 : ℝ) < (v : ℝ) := by nlinarith
          have : 0 < v := by exact_mod_cast this
          omega
        have hsq2 : (1 : ℝ) < Real.sqrt (D0 : ℝ) := by
          rw [Real.lt_sqrt (by norm_num)]
          have : (2 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast hD0
          linarith
        have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
        have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_pos
        have hunit_gt2 : 2 < (u : ℝ) + (v : ℝ) * Real.sqrt (D0 : ℝ) := by nlinarith
        nlinarith
    calc S.card
        ≤ (Roots.biUnion (fun lam => S.filter (fun p => lamOf p = lam))).card := card_le_card hS_sub
      _ ≤ ∑ lam ∈ Roots, (S.filter (fun p => lamOf p = lam)).card := card_biUnion_le
      _ ≤ ∑ _lam ∈ Roots, (Nat.log 2 (M + F * D0) + 2) := sum_le_sum hfiber
      _ = Roots.card * (Nat.log 2 (M + F * D0) + 2) := by simp
      _ ≤ (2 * m.divisors.card) * (Nat.log 2 (M + F * D0) + 2) := Nat.mul_le_mul_right _ hRoots_card
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Elementary bound on `#{(X, Y) ∈ [-M, M]^2 : X^2 - D Y^2 = N}` for `D > 0, N ≠ 0`. -/
lemma pell_eq_card_bound (D N : ℤ) (hD : 0 < D) (hN : N ≠ 0) (M : ℕ) (_hM : 1 ≤ M) :
    ((Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M).filter (fun p => p.1 ^ 2 - D * p.2 ^ 2 = N)).card ≤
      2 + 8 * (N.natAbs.divisors.card) ^ 2 * (Nat.log 2 (2 * M * D.natAbs) + 2) := by
  set S := (Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M).filter (fun p => p.1 ^ 2 - D * p.2 ^ 2 = N)
  have hNpos : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN
  have htau1 : 1 ≤ N.natAbs.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
  by_cases hsqD : IsSquare D.natAbs
  · obtain ⟨m, hm⟩ := hsqD
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 => by
      have hDpos : 1 ≤ D.natAbs := by omega
      rw [hm0, mul_zero] at hm; omega
    have hDm : D = (m : ℤ) ^ 2 := by
      have h1 : (D.natAbs : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast (by rw [hm, sq])
      omega
    let φ : ℤ × ℤ → ℕ × Bool := fun p => ((p.1 - (m : ℤ) * p.2).natAbs, decide (p.1 - (m : ℤ) * p.2 < 0))
    have hinj : Set.InjOn φ (S : Set (ℤ × ℤ)) := by
      intro p1 hp1 p2 hp2 hEq
      have h1 : (p1.1 - (m : ℤ) * p1.2) * (p1.1 + (m : ℤ) * p1.2) = N := by
        have := (mem_filter.mp hp1).2; rw [hDm] at this; linear_combination this
      have h2 : (p2.1 - (m : ℤ) * p2.2) * (p2.1 + (m : ℤ) * p2.2) = N := by
        have := (mem_filter.mp hp2).2; rw [hDm] at this; linear_combination this
      have hne0 : p1.1 - (m : ℤ) * p1.2 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact hN h1.symm
      have habs : (p1.1 - (m : ℤ) * p1.2).natAbs = (p2.1 - (m : ℤ) * p2.2).natAbs := congr_arg Prod.fst hEq
      have hsgn : decide (p1.1 - (m : ℤ) * p1.2 < 0) = decide (p2.1 - (m : ℤ) * p2.2 < 0) := congr_arg Prod.snd hEq
      have hsub_eq : p1.1 - (m : ℤ) * p1.2 = p2.1 - (m : ℤ) * p2.2 := by
        rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
        · exact h
        · have hiff : (p1.1 - (m : ℤ) * p1.2 < 0) ↔ (p2.1 - (m : ℤ) * p2.2 < 0) := by
            simpa using congr_arg (· = true) hsgn
          omega
      have hadd_eq : p1.1 + (m : ℤ) * p1.2 = p2.1 + (m : ℤ) * p2.2 :=
        mul_left_cancel₀ hne0 (h1.trans (by rw [← hsub_eq] at h2; exact h2.symm))
      have hy : p1.2 = p2.2 := mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) (by linarith)
      exact Prod.ext (by linarith) hy
    have hsub : S.image φ ⊆ N.natAbs.divisors ×ˢ Finset.univ := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have h1 : (p.1 - (m : ℤ) * p.2) * (p.1 + (m : ℤ) * p.2) = N := by
        have := (mem_filter.mp hp).2; rw [hDm] at this; linear_combination this
      have hdvd : (p.1 - (m : ℤ) * p.2).natAbs ∣ N.natAbs := by
        rw [← h1, Int.natAbs_mul]; exact dvd_mul_right _ _
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, mem_univ _⟩
    have hcard_le : S.card ≤ 2 * N.natAbs.divisors.card := by
      calc S.card = (S.image φ).card := (card_image_of_injOn hinj).symm
        _ ≤ (N.natAbs.divisors ×ˢ (Finset.univ : Finset Bool)).card := card_le_card hsub
        _ = 2 * N.natAbs.divisors.card := by simp [mul_comm]
    nlinarith
  · obtain ⟨f, D0, hf1, hD0_1, hsfD0, hDfac⟩ := squarefree_part_of_pos D.natAbs (by omega)
    have hD0_ge2 : 2 ≤ D0 := by
      by_contra hlt; have h1 : D0 = 1 := by omega
      exact hsqD ⟨f, by rw [hDfac, h1, mul_one, sq]⟩
    have hD_eq : D = (f : ℤ) ^ 2 * (D0 : ℤ) := by
      have : (D.natAbs : ℤ) = (f : ℤ) ^ 2 * (D0 : ℤ) := by exact_mod_cast hDfac
      omega
    let S0 := S.filter (fun p => p.2 = 0)
    let S1 := S.filter (fun p => p.2 ≠ 0)
    let Spos := (Icc (0 : ℤ) M ×ˢ Icc (1 : ℤ) ((f * M : ℕ) : ℤ)).filter
      (fun p => p.1 ^ 2 - (D0 : ℤ) * p.2 ^ 2 = N)
    have hS0 : S0.card ≤ 2 := by
      by_cases hne : S0.Nonempty
      · obtain ⟨q0, hq0⟩ := hne
        have hq0y : q0.2 = 0 := (mem_filter.mp hq0).2
        have hq0x : q0.1 ^ 2 = N := by
          have := (mem_filter.mp (mem_filter.mp hq0).1).2; rw [hq0y] at this; linarith
        have hsub : S0 ⊆ {(q0.1, 0), (-q0.1, 0)} := by
          intro p hp
          have hy0 : p.2 = 0 := (mem_filter.mp hp).2
          have hx2 : p.1 ^ 2 = q0.1 ^ 2 := by
            have := (mem_filter.mp (mem_filter.mp hp).1).2; rw [hy0] at this; linarith
          have hor : p.1 = q0.1 ∨ p.1 = -q0.1 := by
            rcases mul_eq_zero.mp (show (p.1 - q0.1) * (p.1 + q0.1) = 0 by linear_combination hx2) with h | h <;>
              [left; right] <;> linarith
          simp only [mem_insert, mem_singleton]
          rcases hor with h | h <;> [left; right] <;> exact Prod.ext h hy0
        exact (card_le_card hsub).trans card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hS_split : S.card ≤ S0.card + S1.card := by
      have : S = S0 ∪ S1 := by ext p; simp [S0, S1]; tauto
      rw [this]; exact card_union_le _ _
    let ψ : ℤ × ℤ → Bool × Bool × (ℤ × ℤ) :=
      fun p => (decide (p.1 < 0), decide (p.2 < 0), ((p.1.natAbs : ℤ), (f : ℤ) * (p.2.natAbs : ℤ)))
    have hψ_inj : Set.InjOn ψ (S1 : Set (ℤ × ℤ)) := by
      intro p1 _ p2 _ hEq
      have hs1 : decide (p1.1 < 0) = decide (p2.1 < 0) := congr_arg Prod.fst hEq
      have hs2 : decide (p1.2 < 0) = decide (p2.2 < 0) := congr_arg (fun t => t.2.1) hEq
      have ha1 : (p1.1.natAbs : ℤ) = (p2.1.natAbs : ℤ) := congr_arg (fun t => t.2.2.1) hEq
      have ha2 : (p1.2.natAbs : ℤ) = (p2.2.natAbs : ℤ) :=
        mul_left_cancel₀ (by positivity : (f : ℤ) ≠ 0) (congr_arg (fun t => t.2.2.2) hEq)
      have hiff1 : p1.1 < 0 ↔ p2.1 < 0 := by simpa using congr_arg (· = true) hs1
      have hiff2 : p1.2 < 0 ↔ p2.2 < 0 := by simpa using congr_arg (· = true) hs2
      exact Prod.ext (by omega) (by omega)
    have hψ_mem : S1.image ψ ⊆ (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Spos) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have hp1 := mem_filter.mp hp; have hpS := mem_filter.mp hp1.1
      have hb := mem_product.mp hpS.1
      have hxM := mem_Icc.mp hb.1; have hyM := mem_Icc.mp hb.2
      simp only [ψ, mem_product, mem_univ, true_and, Spos, mem_filter, mem_Icc]
      have hypos : (1 : ℤ) ≤ (p.2.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hp1.2
      have hf1Z : (1 : ℤ) ≤ (f : ℤ) := by exact_mod_cast hf1
      have hyna : (p.2.natAbs : ℤ) ≤ (M : ℤ) := by omega
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by nlinarith, ?_⟩⟩, ?_⟩
      · calc (f : ℤ) * (p.2.natAbs : ℤ) ≤ (f : ℤ) * (M : ℤ) := by gcongr
          _ = ((f * M : ℕ) : ℤ) := by push_cast; rfl
      · have h1 := hpS.2; rw [hD_eq] at h1
        linear_combination h1 + Int.natAbs_sq p.1 - (f : ℤ) ^ 2 * (D0 : ℤ) * Int.natAbs_sq p.2
    have hS1_le : S1.card ≤ 4 * Spos.card := by
      calc S1.card = (S1.image ψ).card := (card_image_of_injOn hψ_inj).symm
        _ ≤ ((Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Spos)).card :=
            card_le_card hψ_mem
        _ = 4 * Spos.card := by simp; ring
    -- Partition Spos by g = gcd(x.natAbs, y.natAbs) ∣ N.natAbs and apply pell_coprime_solutions_le
    have hSpos_sub : Spos ⊆ N.natAbs.divisors.biUnion
        (fun g => Spos.filter (fun p => Nat.gcd p.1.natAbs p.2.natAbs = g)) := by
      intro p hp
      have heq := (mem_filter.mp hp).2
      have hg1 : (Nat.gcd p.1.natAbs p.2.natAbs : ℤ) ∣ p.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hg2 : (Nat.gcd p.1.natAbs p.2.natAbs : ℤ) ∣ p.2 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hgN : (Nat.gcd p.1.natAbs p.2.natAbs : ℤ) ∣ N := by
        rw [← heq]
        exact dvd_sub (dvd_trans hg1 (dvd_pow_self _ (by norm_num)))
          (dvd_mul_of_dvd_right (dvd_trans hg2 (dvd_pow_self _ (by norm_num))) _)
      exact mem_biUnion.mpr ⟨Nat.gcd p.1.natAbs p.2.natAbs,
        Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hgN, by omega⟩, mem_filter.mpr ⟨hp, rfl⟩⟩
    have hbound_R : M + f * M * D0 ≤ 2 * M * D.natAbs := by
      have hfD0 : f * D0 ≤ D.natAbs := by
        rw [hDfac]; have : f ≤ f ^ 2 := by nlinarith
        exact Nat.mul_le_mul_right D0 this
      have hDpos : 1 ≤ D.natAbs := by omega
      nlinarith
    have hg_fiber : ∀ g ∈ N.natAbs.divisors,
        (Spos.filter (fun p => Nat.gcd p.1.natAbs p.2.natAbs = g)).card ≤
          2 * N.natAbs.divisors.card * (Nat.log 2 (2 * M * D.natAbs) + 2) := by
      intro g hg
      set Sg := Spos.filter (fun p => Nat.gcd p.1.natAbs p.2.natAbs = g)
      by_cases hne : Sg.Nonempty
      · obtain ⟨p0, hp0⟩ := hne
        have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg) (by omega)
        have hg2_dvd : (g : ℤ) ^ 2 ∣ N := by
          have hgcd := (mem_filter.mp hp0).2
          have hp0S := (mem_filter.mp (mem_filter.mp hp0).1).2
          have hg1 : (g : ℤ) ∣ p0.1 := by rw [← hgcd]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
          have hg2 : (g : ℤ) ∣ p0.2 := by rw [← hgcd]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
          rw [← hp0S]
          exact dvd_sub (pow_dvd_pow_of_dvd hg1 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg2 2) _)
        obtain ⟨n, hn⟩ := hg2_dvd
        have hn0 : n ≠ 0 := fun h0 => by rw [h0, mul_zero] at hn; exact hN hn
        have hm_dvd : n.natAbs ∣ N.natAbs := by
          have := congr_arg Int.natAbs hn
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
          exact ⟨g ^ 2, by linarith⟩
        let divG : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 / (g : ℤ), p.2 / (g : ℤ))
        have hdivG_inj : Set.InjOn divG (Sg : Set (ℤ × ℤ)) := by
          intro p1 hp1 p2 hp2 hEq
          have hd1 : (g : ℤ) ∣ p1.1 ∧ (g : ℤ) ∣ p1.2 := by
            have := (mem_filter.mp hp1).2
            exact ⟨by rw [← this]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _),
                   by rw [← this]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)⟩
          have hd2 : (g : ℤ) ∣ p2.1 ∧ (g : ℤ) ∣ p2.2 := by
            have := (mem_filter.mp hp2).2
            exact ⟨by rw [← this]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _),
                   by rw [← this]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)⟩
          have h1 : p1.1 / (g : ℤ) = p2.1 / (g : ℤ) := congr_arg Prod.fst hEq
          have h2 : p1.2 / (g : ℤ) = p2.2 / (g : ℤ) := congr_arg Prod.snd hEq
          exact Prod.ext
            (by rw [← Int.mul_ediv_cancel' hd1.1, ← Int.mul_ediv_cancel' hd2.1, h1])
            (by rw [← Int.mul_ediv_cancel' hd1.2, ← Int.mul_ediv_cancel' hd2.2, h2])
        let T := (Icc (0 : ℤ) M ×ˢ Icc (1 : ℤ) ((f * M : ℕ) : ℤ)).filter
          (fun p => p.1 ^ 2 - (D0 : ℤ) * p.2 ^ 2 = n ∧ Nat.Coprime p.1.natAbs p.2.natAbs)
        have hdivG_sub : Sg.image divG ⊆ T := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          have hpm := mem_filter.mp hp; have hpS := mem_filter.mp hpm.1
          have hb := mem_product.mp hpS.1
          have hxI := mem_Icc.mp hb.1; have hyI := mem_Icc.mp hb.2
          have hg1 : (g : ℤ) ∣ p.1 := by rw [← hpm.2]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
          have hg2 : (g : ℤ) ∣ p.2 := by rw [← hpm.2]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
          set x := p.1 / (g : ℤ); set y := p.2 / (g : ℤ)
          have hx_eq : (g : ℤ) * x = p.1 := Int.mul_ediv_cancel' hg1
          have hy_eq : (g : ℤ) * y = p.2 := Int.mul_ediv_cancel' hg2
          have hg_posZ : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
          have hg1Z : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg_pos
          have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right (hx_eq.symm ▸ hxI.1) hg_posZ
          have hxM : x ≤ (M : ℤ) := by
            have : x ≤ (g : ℤ) * x := le_mul_of_one_le_left hx0 hg1Z
            linarith [hx_eq, hxI.2]
          have hy1 : 1 ≤ y := by
            have hy_pos : 0 < y := pos_of_mul_pos_right (hy_eq.symm ▸ (by omega : 0 < p.2)) hg_posZ.le
            omega
          have hyM : y ≤ ((f * M : ℕ) : ℤ) := by
            have : y ≤ (g : ℤ) * y := le_mul_of_one_le_left (by omega) hg1Z
            linarith [hy_eq, hyI.2]
          simp only [T, divG, mem_filter, mem_product, mem_Icc]
          refine ⟨⟨⟨hx0, hxM⟩, ⟨hy1, hyM⟩⟩, ?_, ?_⟩
          · have h1 := hpS.2; rw [← hx_eq, ← hy_eq, hn] at h1
            have h2 : (g : ℤ) ^ 2 * (x ^ 2 - (D0 : ℤ) * y ^ 2) = (g : ℤ) ^ 2 * n := by
              linear_combination h1
            exact mul_left_cancel₀ (pow_ne_zero 2 hg_posZ.ne') h2
          · have h1 : g * Nat.gcd x.natAbs y.natAbs = g := by
              rw [← Nat.gcd_mul_left]
              have hxna : p.1.natAbs = g * x.natAbs := by rw [← hx_eq, Int.natAbs_mul, Int.natAbs_natCast]
              have hyna : p.2.natAbs = g * y.natAbs := by rw [← hy_eq, Int.natAbs_mul, Int.natAbs_natCast]
              rw [← hxna, ← hyna, hpm.2]
            exact Nat.mul_left_cancel hg_pos (by simpa using h1)
        calc Sg.card = (Sg.image divG).card := (card_image_of_injOn hdivG_inj).symm
          _ ≤ T.card := card_le_card hdivG_sub
          _ ≤ 2 * n.natAbs.divisors.card * (Nat.log 2 (M + f * M * D0) + 2) :=
              pell_coprime_solutions_le hD0_ge2 hsfD0 n hn0
          _ ≤ 2 * N.natAbs.divisors.card * (Nat.log 2 (2 * M * D.natAbs) + 2) :=
              Nat.mul_le_mul
                (Nat.mul_le_mul_left 2 (card_le_card (Nat.divisors_subset_of_dvd (by omega) hm_dvd)))
                (Nat.add_le_add_right (Nat.log_mono_right hbound_R) 2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hSpos : Spos.card ≤ 2 * (N.natAbs.divisors.card) ^ 2 * (Nat.log 2 (2 * M * D.natAbs) + 2) := by
      calc Spos.card
          ≤ (N.natAbs.divisors.biUnion (fun g => Spos.filter (fun p => Nat.gcd p.1.natAbs p.2.natAbs = g))).card :=
            card_le_card hSpos_sub
        _ ≤ ∑ g ∈ N.natAbs.divisors, (Spos.filter (fun p => Nat.gcd p.1.natAbs p.2.natAbs = g)).card :=
            card_biUnion_le
        _ ≤ ∑ _g ∈ N.natAbs.divisors, 2 * N.natAbs.divisors.card * (Nat.log 2 (2 * M * D.natAbs) + 2) :=
            sum_le_sum hg_fiber
        _ = 2 * (N.natAbs.divisors.card) ^ 2 * (Nat.log 2 (2 * M * D.natAbs) + 2) := by simp [sq]; ring
    calc S.card ≤ S0.card + S1.card := hS_split
      _ ≤ 2 + 4 * Spos.card := by omega
      _ ≤ 2 + 4 * (2 * (N.natAbs.divisors.card) ^ 2 * (Nat.log 2 (2 * M * D.natAbs) + 2)) := by gcongr
      _ = 2 + 8 * (N.natAbs.divisors.card) ^ 2 * (Nat.log 2 (2 * M * D.natAbs) + 2) := by ring

/-- Unified quadratic fiber bound for Wooley's cubic equation. -/
lemma wooley_quadratic_fiber_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 1 ≤ B → ∀ h s : ℤ,
      1 ≤ h → h ≤ 2 * (B : ℤ) → -2 * (B : ℤ) ≤ s → s ≤ 2 * (B : ℤ) →
      s ≠ 0 → 0 < s * (h + s) →
      (((Icc (-2 * (B : ℤ)) (2 * (B : ℤ)) ×ˢ Icc (-2 * (B : ℤ)) (2 * (B : ℤ))).filter
        (fun p => h * (3 * (p.1 + p.2 + s + h) ^ 2 + h ^ 2) + 12 * s * p.1 * p.2 = 0)).card : ℝ) ≤
        C * (B : ℝ) ^ (1 / 6 : ℝ) := by
  obtain ⟨Cd, hCd0, hCd⟩ := divisors_card_bound (1 / 96 : ℝ) (by norm_num)
  let C : ℝ := 2 + 8 * (Cd * (672 : ℝ) ^ (1 / 96 : ℝ)) ^ 2 * 200
  refine ⟨C, by positivity, fun B hB h s hh1 hh2 hs1 hs2 hs0 hDpos => ?_⟩
  let D : ℤ := s * (h + s)
  let N : ℤ := -3 * (h + s) * (3 * h * D + h ^ 3)
  have hhs_ne : h + s ≠ 0 := fun h0 => by rw [h0, mul_zero] at hDpos; omega
  have hN_ne : N ≠ 0 := by
    have hpos : 0 < 3 * h * D + h ^ 3 := by
      have : 0 < h ^ 3 := pow_pos (by omega) 3
      have : 0 < 3 * h * D := by nlinarith
      linarith
    intro h0
    have hprod : (h + s) * (3 * h * D + h ^ 3) = 0 := by
      have : N = -3 * ((h + s) * (3 * h * D + h ^ 3)) := by dsimp [N]; ring
      linarith
    rcases mul_eq_zero.mp hprod with h1 | h2 <;> omega
  let M : ℕ := 72 * B ^ 2
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith
  set F := (Icc (-2 * (B : ℤ)) (2 * (B : ℤ)) ×ˢ Icc (-2 * (B : ℤ)) (2 * (B : ℤ))).filter
    (fun p => h * (3 * (p.1 + p.2 + s + h) ^ 2 + h ^ 2) + 12 * s * p.1 * p.2 = 0)
  let φ : ℤ × ℤ → ℤ × ℤ := fun p => (3 * (h + s) * (p.1 + p.2 + h), 3 * (p.1 - p.2))
  have hinj : Function.Injective φ := by
    intro p1 p2 hEq
    have h1 : 3 * (h + s) * (p1.1 + p1.2 + h) = 3 * (h + s) * (p2.1 + p2.2 + h) := congr_arg Prod.fst hEq
    have h2 : 3 * (p1.1 - p1.2) = 3 * (p2.1 - p2.2) := congr_arg Prod.snd hEq
    have hsum : p1.1 + p1.2 = p2.1 + p2.2 := by
      have := mul_left_cancel₀ (by omega : 3 * (h + s) ≠ 0) h1; omega
    exact Prod.ext (by omega) (by omega)
  let T := (Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M).filter (fun q => q.1 ^ 2 - D * q.2 ^ 2 = N)
  have hsub : F.image φ ⊆ T := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hpm := mem_filter.mp hp; have hb := mem_product.mp hpm.1
    have ha := mem_Icc.mp hb.1; have hb' := mem_Icc.mp hb.2
    simp only [T, mem_filter, mem_product, mem_Icc, φ]
    have hX : |3 * (h + s) * (p.1 + p.2 + h)| ≤ (M : ℤ) := by
      have h1 : |h + s| ≤ 4 * (B : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have h2 : |p.1 + p.2 + h| ≤ 6 * (B : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      calc |3 * (h + s) * (p.1 + p.2 + h)|
          = 3 * |h + s| * |p.1 + p.2 + h| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 3 * (4 * (B : ℤ)) * (6 * (B : ℤ)) := by gcongr
        _ = (M : ℤ) := by simp [M]; ring
    have hY : |3 * (p.1 - p.2)| ≤ (M : ℤ) := by
      have h1 : |p.1 - p.2| ≤ 4 * (B : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hB1 : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
      have hBM : 12 * (B : ℤ) ≤ (M : ℤ) := by simp [M]; nlinarith
      calc |3 * (p.1 - p.2)| = 3 * |p.1 - p.2| := by rw [abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 3 * (4 * (B : ℤ)) := by gcongr
        _ ≤ (M : ℤ) := by linarith
    refine ⟨⟨abs_le.mp hX, abs_le.mp hY⟩, ?_⟩
    dsimp only [D, N]
    linear_combination 3 * (h + s) * hpm.2
  have hF_le : F.card ≤ 2 + 8 * (N.natAbs.divisors.card) ^ 2 * (Nat.log 2 (2 * M * D.natAbs) + 2) := by
    calc F.card = (F.image φ).card := (card_image_of_injective _ hinj).symm
      _ ≤ T.card := card_le_card hsub
      _ ≤ 2 + 8 * (N.natAbs.divisors.card) ^ 2 * (Nat.log 2 (2 * M * D.natAbs) + 2) :=
          pell_eq_card_bound D N hDpos hN_ne M hM1
  have hD_leZ : D ≤ 8 * (B : ℤ) ^ 2 := by
    have h1 : |s| ≤ 2 * (B : ℤ) := abs_le.mpr ⟨hs1, hs2⟩
    have h2 : |h + s| ≤ 4 * (B : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    calc D ≤ |D| := le_abs_self D
      _ = |s| * |h + s| := abs_mul s (h + s)
      _ ≤ (2 * (B : ℤ)) * (4 * (B : ℤ)) := by gcongr
      _ = 8 * (B : ℤ) ^ 2 := by ring
  have hD_le : D.natAbs ≤ 8 * B ^ 2 := by
    have hDZ : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg (by omega)
    have h1 : (D.natAbs : ℤ) ≤ ((8 * B ^ 2 : ℕ) : ℤ) := by
      rw [hDZ]; exact_mod_cast hD_leZ
    exact_mod_cast h1
  have hN_le : N.natAbs ≤ 672 * B ^ 4 := by
    have h1 : |h + s| ≤ 4 * (B : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have h2 : 0 ≤ 3 * h * D + h ^ 3 := by
      have : 0 ≤ h ^ 3 := pow_nonneg (by omega) 3
      have : 0 ≤ 3 * h * D := by nlinarith
      linarith
    have h3 : 3 * h * D + h ^ 3 ≤ 56 * (B : ℤ) ^ 3 := by
      have h3a : 3 * h * D ≤ 3 * (2 * (B : ℤ)) * (8 * (B : ℤ) ^ 2) := by nlinarith
      have h3b : h ^ 3 ≤ (2 * (B : ℤ)) ^ 3 := pow_le_pow_left₀ (by omega) hh2 3
      linarith
    have h4 : |N| ≤ 672 * (B : ℤ) ^ 4 := by
      calc |N| = 3 * |h + s| * |3 * h * D + h ^ 3| := by
            simp only [N, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
        _ = 3 * |h + s| * (3 * h * D + h ^ 3) := by rw [abs_of_nonneg h2]
        _ ≤ 3 * (4 * (B : ℤ)) * (56 * (B : ℤ) ^ 3) := by gcongr
        _ = 672 * (B : ℤ) ^ 4 := by ring
    have h5 : (N.natAbs : ℤ) = |N| := Int.natCast_natAbs N
    exact_mod_cast (h5.symm ▸ h4 : (N.natAbs : ℤ) ≤ 672 * (B : ℤ) ^ 4)
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hNpos : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN_ne
  have htau : (N.natAbs.divisors.card : ℝ) ≤ Cd * (672 : ℝ) ^ (1 / 96 : ℝ) * (B : ℝ) ^ (1 / 24 : ℝ) := by
    calc (N.natAbs.divisors.card : ℝ)
        ≤ Cd * (N.natAbs : ℝ) ^ (1 / 96 : ℝ) := hCd N.natAbs hNpos
      _ ≤ Cd * (672 * (B : ℝ) ^ 4) ^ (1 / 96 : ℝ) := by gcongr; exact_mod_cast hN_le
      _ = Cd * (672 : ℝ) ^ (1 / 96 : ℝ) * (B : ℝ) ^ (1 / 24 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (B : ℝ) 4,
            ← Real.rpow_mul hBpos.le]
          norm_num [mul_assoc]
  have hlog : ((Nat.log 2 (2 * M * D.natAbs) + 2 : ℕ) : ℝ) ≤ 200 * (B : ℝ) ^ (1 / 12 : ℝ) := by
    have hprod_le : 2 * M * D.natAbs ≤ 1152 * B ^ 4 := by
      have : 2 * M * D.natAbs ≤ 2 * (72 * B ^ 2) * (8 * B ^ 2) := by
        simp only [M]; gcongr
      nlinarith
    have hpow : (2 : ℝ) ^ (Nat.log 2 (2 * M * D.natAbs)) ≤ 1152 * (B : ℝ) ^ 4 := by
      have hDna : 1 ≤ D.natAbs := Int.natAbs_pos.mpr (by omega)
      have h1 : 2 ^ Nat.log 2 (2 * M * D.natAbs) ≤ 2 * M * D.natAbs :=
        Nat.pow_log_le_self 2 (by positivity)
      exact_mod_cast h1.trans hprod_le
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
          rw [this]; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have hlin : (Nat.log 2 (2 * M * D.natAbs) : ℝ) * Real.log 2 ≤
        48 * (1152 * (B : ℝ) ^ 4) ^ (1 / 48 : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at h1
      have h2 : Real.log (1152 * (B : ℝ) ^ 4) = 48 * Real.log ((1152 * (B : ℝ) ^ 4) ^ (1 / 48 : ℝ)) := by
        rw [Real.log_rpow (by positivity)]; ring
      have h3 : Real.log ((1152 * (B : ℝ) ^ 4) ^ (1 / 48 : ℝ)) ≤ (1152 * (B : ℝ) ^ 4) ^ (1 / 48 : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      linarith
    have h1152 : (1152 * (B : ℝ) ^ 4) ^ (1 / 48 : ℝ) ≤ 2 * (B : ℝ) ^ (1 / 12 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (B : ℝ) 4,
        ← Real.rpow_mul hBpos.le]
      have h1 : ((4 : ℕ) : ℝ) * (1 / 48 : ℝ) = 1 / 12 := by norm_num
      rw [h1]
      have h2 : (1152 : ℝ) ^ (1 / 48 : ℝ) ≤ 2 := by
        have h48 : ((1152 : ℝ) ^ (1 / 48 : ℝ)) ^ (48 : ℕ) ≤ (2 : ℝ) ^ (48 : ℕ) := by
          rw [← Real.rpow_natCast _ 48, ← Real.rpow_mul (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : 48 ≠ 0) (by norm_num) h48
      gcongr
    have hB12 : (1 : ℝ) ≤ (B : ℝ) ^ (1 / 12 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
    push_cast; nlinarith
  have hF_R : (F.card : ℝ) ≤ 2 + 8 * (N.natAbs.divisors.card : ℝ) ^ 2 *
      ((Nat.log 2 (2 * M * D.natAbs) + 2 : ℕ) : ℝ) := by exact_mod_cast hF_le
  have hB16 : ((B : ℝ) ^ (1 / 24 : ℝ)) ^ 2 * (B : ℝ) ^ (1 / 12 : ℝ) = (B : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hBpos.le, ← Real.rpow_add hBpos]; norm_num
  have hB16_1 : (1 : ℝ) ≤ (B : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
  have htau2 : (N.natAbs.divisors.card : ℝ) ^ 2 ≤
      (Cd * (672 : ℝ) ^ (1 / 96 : ℝ)) ^ 2 * ((B : ℝ) ^ (1 / 24 : ℝ)) ^ 2 := by
    calc (N.natAbs.divisors.card : ℝ) ^ 2
        ≤ (Cd * (672 : ℝ) ^ (1 / 96 : ℝ) * (B : ℝ) ^ (1 / 24 : ℝ)) ^ 2 := by gcongr
      _ = (Cd * (672 : ℝ) ^ (1 / 96 : ℝ)) ^ 2 * ((B : ℝ) ^ (1 / 24 : ℝ)) ^ 2 := by ring
  calc (F.card : ℝ)
      ≤ 2 + 8 * (N.natAbs.divisors.card : ℝ) ^ 2 * ((Nat.log 2 (2 * M * D.natAbs) + 2 : ℕ) : ℝ) := hF_R
    _ ≤ 2 + 8 * ((Cd * (672 : ℝ) ^ (1 / 96 : ℝ)) ^ 2 * ((B : ℝ) ^ (1 / 24 : ℝ)) ^ 2) *
          (200 * (B : ℝ) ^ (1 / 12 : ℝ)) := by gcongr
    _ = 2 + 8 * (Cd * (672 : ℝ) ^ (1 / 96 : ℝ)) ^ 2 * 200 *
          (((B : ℝ) ^ (1 / 24 : ℝ)) ^ 2 * (B : ℝ) ^ (1 / 12 : ℝ)) := by ring
    _ = 2 + 8 * (Cd * (672 : ℝ) ^ (1 / 96 : ℝ)) ^ 2 * 200 * (B : ℝ) ^ (1 / 6 : ℝ) := by rw [hB16]
    _ ≤ (2 + 8 * (Cd * (672 : ℝ) ^ (1 / 96 : ℝ)) ^ 2 * 200) * (B : ℝ) ^ (1 / 6 : ℝ) := by nlinarith

/-- Swap-sum bound for Wooley's divisor splitting:
`∑_{h=1}^{2 B} ∑_{d ∣ h, h ≤ d^3} (24 B / d) ≤ 2000 * B^(5/3)`. -/
lemma sum_divisor_cube_bound (B : ℕ) (hB : 1 ≤ B) :
    ∑ h ∈ Icc 1 (2 * B), ∑ d ∈ h.divisors.filter (fun d => h ≤ d ^ 3),
        (24 * (B : ℝ)) / (d : ℝ) ≤ 2000 * (B : ℝ) ^ (5 / 3 : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  let P := (Icc 1 (2 * B)).sigma (fun h => h.divisors.filter (fun d => h ≤ d ^ 3))
  let Q := (Icc 1 (2 * B)).sigma (fun d => Icc 1 (min (d ^ 2) (2 * B / d)))
  have hsum_eq : ∑ h ∈ Icc 1 (2 * B), ∑ d ∈ h.divisors.filter (fun d => h ≤ d ^ 3),
      (24 * (B : ℝ)) / (d : ℝ) = ∑ p ∈ P, (24 * (B : ℝ)) / (p.2 : ℝ) := by rw [Finset.sum_sigma]
  rw [hsum_eq]
  have hbij : ∑ p ∈ P, (24 * (B : ℝ)) / (p.2 : ℝ) = ∑ q ∈ Q, (24 * (B : ℝ)) / (q.1 : ℝ) := by
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨h, d⟩ hp
      simp only [P, mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors] at hp
      rcases hp with ⟨⟨hh1, hh2⟩, ⟨⟨hdh, _⟩, hle⟩⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdh (by omega)
      have hd2 : d ≤ 2 * B := (Nat.le_of_dvd (by omega) hdh).trans hh2
      have hq_mul : d * (h / d) = h := Nat.mul_div_cancel' hdh
      have hq1 : 1 ≤ h / d := Nat.one_le_iff_ne_zero.mpr fun h0 => by
        rw [h0, mul_zero] at hq_mul; omega
      have hq_le_d2 : h / d ≤ d ^ 2 := by
        have : d * (h / d) ≤ d * d ^ 2 := by rw [hq_mul]; nlinarith
        exact Nat.le_of_mul_le_mul_left this (by omega)
      simp only [Q, mem_sigma, mem_Icc]
      exact ⟨⟨hd1, hd2⟩, ⟨hq1, le_min hq_le_d2 (Nat.div_le_div_right hh2)⟩⟩
    · rintro ⟨h1, d1⟩ hp1 ⟨h2, d2⟩ hp2 hEq
      simp only [Sigma.mk.injEq, heq_eq_eq] at hEq
      rcases hEq with ⟨rfl, hqeq⟩
      simp only [P, mem_sigma, mem_filter, Nat.mem_divisors] at hp1 hp2
      have h1 : d1 * (h1 / d1) = h1 := Nat.mul_div_cancel' hp1.2.1.1
      have h2 : d1 * (h2 / d1) = h2 := Nat.mul_div_cancel' hp2.2.1.1
      rw [hqeq] at h1
      exact Sigma.ext (h1.symm.trans h2) (heq_of_eq rfl)
    · rintro ⟨d, q⟩ hq
      simp only [Q, mem_sigma, mem_Icc, le_min_iff] at hq
      rcases hq with ⟨⟨hd1, hd2⟩, ⟨hq1, hqd2, hqdiv⟩⟩
      have hdq_le : d * q ≤ 2 * B :=
        (Nat.mul_le_mul_left d hqdiv).trans (Nat.mul_div_le (2 * B) d)
      have hdq_pos : 1 ≤ d * q := by nlinarith
      refine ⟨⟨d * q, d⟩, ?_, ?_⟩
      · simp only [P, mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors]
        exact ⟨⟨hdq_pos, hdq_le⟩, ⟨⟨dvd_mul_right d q, by omega⟩, by nlinarith⟩⟩
      · simp [Nat.mul_div_cancel_left q (by omega : 0 < d)]
    · intro p _; rfl
  rw [hbij, Finset.sum_sigma]
  have hinner : ∀ d ∈ Icc 1 (2 * B),
      ∑ _q ∈ Icc 1 (min (d ^ 2) (2 * B / d)), (24 * (B : ℝ)) / (d : ℝ) =
      24 * (B : ℝ) * ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) / (d : ℝ) := by
    intro d _; simp [Nat.card_Icc]; ring
  rw [Finset.sum_congr rfl hinner]
  set r : ℝ := (2 * (B : ℝ)) ^ (1 / 3 : ℝ) with hr_def
  have hr_pos : 0 < r := by positivity
  have hr3 : r ^ 3 = 2 * (B : ℝ) := by
    rw [hr_def, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hr1 : 1 ≤ r := by
    have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have h2B1 : (1 : ℝ) ≤ 2 * (B : ℝ) := by linarith
    exact Real.one_le_rpow h2B1 (by norm_num)
  set K : ℕ := ⌊r⌋₊ with hK_def
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using hr1)
  have hKle : (K : ℝ) ≤ r := Nat.floor_le hr_pos.le
  have hrlt : r < (K : ℝ) + 1 := Nat.lt_floor_add_one r
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 (2 * B)) (fun d => d ≤ K)]
  have hpart1 : ∑ d ∈ (Icc 1 (2 * B)).filter (fun d => d ≤ K),
      24 * (B : ℝ) * ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) / (d : ℝ) ≤ 48 * (B : ℝ) * r ^ 2 := by
    calc ∑ d ∈ (Icc 1 (2 * B)).filter (fun d => d ≤ K),
          24 * (B : ℝ) * ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ (Icc 1 (2 * B)).filter (fun d => d ≤ K), 24 * (B : ℝ) * (K : ℝ) := by
          refine sum_le_sum fun d hd => ?_
          have hdm := mem_filter.mp hd
          have hd1 : 1 ≤ d := (mem_Icc.mp hdm.1).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
          have hmin : ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
            exact_mod_cast min_le_left (d ^ 2) (2 * B / d)
          have hdiv : ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) / (d : ℝ) ≤ (K : ℝ) := by
            rw [div_le_iff₀ hd_pos]
            have : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdm.2
            nlinarith
          calc 24 * (B : ℝ) * ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) / (d : ℝ)
              = 24 * (B : ℝ) * (((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) / (d : ℝ)) := by ring
            _ ≤ 24 * (B : ℝ) * (K : ℝ) := by gcongr
      _ = (((Icc 1 (2 * B)).filter (fun d => d ≤ K)).card : ℝ) * (24 * (B : ℝ) * (K : ℝ)) := by simp
      _ ≤ (K : ℝ) * (24 * (B : ℝ) * (K : ℝ)) := by
          gcongr
          have hsub : (Icc 1 (2 * B)).filter (fun d => d ≤ K) ⊆ Icc 1 K := fun d hd => by
            simp only [mem_filter, mem_Icc] at hd ⊢; exact ⟨hd.1.1, hd.2⟩
          exact_mod_cast (card_le_card hsub).trans (by simp [Nat.card_Icc])
      _ = 24 * (B : ℝ) * (K : ℝ) ^ 2 := by ring
      _ ≤ 48 * (B : ℝ) * r ^ 2 := by
          have hK2 : (K : ℝ) ^ 2 ≤ r ^ 2 := by gcongr
          nlinarith
  have hpart2 : ∑ d ∈ (Icc 1 (2 * B)).filter (fun d => ¬ d ≤ K),
      24 * (B : ℝ) * ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) / (d : ℝ) ≤ 192 * (B : ℝ) * r ^ 2 := by
    have hsub : (Icc 1 (2 * B)).filter (fun d => ¬ d ≤ K) ⊆ Icc (K + 1) (2 * B) := fun d hd => by
      simp only [mem_filter, mem_Icc] at hd ⊢; omega
    have htele : ∑ d ∈ Icc (K + 1) (2 * B), (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) ≤ 1 / (K : ℝ) := by
      by_cases hlt : 2 * B < K + 1
      · rw [Icc_eq_empty (by omega), sum_empty]; positivity
      have hshift : ∑ d ∈ Icc (K + 1) (2 * B), (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
          ∑ i ∈ range (2 * B - K), (1 / (((K + i : ℕ) : ℝ)) - 1 / (((K + (i + 1) : ℕ) : ℝ))) := by
        refine Finset.sum_bij (fun d _ => d - (K + 1)) ?_ ?_ ?_ ?_
        · intro d hd; simp only [mem_Icc] at hd; exact mem_range.mpr (by omega)
        · intro d1 hd1 d2 hd2 h; simp only [mem_Icc] at hd1 hd2; omega
        · intro i hi; rw [mem_range] at hi
          exact ⟨K + 1 + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro d hd; simp only [mem_Icc] at hd
          have h1 : (K + (d - (K + 1)) : ℕ) = d - 1 := by omega
          have h2 : (K + (d - (K + 1) + 1) : ℕ) = d := by omega
          rw [h1, h2, Nat.cast_sub (by omega : 1 ≤ d)]; simp
      rw [hshift, Finset.sum_range_sub' (fun i => 1 / ((K + i : ℕ) : ℝ)) (2 * B - K)]
      simp only [add_zero]
      have : 0 ≤ 1 / ((K + (2 * B - K) : ℕ) : ℝ) := by positivity
      linarith
    calc ∑ d ∈ (Icc 1 (2 * B)).filter (fun d => ¬ d ≤ K),
            24 * (B : ℝ) * ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ Icc (K + 1) (2 * B),
            24 * (B : ℝ) * ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ d ∈ Icc (K + 1) (2 * B),
            48 * (B : ℝ) ^ 2 * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
          refine sum_le_sum fun d hd => ?_
          have hd1 : K + 1 ≤ d := (mem_Icc.mp hd).1
          have hd2 : 2 ≤ d := by omega
          have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
          have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
            linarith
          have hmin : ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) ≤ 2 * (B : ℝ) / (d : ℝ) := by
            have h3 : ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) * (d : ℝ) ≤ 2 * (B : ℝ) := by
              have : min (d ^ 2) (2 * B / d) * d ≤ 2 * B :=
                (Nat.mul_le_mul_right d (min_le_right _ _)).trans (Nat.div_mul_le_self (2 * B) d)
              exact_mod_cast this
            rwa [le_div_iff₀ hd_pos]
          have hfrac : 1 / (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) := by
            have hsub_eq : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
              field_simp; ring
            rw [hsub_eq, one_div_le_one_div (by positivity) (by positivity)]
            nlinarith
          calc 24 * (B : ℝ) * ((min (d ^ 2) (2 * B / d) : ℕ) : ℝ) / (d : ℝ)
              ≤ 24 * (B : ℝ) * (2 * (B : ℝ) / (d : ℝ)) / (d : ℝ) := by gcongr
            _ = 48 * (B : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by ring
            _ ≤ 48 * (B : ℝ) ^ 2 * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by gcongr
      _ = 48 * (B : ℝ) ^ 2 * ∑ d ∈ Icc (K + 1) (2 * B), (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 48 * (B : ℝ) ^ 2 * (1 / (K : ℝ)) := by gcongr
      _ ≤ 192 * (B : ℝ) * r ^ 2 := by
          have hK_ge : r / 2 ≤ (K : ℝ) := by
            have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
            linarith
          have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
          have hinv : 1 / (K : ℝ) ≤ 2 / r := by rw [div_le_div_iff₀ hKpos hr_pos]; linarith
          calc 48 * (B : ℝ) ^ 2 * (1 / (K : ℝ))
              ≤ 48 * (B : ℝ) ^ 2 * (2 / r) := by gcongr
            _ = 48 * (B : ℝ) * (2 * (B : ℝ)) / r := by ring
            _ = 48 * (B : ℝ) * r ^ 3 / r := by rw [hr3]
            _ = 48 * (B : ℝ) * r ^ 2 := by field_simp
            _ ≤ 192 * (B : ℝ) * r ^ 2 := by nlinarith
  have hr2_le : r ^ 2 ≤ 2 * (B : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hr_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num) hBpos.le]
    have heq : (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = (2 / 3 : ℝ) := by norm_num
    rw [heq]
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    gcongr
  have hB53 : (B : ℝ) * (B : ℝ) ^ (2 / 3 : ℝ) = (B : ℝ) ^ (5 / 3 : ℝ) := by
    calc (B : ℝ) * (B : ℝ) ^ (2 / 3 : ℝ)
        = (B : ℝ) ^ (1 : ℝ) * (B : ℝ) ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = (B : ℝ) ^ ((1 : ℝ) + 2 / 3) := (Real.rpow_add hBpos 1 (2 / 3)).symm
      _ = (B : ℝ) ^ (5 / 3 : ℝ) := by norm_num
  have hfinal : 48 * (B : ℝ) * r ^ 2 + 192 * (B : ℝ) * r ^ 2 ≤ 2000 * (B : ℝ) ^ (5 / 3 : ℝ) := by
    have : 240 * (B : ℝ) * r ^ 2 ≤ 240 * (B : ℝ) * (2 * (B : ℝ) ^ (2 / 3 : ℝ)) := by gcongr
    nlinarith
  linarith

/-- Wooley (1995) bound for `k = 3`: `N_3^{(0)}(B) ≤ C * B^2`. -/
lemma nontriv_three_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ, 1 ≤ B → ((Nontriv 3 B).card : ℝ) ≤ C * (B : ℝ) ^ 2 := by
  obtain ⟨Cf, hCf0, hCf⟩ := wooley_quadratic_fiber_bound
  refine ⟨6000 * Cf, by positivity, fun B hB => ?_⟩
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  let Iset : Finset (Fin 3 × ℕ × ℕ × ℕ) :=
    (Finset.univ : Finset (Fin 3)).biUnion fun i =>
      (Icc 1 (2 * B)).biUnion fun h =>
        (h.divisors.filter (fun d => h ≤ d ^ 3)).biUnion fun d =>
          ((Icc 1 (2 * B)).filter (fun v => d ∣ 12 * v ∧ (i = 1 → h < v))).image
            (fun v => (i, h, d, v))
  let inFiber : (Fin 3 × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) → Prop := fun idx q =>
    let x := (q.1 : ℤ); let y := (q.2.1 : ℤ); let z := (q.2.2.1 : ℤ); let w := (q.2.2.2 : ℤ)
    y + z - w - x = (idx.2.1 : ℤ) ∧
    (idx.1 = 0 → w + x = (idx.2.2.2 : ℤ)) ∧
    (idx.1 = 1 → z - x = (idx.2.2.2 : ℤ)) ∧
    (idx.1 = 2 → w - z = (idx.2.2.2 : ℤ))
  have hcover : Nontriv 3 B ⊆ Iset.biUnion (fun idx => (Nontriv 3 B).filter (fun q => inFiber idx q)) := by
    intro ⟨x, y, z, w⟩ hq
    rw [mem_nontriv] at hq
    rcases hq with ⟨hx1, hx2, hy1, hy2, hz1, hz2, hw1, hw2, hxy, hyz, hzw, heq⟩
    have heqZ : (w : ℤ) ^ 3 + (x : ℤ) ^ 3 = (y : ℤ) ^ 3 + (z : ℤ) ^ 3 := by exact_mod_cast heq
    have hh_pos : 0 < (y : ℤ) + (z : ℤ) - (w : ℤ) - (x : ℤ) := by
      by_contra hle; push Not at hle
      have hwz : (y : ℤ) - (x : ℤ) ≤ (w : ℤ) - (z : ℤ) := by omega
      have hyx_pos : 0 < (y : ℤ) - (x : ℤ) := by omega
      have hyx2_pos : 0 < (y : ℤ) ^ 2 + (y : ℤ) * (x : ℤ) + (x : ℤ) ^ 2 := by nlinarith
      have hsq : (y : ℤ) ^ 2 + (y : ℤ) * (x : ℤ) + (x : ℤ) ^ 2 <
          (w : ℤ) ^ 2 + (w : ℤ) * (z : ℤ) + (z : ℤ) ^ 2 := by nlinarith
      have hcub : ((y : ℤ) - (x : ℤ)) * ((y : ℤ) ^ 2 + (y : ℤ) * (x : ℤ) + (x : ℤ) ^ 2) <
          ((w : ℤ) - (z : ℤ)) * ((w : ℤ) ^ 2 + (w : ℤ) * (z : ℤ) + (z : ℤ) ^ 2) :=
        mul_lt_mul' hwz hsq hyx2_pos.le (by omega)
      linarith [show ((w : ℤ) - (z : ℤ)) * ((w : ℤ) ^ 2 + (w : ℤ) * (z : ℤ) + (z : ℤ) ^ 2) =
        (w : ℤ) ^ 3 - (z : ℤ) ^ 3 by ring,
        show ((y : ℤ) - (x : ℤ)) * ((y : ℤ) ^ 2 + (y : ℤ) * (x : ℤ) + (x : ℤ) ^ 2) =
        (y : ℤ) ^ 3 - (x : ℤ) ^ 3 by ring]
    let hN : ℕ := y + z - w - x
    have hhZ : (hN : ℤ) = (y : ℤ) + (z : ℤ) - (w : ℤ) - (x : ℤ) := by omega
    have hh1 : 1 ≤ hN := by omega
    have hh2 : hN ≤ 2 * B := by omega
    let v1 : ℕ := w + x; let v2 : ℕ := z - x; let v3 : ℕ := w - z
    have hid : (hN : ℤ) * (3 * ((v1 : ℤ) - (v2 : ℤ) + (v3 : ℤ) + (hN : ℤ)) ^ 2 + (hN : ℤ) ^ 2) =
        12 * (v1 : ℤ) * (v2 : ℤ) * (v3 : ℤ) := by
      have hv1Z : (v1 : ℤ) = (w : ℤ) + (x : ℤ) := by omega
      have hv2Z : (v2 : ℤ) = (z : ℤ) - (x : ℤ) := by omega
      have hv3Z : (v3 : ℤ) = (w : ℤ) - (z : ℤ) := by omega
      rw [hhZ, hv1Z, hv2Z, hv3Z]; linear_combination -4 * heqZ
    have hdvd : hN ∣ (12 * v1) * v2 * v3 := by
      have hZ : (hN : ℤ) ∣ ((12 * v1 * v2 * v3 : ℕ) : ℤ) := by
        refine ⟨3 * ((v1 : ℤ) - (v2 : ℤ) + (v3 : ℤ) + (hN : ℤ)) ^ 2 + (hN : ℤ) ^ 2, ?_⟩
        push_cast; linarith
      exact Int.natCast_dvd_natCast.mp hZ
    let d1 := Nat.gcd hN (12 * v1); let h1 := hN / d1
    let d2 := Nat.gcd h1 v2; let d3 := h1 / d2
    have hd1_dvd : d1 ∣ hN := Nat.gcd_dvd_left _ _
    have hd1_v1 : d1 ∣ 12 * v1 := Nat.gcd_dvd_right _ _
    have hh1_mul : d1 * h1 = hN := Nat.mul_div_cancel' hd1_dvd
    have hh1_dvd : h1 ∣ v2 * v3 := by
      have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_left _ (by omega)
      have hcop : Nat.Coprime h1 ((12 * v1) / d1) := Nat.coprime_div_gcd_div_gcd hd1_pos
      have hdvd' : h1 ∣ ((12 * v1) / d1) * (v2 * v3) := by
        have h1' : d1 * h1 ∣ d1 * (((12 * v1) / d1) * (v2 * v3)) := by
          rw [hh1_mul, ← mul_assoc, Nat.mul_div_cancel' hd1_v1]; simpa [mul_assoc] using hdvd
        exact (mul_dvd_mul_iff_left hd1_pos.ne').mp h1'
      exact hcop.dvd_of_dvd_mul_left hdvd'
    have hd2_dvd : d2 ∣ h1 := Nat.gcd_dvd_left _ _
    have hd2_v2 : d2 ∣ v2 := Nat.gcd_dvd_right _ _
    have hd3_mul : d2 * d3 = h1 := Nat.mul_div_cancel' hd2_dvd
    have hd3_v3 : d3 ∣ v3 := by
      have hh1_pos : 0 < h1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hh1_mul; omega
      have hd2_pos : 0 < d2 := Nat.gcd_pos_of_pos_left _ hh1_pos
      have hcop : Nat.Coprime d3 (v2 / d2) := Nat.coprime_div_gcd_div_gcd hd2_pos
      have hdvd' : d3 ∣ (v2 / d2) * v3 := by
        have h1' : d2 * d3 ∣ d2 * ((v2 / d2) * v3) := by
          rw [hd3_mul, ← mul_assoc, Nat.mul_div_cancel' hd2_v2]; exact hh1_dvd
        exact (mul_dvd_mul_iff_left hd2_pos.ne').mp h1'
      exact hcop.dvd_of_dvd_mul_left hdvd'
    have hprod_d : d1 * d2 * d3 = hN := by rw [mul_assoc, hd3_mul, hh1_mul]
    have hmax : hN ≤ d1 ^ 3 ∨ hN ≤ d2 ^ 3 ∨ hN ≤ d3 ^ 3 := by
      by_contra h; push Not at h
      have h1 : d1 ^ 3 * d2 ^ 3 * d3 ^ 3 = hN ^ 3 := by rw [← hprod_d]; ring
      have h2 : d1 ^ 3 * d2 ^ 3 < hN * hN := Nat.mul_lt_mul'' h.1 h.2.1
      have h3 : (d1 ^ 3 * d2 ^ 3) * d3 ^ 3 < (hN * hN) * hN := Nat.mul_lt_mul'' h2 h.2.2
      have h4 : (hN * hN) * hN = hN ^ 3 := by ring
      omega
    have hmem_nt : (x, y, z, w) ∈ Nontriv 3 B :=
      mem_nontriv.mpr ⟨hx1, hx2, hy1, hy2, hz1, hz2, hw1, hw2, hxy, hyz, hzw, heq⟩
    simp only [mem_biUnion, mem_filter]
    rcases hmax with hle1 | hle2 | hle3
    · refine ⟨(0, hN, d1, v1), ?_, hmem_nt, ?_⟩
      · simp only [Iset, mem_biUnion, mem_univ, true_and, mem_Icc, mem_filter, Nat.mem_divisors, mem_image]
        exact ⟨0, hN, ⟨hh1, hh2⟩, d1, ⟨⟨hd1_dvd, by omega⟩, hle1⟩, v1,
          ⟨⟨by omega, by omega⟩, hd1_v1, fun h => absurd h (by decide)⟩, rfl⟩
      · dsimp only [inFiber]
        exact ⟨hhZ.symm, fun _ => by simp [v1], fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · refine ⟨(1, hN, d2, v2), ?_, hmem_nt, ?_⟩
      · simp only [Iset, mem_biUnion, mem_univ, true_and, mem_Icc, mem_filter, Nat.mem_divisors, mem_image]
        exact ⟨1, hN, ⟨hh1, hh2⟩, d2, ⟨⟨dvd_trans hd2_dvd (hh1_mul ▸ dvd_mul_left h1 d1), by omega⟩, hle2⟩, v2,
          ⟨⟨by omega, by omega⟩, dvd_mul_of_dvd_right hd2_v2 12, fun _ => by omega⟩, rfl⟩
      · dsimp only [inFiber]
        exact ⟨hhZ.symm, fun h => absurd h (by decide), fun _ => by dsimp [v2]; omega, fun h => absurd h (by decide)⟩
    · refine ⟨(2, hN, d3, v3), ?_, hmem_nt, ?_⟩
      · simp only [Iset, mem_biUnion, mem_univ, true_and, mem_Icc, mem_filter, Nat.mem_divisors, mem_image]
        exact ⟨2, hN, ⟨hh1, hh2⟩, d3, ⟨⟨dvd_trans (hd3_mul ▸ dvd_mul_left d3 d2) (hh1_mul ▸ dvd_mul_left h1 d1), by omega⟩, hle3⟩, v3,
          ⟨⟨by omega, by omega⟩, dvd_mul_of_dvd_right hd3_v3 12, fun h => absurd h (by decide)⟩, rfl⟩
      · dsimp only [inFiber]
        exact ⟨hhZ.symm, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => by dsimp [v3]; omega⟩
  have hfiber_le : ∀ idx ∈ Iset,
      (((Nontriv 3 B).filter (fun q => inFiber idx q)).card : ℝ) ≤ Cf * (B : ℝ) ^ (1 / 6 : ℝ) := by
    rintro ⟨i, h, d, v⟩ hidx
    simp only [Iset, mem_biUnion, mem_univ, true_and, mem_Icc, mem_filter, Nat.mem_divisors,
      mem_image, Prod.mk.injEq] at hidx
    obtain ⟨i', h', ⟨hh1, hh2⟩, d', _, v', ⟨⟨hv1, hv2⟩, _, hlt1⟩, hi_eq, hh_eq, hd_eq, hv_eq⟩ := hidx
    subst hi_eq; subst hh_eq; subst hd_eq; subst hv_eq
    let s : ℤ := if i' = 1 then -(v' : ℤ) else (v' : ℤ)
    have hs1 : -2 * (B : ℤ) ≤ s := by dsimp [s]; split_ifs <;> omega
    have hs2 : s ≤ 2 * (B : ℤ) := by dsimp [s]; split_ifs <;> omega
    have hs0 : s ≠ 0 := by dsimp [s]; split_ifs <;> omega
    have hDpos : 0 < s * ((h' : ℤ) + s) := by
      dsimp [s]; split_ifs with hi
      · have hv_gt := hlt1 hi; nlinarith
      · nlinarith
    let box := (Icc (-2 * (B : ℤ)) (2 * (B : ℤ)) ×ˢ Icc (-2 * (B : ℤ)) (2 * (B : ℤ))).filter
      (fun p => (h' : ℤ) * (3 * (p.1 + p.2 + s + (h' : ℤ)) ^ 2 + (h' : ℤ) ^ 2) + 12 * s * p.1 * p.2 = 0)
    let mapQ : ℕ × ℕ × ℕ × ℕ → ℤ × ℤ := fun q =>
      let x := (q.1 : ℤ); let z := (q.2.2.1 : ℤ); let w := (q.2.2.2 : ℤ)
      if i' = 0 then (-(z - x), w - z)
      else if i' = 1 then (w + x, w - z)
      else (w + x, -(z - x))
    have hinj : Set.InjOn mapQ (((Nontriv 3 B).filter (fun q => inFiber (i', h', d', v') q)) : Set (ℕ × ℕ × ℕ × ℕ)) := by
      rintro ⟨x1, y1, z1, w1⟩ hq1 ⟨x2, y2, z2, w2⟩ hq2 hEq
      have hm1 := mem_filter.mp hq1; have hm2 := mem_filter.mp hq2
      rcases hm1.2 with ⟨hh_1, hi0_1, hi1_1, hi2_1⟩
      rcases hm2.2 with ⟨hh_2, hi0_2, hi1_2, hi2_2⟩
      have hheq : (y1 : ℤ) + (z1 : ℤ) - (w1 : ℤ) - (x1 : ℤ) =
          (y2 : ℤ) + (z2 : ℤ) - (w2 : ℤ) - (x2 : ℤ) := hh_1.trans hh_2.symm
      fin_cases i'
      · have hv1eq : (w1 : ℤ) + (x1 : ℤ) = (w2 : ℤ) + (x2 : ℤ) := (hi0_1 rfl).trans (hi0_2 rfl).symm
        have he1 : -((z1 : ℤ) - (x1 : ℤ)) = -((z2 : ℤ) - (x2 : ℤ)) := by
          simpa [mapQ] using congr_arg Prod.fst hEq
        have he2 : (w1 : ℤ) - (z1 : ℤ) = (w2 : ℤ) - (z2 : ℤ) := by
          simpa [mapQ] using congr_arg Prod.snd hEq
        have hx : (x1 : ℤ) = x2 := by linarith
        have hz : (z1 : ℤ) = z2 := by linarith
        have hw : (w1 : ℤ) = w2 := by linarith
        have hy : (y1 : ℤ) = y2 := by linarith
        exact Prod.ext (Int.ofNat.inj hx) (Prod.ext (Int.ofNat.inj hy) (Prod.ext (Int.ofNat.inj hz) (Int.ofNat.inj hw)))
      · have hv2eq : (z1 : ℤ) - (x1 : ℤ) = (z2 : ℤ) - (x2 : ℤ) := (hi1_1 rfl).trans (hi1_2 rfl).symm
        have he1 : (w1 : ℤ) + (x1 : ℤ) = (w2 : ℤ) + (x2 : ℤ) := by
          simpa [mapQ] using congr_arg Prod.fst hEq
        have he2 : (w1 : ℤ) - (z1 : ℤ) = (w2 : ℤ) - (z2 : ℤ) := by
          simpa [mapQ] using congr_arg Prod.snd hEq
        have hx : (x1 : ℤ) = x2 := by linarith
        have hz : (z1 : ℤ) = z2 := by linarith
        have hw : (w1 : ℤ) = w2 := by linarith
        have hy : (y1 : ℤ) = y2 := by linarith
        exact Prod.ext (Int.ofNat.inj hx) (Prod.ext (Int.ofNat.inj hy) (Prod.ext (Int.ofNat.inj hz) (Int.ofNat.inj hw)))
      · have hv3eq : (w1 : ℤ) - (z1 : ℤ) = (w2 : ℤ) - (z2 : ℤ) := (hi2_1 rfl).trans (hi2_2 rfl).symm
        have he1 : (w1 : ℤ) + (x1 : ℤ) = (w2 : ℤ) + (x2 : ℤ) := by
          simpa [mapQ] using congr_arg Prod.fst hEq
        have he2 : -((z1 : ℤ) - (x1 : ℤ)) = -((z2 : ℤ) - (x2 : ℤ)) := by
          simpa [mapQ] using congr_arg Prod.snd hEq
        have hx : (x1 : ℤ) = x2 := by linarith
        have hz : (z1 : ℤ) = z2 := by linarith
        have hw : (w1 : ℤ) = w2 := by linarith
        have hy : (y1 : ℤ) = y2 := by linarith
        exact Prod.ext (Int.ofNat.inj hx) (Prod.ext (Int.ofNat.inj hy) (Prod.ext (Int.ofNat.inj hz) (Int.ofNat.inj hw)))
    have hsub : ((Nontriv 3 B).filter (fun q => inFiber (i', h', d', v') q)).image mapQ ⊆ box := by
      intro p hp
      obtain ⟨⟨x, y, z, w⟩, hq, rfl⟩ := mem_image.mp hp
      have hm := mem_filter.mp hq
      rcases mem_nontriv.mp hm.1 with ⟨hx1, hx2, hy1, hy2, hz1, hz2, hw1, hw2, hxy, hyz, hzw, heq⟩
      have heqZ : (w : ℤ) ^ 3 + (x : ℤ) ^ 3 = (y : ℤ) ^ 3 + (z : ℤ) ^ 3 := by exact_mod_cast heq
      rcases hm.2 with ⟨hh_q, hi0_q, hi1_q, hi2_q⟩
      simp only [box, mem_filter, mem_product, mem_Icc, mapQ]
      fin_cases i'
      · simp only [Fin.zero_eta, Fin.reduceEq, ↓reduceIte, s]
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
        rw [← hh_q, ← hi0_q rfl]; linear_combination -4 * heqZ
      · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, s]
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
        rw [← hh_q, ← hi1_q rfl]; linear_combination -4 * heqZ
      · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, s]
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
        rw [← hh_q, ← hi2_q rfl]; linear_combination -4 * heqZ
    have hcard_le : ((Nontriv 3 B).filter (fun q => inFiber (i', h', d', v') q)).card ≤ box.card := by
      calc ((Nontriv 3 B).filter (fun q => inFiber (i', h', d', v') q)).card
          = (((Nontriv 3 B).filter (fun q => inFiber (i', h', d', v') q)).image mapQ).card :=
            (card_image_of_injOn hinj).symm
        _ ≤ box.card := card_le_card hsub
    exact (Nat.cast_le.mpr hcard_le).trans (hCf B hB (h' : ℤ) s (by omega) (by omega) hs1 hs2 hs0 hDpos)
  have hIset_le : (Iset.card : ℝ) ≤ 6000 * (B : ℝ) ^ (5 / 3 : ℝ) := by
    have hcount_v : ∀ d : ℕ, 1 ≤ d →
        (((Icc 1 (2 * B)).filter (fun v => d ∣ 12 * v)).card : ℝ) ≤ 24 * (B : ℝ) / (d : ℝ) := by
      intro d hd
      let g := Nat.gcd d 12; let d' := d / g
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left 12 (by omega)
      have hg_le12 : g ≤ 12 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right d 12)
      have hdg : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d 12)
      have hd'_pos : 1 ≤ d' := Nat.one_le_iff_ne_zero.mpr fun h0 => by
        rw [h0, mul_zero] at hdg; omega
      have hcop : Nat.Coprime d' (12 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hsub : (Icc 1 (2 * B)).filter (fun v => d ∣ 12 * v) ⊆
          (Icc 1 (2 * B / d')).image (fun m => d' * m) := by
        intro v hv
        simp only [mem_filter, mem_Icc, mem_image] at hv ⊢
        have hdvd' : d' ∣ v := by
          have h1 : d' ∣ (12 / g) * v := by
            have h2 : g * d' ∣ g * ((12 / g) * v) := by
              rw [hdg, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d 12)]; exact hv.2
            exact (mul_dvd_mul_iff_left (by omega)).mp h2
          exact hcop.dvd_of_dvd_mul_left h1
        obtain ⟨m, hm⟩ := hdvd'
        refine ⟨m, ⟨?_, ?_⟩, hm.symm⟩
        · exact Nat.one_le_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hm; omega
        · rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← hm]; exact hv.1.2
      have hcardN : ((Icc 1 (2 * B)).filter (fun v => d ∣ 12 * v)).card ≤ 2 * B / d' :=
        (card_le_card hsub).trans (card_image_le.trans (by simp [Nat.card_Icc]))
      rw [le_div_iff₀ (by positivity)]
      have h2 : (2 * B / d') * d ≤ 24 * B := by
        calc (2 * B / d') * d = g * ((2 * B / d') * d') := by rw [← hdg]; ring
          _ ≤ 12 * (2 * B) := Nat.mul_le_mul hg_le12 (Nat.div_mul_le_self (2 * B) d')
          _ = 24 * B := by ring
      exact_mod_cast (Nat.mul_le_mul_right d hcardN).trans h2
    have hIset_card : (Iset.card : ℝ) ≤
        ∑ _i : Fin 3, ∑ h ∈ Icc 1 (2 * B), ∑ d ∈ h.divisors.filter (fun d => h ≤ d ^ 3),
          (24 * (B : ℝ)) / (d : ℝ) := by
      have h1 : Iset.card ≤
          ∑ i : Fin 3, ∑ h ∈ Icc 1 (2 * B), ∑ d ∈ h.divisors.filter (fun d => h ≤ d ^ 3),
            ((Icc 1 (2 * B)).filter (fun v => d ∣ 12 * v ∧ (i = 1 → h < v))).card :=
        card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le.trans (sum_le_sum fun _ _ =>
          card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)))
      calc (Iset.card : ℝ)
          ≤ ∑ i : Fin 3, ∑ h ∈ Icc 1 (2 * B), ∑ d ∈ h.divisors.filter (fun d => h ≤ d ^ 3),
              (((Icc 1 (2 * B)).filter (fun v => d ∣ 12 * v ∧ (i = 1 → h < v))).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ∑ _i : Fin 3, ∑ h ∈ Icc 1 (2 * B), ∑ d ∈ h.divisors.filter (fun d => h ≤ d ^ 3),
              (24 * (B : ℝ)) / (d : ℝ) := by
            refine sum_le_sum fun i _ => sum_le_sum fun h hh => sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
              (by have := (mem_Icc.mp hh).1; omega)
            have hsub' : (Icc 1 (2 * B)).filter (fun v => d ∣ 12 * v ∧ (i = 1 → h < v)) ⊆
                (Icc 1 (2 * B)).filter (fun v => d ∣ 12 * v) := fun v hv =>
              mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
            exact (Nat.cast_le.mpr (card_le_card hsub')).trans (hcount_v d hd1)
    calc (Iset.card : ℝ)
        ≤ ∑ _i : Fin 3, ∑ h ∈ Icc 1 (2 * B), ∑ d ∈ h.divisors.filter (fun d => h ≤ d ^ 3),
            (24 * (B : ℝ)) / (d : ℝ) := hIset_card
      _ ≤ ∑ _i : Fin 3, (2000 * (B : ℝ) ^ (5 / 3 : ℝ)) := sum_le_sum fun _ _ => sum_divisor_cube_bound B hB
      _ = 6000 * (B : ℝ) ^ (5 / 3 : ℝ) := by simp; ring
  have htotal : ((Nontriv 3 B).card : ℝ) ≤ (Iset.card : ℝ) * (Cf * (B : ℝ) ^ (1 / 6 : ℝ)) := by
    have h1 : (Nontriv 3 B).card ≤ ∑ idx ∈ Iset, ((Nontriv 3 B).filter (fun q => inFiber idx q)).card :=
      (card_le_card hcover).trans card_biUnion_le
    calc ((Nontriv 3 B).card : ℝ)
        ≤ ∑ idx ∈ Iset, (((Nontriv 3 B).filter (fun q => inFiber idx q)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _idx ∈ Iset, (Cf * (B : ℝ) ^ (1 / 6 : ℝ)) := sum_le_sum hfiber_le
      _ = (Iset.card : ℝ) * (Cf * (B : ℝ) ^ (1 / 6 : ℝ)) := by simp
  have hexp : (B : ℝ) ^ (5 / 3 : ℝ) * (B : ℝ) ^ (1 / 6 : ℝ) ≤ (B : ℝ) ^ 2 := by
    rw [← Real.rpow_add hBpos, ← Real.rpow_natCast (B : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  calc ((Nontriv 3 B).card : ℝ)
      ≤ (Iset.card : ℝ) * (Cf * (B : ℝ) ^ (1 / 6 : ℝ)) := htotal
    _ ≤ (6000 * (B : ℝ) ^ (5 / 3 : ℝ)) * (Cf * (B : ℝ) ^ (1 / 6 : ℝ)) := by gcongr
    _ = 6000 * Cf * ((B : ℝ) ^ (5 / 3 : ℝ) * (B : ℝ) ^ (1 / 6 : ℝ)) := by ring
    _ ≤ 6000 * Cf * (B : ℝ) ^ 2 := by gcongr

/- ### Section 4: CRT Lattice Cover and 2D Gauss Lattice Reduction -/

/-- Number of `k`-th roots of unity in `ZMod ξ` for squarefree `ξ ≥ 1` is `≤ k ^ ω(ξ)`. -/
lemma zmod_pow_eq_one_card (k : ℕ) (hk : 1 ≤ k) :
    ∀ ξ : ℕ, [NeZero ξ] → Squarefree ξ →
      (Finset.univ.filter (fun lam : ZMod ξ => lam ^ k = 1)).card ≤ k ^ ξ.primeFactors.card := by
  intro ξ
  induction ξ using Nat.strongRecOn with
  | ind ξ ih =>
    intro hne hsf
    have hξ1 : 1 ≤ ξ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne ξ)
    by_cases h1 : ξ = 1
    · subst h1
      calc (Finset.univ.filter (fun lam : ZMod 1 => lam ^ k = 1)).card
          ≤ (Finset.univ : Finset (ZMod 1)).card := card_filter_le _ _
        _ = 1 := by simp
        _ = k ^ (1 : ℕ).primeFactors.card := by simp
    set p := ξ.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpξ : p ∣ ξ := Nat.minFac_dvd ξ
    set b := ξ / p
    have hpb : p * b = ξ := Nat.mul_div_cancel' hpξ
    have hnb : ¬ p ∣ b := fun hpb' =>
      Nat.squarefree_iff_prime_squarefree.mp hsf p hp
        (by rw [← hpb]; exact mul_dvd_mul_left p hpb')
    have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hnb
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hpb; omega
    have hblt : b < ξ := by
      calc b = 1 * b := (one_mul b).symm
        _ < p * b := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
        _ = ξ := hpb
    have hsfb : Squarefree b := hsf.squarefree_of_dvd (hpb ▸ dvd_mul_left b p)
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero b := ⟨by omega⟩
    have ihb := ih b hblt hsfb
    let crt : ZMod ξ ≃+* ZMod p × ZMod b :=
      (ZMod.ringEquivCongr hpb.symm).trans (ZMod.chineseRemainder hcop)
    set Sξ := Finset.univ.filter (fun lam : ZMod ξ => lam ^ k = 1)
    set Sp := Finset.univ.filter (fun lam : ZMod p => lam ^ k = 1)
    set Sb := Finset.univ.filter (fun lam : ZMod b => lam ^ k = 1)
    have hcard_eq : Sξ.card = Sp.card * Sb.card := by
      rw [← card_product]
      refine Finset.card_bij (fun x _ => crt x) ?_ ?_ ?_
      · intro x hx
        have hmap := congr_arg crt (mem_filter.mp hx).2
        rw [map_pow, map_one] at hmap
        simp only [mem_product, Sp, Sb, mem_filter, mem_univ, true_and]
        exact ⟨congr_arg Prod.fst hmap, congr_arg Prod.snd hmap⟩
      · intro x1 _ x2 _ h; exact crt.injective h
      · intro y hy
        simp only [mem_product, Sp, Sb, mem_filter, mem_univ, true_and] at hy
        refine ⟨crt.symm y, ?_, crt.apply_symm_apply y⟩
        simp only [Sξ, mem_filter, mem_univ, true_and]
        apply crt.injective
        rw [map_pow, crt.apply_symm_apply, map_one]
        exact Prod.ext hy.1 hy.2
    have hSp : Sp.card ≤ k := by
      have : Fact p.Prime := ⟨hp⟩
      let f : (ZMod p)[X] := X ^ k - 1
      have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega : k ≠ 0)
      have hf_ne : f ≠ 0 := hf_monic.ne_zero
      have hf_deg : f.natDegree = k := Polynomial.natDegree_X_pow_sub_C
      have hsub : Sp ⊆ f.roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
        have hx1 : x ^ k = 1 := (mem_filter.mp hx).2
        simp [f, hx1]
      calc Sp.card ≤ f.roots.toFinset.card := card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
        _ = k := hf_deg
    have hpf : ξ.primeFactors.card = b.primeFactors.card + 1 := by
      have heq : ξ.primeFactors = insert p b.primeFactors := by
        rw [← hpb, Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
        simp
      have hpnot : p ∉ b.primeFactors := fun hmem => hnb (Nat.dvd_of_mem_primeFactors hmem)
      rw [heq, card_insert_of_notMem hpnot]
    calc Sξ.card = Sp.card * Sb.card := hcard_eq
      _ ≤ k * k ^ b.primeFactors.card := Nat.mul_le_mul hSp ihb
      _ = k ^ ξ.primeFactors.card := by rw [hpf, pow_succ']

/-- CRT lattice cover: if squarefree `ξ ≥ 1` divides `w^k - y^k`, then `∃ λ ∈ ZMod ξ` with
`λ^k = 1` and `ξ ∣ (w - λ.val * y)`. -/
lemma lattice_cover_pow_sub (k : ℕ) (hk : 1 ≤ k) :
    ∀ ξ : ℕ, [NeZero ξ] → Squarefree ξ → ∀ w y : ℤ, (ξ : ℤ) ∣ w ^ k - y ^ k →
      ∃ lam : ZMod ξ, lam ^ k = 1 ∧ (ξ : ℤ) ∣ (w - (lam.val : ℤ) * y) := by
  intro ξ
  induction ξ using Nat.strongRecOn with
  | ind ξ ih =>
    intro hne hsf w y hdvd
    have hξ1 : 1 ≤ ξ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne ξ)
    by_cases h1 : ξ = 1
    · subst h1
      exact ⟨0, Subsingleton.elim _ _, one_dvd _⟩
    set p := ξ.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpξ : p ∣ ξ := Nat.minFac_dvd ξ
    set b := ξ / p
    have hpb : p * b = ξ := Nat.mul_div_cancel' hpξ
    have hnb : ¬ p ∣ b := fun hpb' =>
      Nat.squarefree_iff_prime_squarefree.mp hsf p hp
        (by rw [← hpb]; exact mul_dvd_mul_left p hpb')
    have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hnb
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hpb; omega
    have hblt : b < ξ := by
      calc b = 1 * b := (one_mul b).symm
        _ < p * b := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
        _ = ξ := hpb
    have hsfb : Squarefree b := hsf.squarefree_of_dvd (hpb ▸ dvd_mul_left b p)
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero b := ⟨by omega⟩
    have : Fact p.Prime := ⟨hp⟩
    have hbdvd : (b : ℤ) ∣ w ^ k - y ^ k :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (hpb ▸ dvd_mul_left b p)) hdvd
    have hpdvd : (p : ℤ) ∣ w ^ k - y ^ k :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpξ) hdvd
    obtain ⟨lam_b, hlb1, hlb_dvd⟩ := ih b hblt hsfb w y hbdvd
    have hlb_eq : (w : ZMod b) = lam_b * (y : ZMod b) := by
      have h0 : ((w - (lam_b.val : ℤ) * y : ℤ) : ZMod b) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hlb_dvd
      push_cast at h0; simp only [ZMod.natCast_zmod_val] at h0
      exact sub_eq_zero.mp h0
    have hwp_yp : (w : ZMod p) ^ k = (y : ZMod p) ^ k := by
      have h0 : ((w ^ k - y ^ k : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpdvd
      push_cast at h0; exact sub_eq_zero.mp h0
    obtain ⟨lam_p, hlp1, hlp_eq⟩ : ∃ lam_p : ZMod p, lam_p ^ k = 1 ∧ (w : ZMod p) = lam_p * (y : ZMod p) := by
      by_cases hy0 : (y : ZMod p) = 0
      · refine ⟨1, one_pow k, ?_⟩
        rw [hy0, zero_pow (by omega : k ≠ 0)] at hwp_yp
        rw [hy0, mul_zero]
        exact pow_eq_zero_iff (by omega : k ≠ 0) |>.mp hwp_yp
      · refine ⟨(w : ZMod p) * (y : ZMod p)⁻¹, ?_, ?_⟩
        · rw [mul_pow, hwp_yp, ← mul_pow, mul_inv_cancel₀ hy0, one_pow]
        · rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one]
    let crt : ZMod ξ ≃+* ZMod p × ZMod b :=
      (ZMod.ringEquivCongr hpb.symm).trans (ZMod.chineseRemainder hcop)
    let lam : ZMod ξ := crt.symm (lam_p, lam_b)
    have hcrt_lam : crt lam = (lam_p, lam_b) := crt.apply_symm_apply _
    refine ⟨lam, ?_, ?_⟩
    · apply crt.injective
      rw [map_pow, hcrt_lam, map_one]
      exact Prod.ext hlp1 hlb1
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; simp only [ZMod.natCast_zmod_val]
      apply crt.injective
      rw [map_sub, map_mul, map_intCast, map_intCast, map_zero, hcrt_lam]
      exact Prod.ext (sub_eq_zero.mpr hlp_eq) (sub_eq_zero.mpr hlb_eq)

/-- 2D Gauss lattice reduction: every rank-2 lattice in `ℤ^2` has a Gauss-reduced basis
with the same determinant magnitude and `ℤ`-span. -/
lemma gauss_reduce_2d (e1 e2 : ℤ × ℤ) (hdet : 0 < |e1.1 * e2.2 - e1.2 * e2.1|) :
    ∃ b1 b2 : ℤ × ℤ,
      |b1.1 * b2.2 - b1.2 * b2.1| = |e1.1 * e2.2 - e1.2 * e2.1| ∧
      (∀ w y : ℤ, (∃ r u : ℤ, w = r * e1.1 + u * e2.1 ∧ y = r * e1.2 + u * e2.2) ↔
                  (∃ r u : ℤ, w = r * b1.1 + u * b2.1 ∧ y = r * b1.2 + u * b2.2)) ∧
      b1.1 ^ 2 + b1.2 ^ 2 ≤ b2.1 ^ 2 + b2.2 ^ 2 ∧
      2 * |b1.1 * b2.1 + b1.2 * b2.2| ≤ b1.1 ^ 2 + b1.2 ^ 2 := by
  suffices h : ∀ N : ℕ, ∀ v1 v2 : ℤ × ℤ,
      (v1.1 ^ 2 + v1.2 ^ 2 + v2.1 ^ 2 + v2.2 ^ 2).natAbs ≤ N →
      0 < |v1.1 * v2.2 - v1.2 * v2.1| →
      ∃ b1 b2 : ℤ × ℤ,
        |b1.1 * b2.2 - b1.2 * b2.1| = |v1.1 * v2.2 - v1.2 * v2.1| ∧
        (∀ w y : ℤ, (∃ r u : ℤ, w = r * v1.1 + u * v2.1 ∧ y = r * v1.2 + u * v2.2) ↔
                    (∃ r u : ℤ, w = r * b1.1 + u * b2.1 ∧ y = r * b1.2 + u * b2.2)) ∧
        b1.1 ^ 2 + b1.2 ^ 2 ≤ b2.1 ^ 2 + b2.2 ^ 2 ∧
        2 * |b1.1 * b2.1 + b1.2 * b2.2| ≤ b1.1 ^ 2 + b1.2 ^ 2 by
    exact h _ e1 e2 le_rfl hdet
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro v1 v2 hN hdetv
    -- First order (u1, u2) so ‖u1‖^2 ≤ ‖u2‖^2
    obtain ⟨u1, u2, hdet_u, hspan_u, hnorm_u, hsum_u⟩ :
        ∃ u1 u2 : ℤ × ℤ,
          |u1.1 * u2.2 - u1.2 * u2.1| = |v1.1 * v2.2 - v1.2 * v2.1| ∧
          (∀ w y : ℤ, (∃ r u : ℤ, w = r * v1.1 + u * v2.1 ∧ y = r * v1.2 + u * v2.2) ↔
                      (∃ r u : ℤ, w = r * u1.1 + u * u2.1 ∧ y = r * u1.2 + u * u2.2)) ∧
          u1.1 ^ 2 + u1.2 ^ 2 ≤ u2.1 ^ 2 + u2.2 ^ 2 ∧
          u1.1 ^ 2 + u1.2 ^ 2 + u2.1 ^ 2 + u2.2 ^ 2 = v1.1 ^ 2 + v1.2 ^ 2 + v2.1 ^ 2 + v2.2 ^ 2 := by
      by_cases hle : v1.1 ^ 2 + v1.2 ^ 2 ≤ v2.1 ^ 2 + v2.2 ^ 2
      · exact ⟨v1, v2, rfl, fun _ _ => Iff.rfl, hle, rfl⟩
      · refine ⟨v2, v1, ?_, ?_, by omega, by ring⟩
        · rw [show v2.1 * v1.2 - v2.2 * v1.1 = -(v1.1 * v2.2 - v1.2 * v2.1) by ring, abs_neg]
        · intro w y; constructor <;> rintro ⟨r, u, hw, hy⟩ <;> exact ⟨u, r, by linarith, by linarith⟩
    let d : ℤ := u1.1 ^ 2 + u1.2 ^ 2
    let dot : ℤ := u1.1 * u2.1 + u1.2 * u2.2
    have hd_pos : 0 < d := by
      by_contra hle
      have hle' : u1.1 ^ 2 + u1.2 ^ 2 ≤ 0 := by dsimp [d] at hle; omega
      have hu1 : u1.1 = 0 ∧ u1.2 = 0 := ⟨by nlinarith only [hle'], by nlinarith only [hle']⟩
      rw [hu1.1, hu1.2] at hdet_u
      simp at hdet_u; omega
    by_cases hred : 2 * |dot| ≤ d
    · exact ⟨u1, u2, hdet_u, hspan_u, hnorm_u, hred⟩
    · -- Reduce u2 by q * u1 where q = (2 * dot + d) / (2 * d)
      let q : ℤ := (2 * dot + d) / (2 * d)
      let rem : ℤ := (2 * dot + d) % (2 * d)
      have hdiv_eq : (2 * d) * q + rem = 2 * dot + d := Int.mul_ediv_add_emod (2 * dot + d) (2 * d)
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
      have hrem_lt : rem < 2 * d := Int.emod_lt_of_pos _ (by omega)
      have hrem_abs : 2 * |dot - q * d| ≤ d := by
        have h1 : 2 * (dot - q * d) = rem - d := by linarith
        have h2 : |2 * (dot - q * d)| = 2 * |dot - q * d| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
        rw [← h2, h1, abs_le]; constructor <;> omega
      let u2' : ℤ × ℤ := (u2.1 - q * u1.1, u2.2 - q * u1.2)
      have hdet' : |u1.1 * u2'.2 - u1.2 * u2'.1| = |v1.1 * v2.2 - v1.2 * v2.1| := by
        rw [← hdet_u]; congr 1; dsimp [u2']; ring
      have hspan' : ∀ w y : ℤ,
          (∃ r u : ℤ, w = r * v1.1 + u * v2.1 ∧ y = r * v1.2 + u * v2.2) ↔
          (∃ r u : ℤ, w = r * u1.1 + u * u2'.1 ∧ y = r * u1.2 + u * u2'.2) := by
        intro w y; rw [hspan_u]; constructor
        · rintro ⟨r, u, hw, hy⟩
          exact ⟨r + u * q, u, by change w = (r + u * q) * u1.1 + u * (u2.1 - q * u1.1); linarith,
                               by change y = (r + u * q) * u1.2 + u * (u2.2 - q * u1.2); linarith⟩
        · rintro ⟨r, u, hw, hy⟩
          exact ⟨r - u * q, u, by dsimp [u2'] at hw; linarith, by dsimp [u2'] at hy; linarith⟩
      -- Prove ‖u2'‖^2 < ‖u2‖^2
      have hnorm_dec : u2'.1 ^ 2 + u2'.2 ^ 2 < u2.1 ^ 2 + u2.2 ^ 2 := by
        have hid : d * ((u2.1 ^ 2 + u2.2 ^ 2) - (u2'.1 ^ 2 + u2'.2 ^ 2)) =
            dot ^ 2 - (dot - q * d) ^ 2 := by
          dsimp [d, dot, u2']; ring
        have hlt_abs : |dot - q * d| < |dot| := by omega
        have hlt_sq : (dot - q * d) ^ 2 < dot ^ 2 := by
          rw [← sq_abs (dot - q * d), ← sq_abs dot]
          nlinarith [abs_nonneg (dot - q * d), abs_nonneg dot]
        nlinarith
      let N' : ℕ := (u1.1 ^ 2 + u1.2 ^ 2 + u2'.1 ^ 2 + u2'.2 ^ 2).natAbs
      have hN'lt : N' < N := by
        have hnn1 : 0 ≤ u1.1 ^ 2 + u1.2 ^ 2 + u2'.1 ^ 2 + u2'.2 ^ 2 := by positivity
        have hnn2 : 0 ≤ v1.1 ^ 2 + v1.2 ^ 2 + v2.1 ^ 2 + v2.2 ^ 2 := by positivity
        have hltZ : u1.1 ^ 2 + u1.2 ^ 2 + u2'.1 ^ 2 + u2'.2 ^ 2 <
            v1.1 ^ 2 + v1.2 ^ 2 + v2.1 ^ 2 + v2.2 ^ 2 := by linarith
        have hna1 : (N' : ℤ) = u1.1 ^ 2 + u1.2 ^ 2 + u2'.1 ^ 2 + u2'.2 ^ 2 := Int.natAbs_of_nonneg hnn1
        have hna2 : ((v1.1 ^ 2 + v1.2 ^ 2 + v2.1 ^ 2 + v2.2 ^ 2).natAbs : ℤ) =
            v1.1 ^ 2 + v1.2 ^ 2 + v2.1 ^ 2 + v2.2 ^ 2 := Int.natAbs_of_nonneg hnn2
        omega
      obtain ⟨b1, b2, h1, h2, h3, h4⟩ := ih N' hN'lt u1 u2' le_rfl (by linarith)
      exact ⟨b1, b2, h1.trans hdet', fun w y => (hspan' w y).trans (h2 w y), h3, h4⟩

/-- Coordinate bounds for a Gauss-reduced basis `(b1, b2)` of determinant `ξ`:
any `(w, y) = r b1 + u b2` with `|w|, |y| ≤ X` satisfies `|r| ≤ 2 X` and `u^2 ≤ 4 X^2 / ξ`. -/
lemma gauss_coord_bounds {b1 b2 : ℤ × ℤ} {ξ X : ℕ} (hξ : 1 ≤ ξ)
    (hdet : |b1.1 * b2.2 - b1.2 * b2.1| = (ξ : ℤ))
    (hnorm : b1.1 ^ 2 + b1.2 ^ 2 ≤ b2.1 ^ 2 + b2.2 ^ 2)
    (hred : 2 * |b1.1 * b2.1 + b1.2 * b2.2| ≤ b1.1 ^ 2 + b1.2 ^ 2)
    {w y r u : ℤ} (hw : w = r * b1.1 + u * b2.1) (hy : y = r * b1.2 + u * b2.2)
    (hwX : |w| ≤ (X : ℤ)) (hyX : |y| ≤ (X : ℤ)) :
    |r| ≤ 2 * (X : ℤ) ∧ (u : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ 2 / (ξ : ℝ) := by
  let n1 : ℤ := b1.1 ^ 2 + b1.2 ^ 2
  let n2 : ℤ := b2.1 ^ 2 + b2.2 ^ 2
  let dot : ℤ := b1.1 * b2.1 + b1.2 * b2.2
  have hlag : (ξ : ℤ) ^ 2 = n1 * n2 - dot ^ 2 := by
    have h1 : (ξ : ℤ) ^ 2 = (b1.1 * b2.2 - b1.2 * b2.1) ^ 2 := by
      rw [← hdet, sq_abs]
    rw [h1]; dsimp [n1, n2, dot]; ring
  have hdot2 : 4 * dot ^ 2 ≤ n1 * n2 := by
    have h1 : 4 * dot ^ 2 ≤ n1 ^ 2 := by
      have : (2 * |dot|) ^ 2 ≤ n1 ^ 2 := by nlinarith [abs_nonneg dot]
      rw [mul_pow, sq_abs] at this; linarith
    have hn1_nn : 0 ≤ n1 := by positivity
    nlinarith
  have h34 : 3 * (n1 * n2) ≤ 4 * (ξ : ℤ) ^ 2 := by linarith
  have hle_prod : (ξ : ℤ) ^ 2 ≤ n1 * n2 := by nlinarith
  have hn1_pos : 1 ≤ n1 := by
    by_contra h0
    have hn1_nn : 0 ≤ n1 := by dsimp [n1]; positivity
    have hn10 : n1 = 0 := by omega
    rw [hn10, zero_mul] at hle_prod
    have hξpos : (1 : ℤ) ≤ (ξ : ℤ) := by exact_mod_cast hξ
    nlinarith
  have hn2_pos : 1 ≤ n2 := by linarith
  -- Cramer's rule + Cauchy-Schwarz
  have hcramer_r : r ^ 2 * (ξ : ℤ) ^ 2 ≤ (w ^ 2 + y ^ 2) * n2 := by
    have h1 : r * (b1.1 * b2.2 - b1.2 * b2.1) = w * b2.2 - y * b2.1 := by rw [hw, hy]; ring
    have h2 : r ^ 2 * (ξ : ℤ) ^ 2 = (w * b2.2 - y * b2.1) ^ 2 := by
      rw [← hdet, sq_abs, ← mul_pow, h1]
    have hcs : (w * b2.2 - y * b2.1) ^ 2 ≤ (w ^ 2 + y ^ 2) * n2 := by
      have : (w ^ 2 + y ^ 2) * n2 - (w * b2.2 - y * b2.1) ^ 2 = (w * b2.1 + y * b2.2) ^ 2 := by
        dsimp [n2]; ring
      nlinarith
    linarith
  have hcramer_u : u ^ 2 * (ξ : ℤ) ^ 2 ≤ (w ^ 2 + y ^ 2) * n1 := by
    have h1 : u * (b1.1 * b2.2 - b1.2 * b2.1) = b1.1 * y - b1.2 * w := by rw [hw, hy]; ring
    have h2 : u ^ 2 * (ξ : ℤ) ^ 2 = (b1.1 * y - b1.2 * w) ^ 2 := by
      rw [← hdet, sq_abs, ← mul_pow, h1]
    have hcs : (b1.1 * y - b1.2 * w) ^ 2 ≤ (w ^ 2 + y ^ 2) * n1 := by
      have : (w ^ 2 + y ^ 2) * n1 - (b1.1 * y - b1.2 * w) ^ 2 = (b1.1 * w + b1.2 * y) ^ 2 := by
        dsimp [n1]; ring
      nlinarith
    linarith
  have hwy2 : w ^ 2 + y ^ 2 ≤ 2 * (X : ℤ) ^ 2 := by
    have hw2 : w ^ 2 ≤ (X : ℤ) ^ 2 := by rw [← sq_abs w]; nlinarith [abs_nonneg w]
    have hy2 : y ^ 2 ≤ (X : ℤ) ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    linarith
  constructor
  · have hr2_step1 : 3 * r ^ 2 * (n1 * n2) ≤ 4 * (r ^ 2 * (ξ : ℤ) ^ 2) := by
      calc 3 * r ^ 2 * (n1 * n2) = r ^ 2 * (3 * (n1 * n2)) := by ring
        _ ≤ r ^ 2 * (4 * (ξ : ℤ) ^ 2) := mul_le_mul_of_nonneg_left h34 (sq_nonneg r)
        _ = 4 * (r ^ 2 * (ξ : ℤ) ^ 2) := by ring
    have hr2_step2 : 4 * (r ^ 2 * (ξ : ℤ) ^ 2) ≤ 8 * (X : ℤ) ^ 2 * n2 := by
      calc 4 * (r ^ 2 * (ξ : ℤ) ^ 2) ≤ 4 * ((w ^ 2 + y ^ 2) * n2) :=
            mul_le_mul_of_nonneg_left hcramer_r (by norm_num)
        _ ≤ 4 * ((2 * (X : ℤ) ^ 2) * n2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwy2 (by omega)) (by norm_num)
        _ = 8 * (X : ℤ) ^ 2 * n2 := by ring
    have hr2_n1 : 3 * r ^ 2 * n1 ≤ 8 * (X : ℤ) ^ 2 :=
      le_of_mul_le_mul_right (by linarith : (3 * r ^ 2 * n1) * n2 ≤ (8 * (X : ℤ) ^ 2) * n2) (by omega)
    have hr2' : 3 * r ^ 2 ≤ 8 * (X : ℤ) ^ 2 := by
      have : 3 * r ^ 2 ≤ 3 * r ^ 2 * n1 := le_mul_of_one_le_right (by positivity) hn1_pos
      linarith
    have hr2'' : |r| ^ 2 ≤ (2 * (X : ℤ)) ^ 2 := by rw [sq_abs]; linarith [sq_nonneg r]
    nlinarith only [hr2'', abs_nonneg r, (by positivity : (0 : ℤ) ≤ 2 * (X : ℤ))]
  · have hu2_step1 : 3 * u ^ 2 * (n1 * n2) ≤ 4 * (u ^ 2 * (ξ : ℤ) ^ 2) := by
      calc 3 * u ^ 2 * (n1 * n2) = u ^ 2 * (3 * (n1 * n2)) := by ring
        _ ≤ u ^ 2 * (4 * (ξ : ℤ) ^ 2) := mul_le_mul_of_nonneg_left h34 (sq_nonneg u)
        _ = 4 * (u ^ 2 * (ξ : ℤ) ^ 2) := by ring
    have hu2_step2 : 4 * (u ^ 2 * (ξ : ℤ) ^ 2) ≤ 8 * (X : ℤ) ^ 2 * n1 := by
      calc 4 * (u ^ 2 * (ξ : ℤ) ^ 2) ≤ 4 * ((w ^ 2 + y ^ 2) * n1) :=
            mul_le_mul_of_nonneg_left hcramer_u (by norm_num)
        _ ≤ 4 * ((2 * (X : ℤ) ^ 2) * n1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwy2 (by omega)) (by norm_num)
        _ = 8 * (X : ℤ) ^ 2 * n1 := by ring
    have hu2_n2 : 3 * u ^ 2 * n2 ≤ 8 * (X : ℤ) ^ 2 :=
      le_of_mul_le_mul_right (by linarith : (3 * u ^ 2 * n2) * n1 ≤ (8 * (X : ℤ) ^ 2) * n1) (by omega)
    have hξ_le_n2 : (ξ : ℤ) ≤ n2 := by
      have h1 : (ξ : ℤ) ^ 2 ≤ n2 ^ 2 := hle_prod.trans (by
        calc n1 * n2 ≤ n2 * n2 := mul_le_mul_of_nonneg_right hnorm (by omega)
          _ = n2 ^ 2 := (sq n2).symm)
      nlinarith only [h1, (by positivity : (0 : ℤ) ≤ (ξ : ℤ)), hn2_pos]
    have hu2ξ : u ^ 2 * (ξ : ℤ) ≤ 4 * (X : ℤ) ^ 2 := by
      have h1 : 3 * (u ^ 2 * (ξ : ℤ)) ≤ 3 * u ^ 2 * n2 := by
        calc 3 * (u ^ 2 * (ξ : ℤ)) = (3 * u ^ 2) * (ξ : ℤ) := by ring
          _ ≤ (3 * u ^ 2) * n2 := mul_le_mul_of_nonneg_left hξ_le_n2 (by positivity)
      linarith only [h1, hu2_n2, (by positivity : (0 : ℤ) ≤ u ^ 2 * (ξ : ℤ))]
    have hξpos : (0 : ℝ) < (ξ : ℝ) := by positivity
    rw [le_div_iff₀ hξpos]
    exact_mod_cast hu2ξ

/- ### Section 5: Bivariate Polynomial Algebra and Irreducibility -/

/-- Bivariate evaluation of `F : R[X][X]` (outer `X` is `s`, inner `X` is `r`) at `(r, s)`. -/
noncomputable def eval2D {R : Type*} [CommRing R] (r s : R) : R[X][X] →+* R :=
  (Polynomial.evalRingHom s).comp (Polynomial.mapRingHom (Polynomial.evalRingHom r))

@[simp] lemma eval2D_C {R : Type*} [CommRing R] (r s : R) (p : R[X]) :
    eval2D r s (C p) = p.eval r := by
  simp [eval2D]

@[simp] lemma eval2D_X {R : Type*} [CommRing R] (r s : R) :
    eval2D r s X = s := by
  simp [eval2D]

/-- Base-change ring homomorphism `R[X][X] →+* S[X][X]` induced by `φ : R →+* S`. -/
noncomputable def polyMapR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    R[X][X] →+* S[X][X] :=
  Polynomial.mapRingHom (Polynomial.mapRingHom φ)

lemma polyMapR_coeff_coeff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : R[X][X]) (b a : ℕ) :
    ((polyMapR φ F).coeff b).coeff a = φ ((F.coeff b).coeff a) := by
  simp [polyMapR]

lemma eval2D_polyMapR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : R[X][X]) (r s : R) :
    eval2D (φ r) (φ s) (polyMapR φ F) = φ (eval2D r s F) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial b p =>
    simp only [polyMapR, eval2D, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.coe_evalRingHom, Polynomial.map_monomial, Polynomial.eval_monomial,
      map_mul, map_pow]
    congr 1
    exact Polynomial.eval_map_apply φ r

lemma polyMapR_derivative {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (F : R[X][X]) :
    (polyMapR φ F).derivative = polyMapR φ F.derivative := by
  simp [polyMapR, Polynomial.derivative_map]

/-- Weighted substitution `r ↦ u * t^n, s ↦ t^m` as a ring hom `R[X][X] →+* R[X][X]`. -/
noncomputable def weightHom {R : Type*} [CommRing R] (m n : ℕ) : R[X][X] →+* R[X][X] :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (C.comp C) (C X * X ^ n)) (X ^ m)

lemma weightHom_monomial_monomial {R : Type*} [CommRing R] (m n a b : ℕ) (c : R) :
    weightHom m n (monomial b (monomial a c)) = monomial (n * a + m * b) (monomial a c) := by
  simp only [weightHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  have h1 : (C.comp C) c * (C X * X ^ n) ^ a = monomial (n * a) (monomial a c) := by
    rw [RingHom.comp_apply, mul_pow, ← C_pow, ← pow_mul, mul_comm n a]
    ext k j
    simp only [coeff_C_mul, coeff_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · rw [← C_mul_X_pow_eq_monomial]; simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  rw [h1, ← pow_mul, ← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, C_mul_X_pow_eq_monomial]

lemma weightHom_coeff_coeff {R : Type*} [CommRing R] {m n : ℕ} (hm : 1 ≤ m)
    (F : R[X][X]) (W a : ℕ) :
    ((weightHom m n F).coeff W).coeff a =
      if n * a ≤ W ∧ m ∣ (W - n * a) then (F.coeff ((W - n * a) / m)).coeff a else 0 := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, coeff_add, hf, hg]
    split_ifs <;> simp
  | monomial b p =>
    induction p using Polynomial.induction_on' with
    | add p1 p2 hp1 hp2 =>
      rw [map_add, map_add, coeff_add, coeff_add, hp1, hp2]
      split_ifs <;> simp
    | monomial a' c =>
      rw [weightHom_monomial_monomial]
      by_cases hcond : n * a ≤ W ∧ m ∣ (W - n * a)
      · rw [if_pos hcond]
        by_cases ha : a' = a
        · subst ha
          have hiff : n * a' + m * b = W ↔ b = (W - n * a') / m := by
            constructor
            · intro hW
              have : W - n * a' = m * b := by omega
              rw [this, Nat.mul_div_cancel_left b (by omega)]
            · intro hb
              have hmul : m * ((W - n * a') / m) = W - n * a' := Nat.mul_div_cancel' hcond.2
              rw [← hb] at hmul; omega
          simp only [coeff_monomial]
          by_cases hb : b = (W - n * a') / m
          · rw [if_pos (hiff.mpr hb), if_pos hb]
          · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb]
        · by_cases hW : n * a' + m * b = W
          · simp [coeff_monomial, hW, ha]
            split_ifs <;> simp [coeff_monomial, ha]
          · simp [coeff_monomial, hW]
            split_ifs <;> simp [coeff_monomial, ha]
      · rw [if_neg hcond]
        by_cases hW : n * a' + m * b = W
        · by_cases ha : a' = a
          · subst ha; exfalso; exact hcond ⟨by omega, ⟨b, by omega⟩⟩
          · simp [coeff_monomial, hW, ha]
        · simp [coeff_monomial, hW]

lemma weightHom_injective {R : Type*} [CommRing R] {m n : ℕ} (hm : 1 ≤ m) :
    Function.Injective (weightHom (R := R) m n) := by
  intro F G hEq
  ext b a
  have h1 := congr_arg (fun P => (P.coeff (n * a + m * b)).coeff a) hEq
  rw [weightHom_coeff_coeff hm, weightHom_coeff_coeff hm] at h1
  have hcond : n * a ≤ n * a + m * b ∧ m ∣ (n * a + m * b - n * a) :=
    ⟨Nat.le_add_right _ _, ⟨b, by omega⟩⟩
  rw [if_pos hcond, if_pos hcond] at h1
  have hdiv : (n * a + m * b - n * a) / m = b := by
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left b (by omega)]
  rwa [hdiv] at h1

/-- Total degree of a bivariate polynomial `F : R[X][X]`, defined via `weightHom 1 1`. -/
noncomputable def tdeg {R : Type*} [CommRing R] (F : R[X][X]) : ℕ :=
  (weightHom 1 1 F).natDegree

lemma coeff_ne_zero_add_le_tdeg {R : Type*} [CommRing R] {F : R[X][X]} {b a : ℕ}
    (h : (F.coeff b).coeff a ≠ 0) : a + b ≤ tdeg F := by
  have hne : (weightHom 1 1 F).coeff (a + b) ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun p => p.coeff a) h0
    rw [coeff_zero, weightHom_coeff_coeff (by norm_num)] at h1
    have hcond : 1 * a ≤ a + b ∧ 1 ∣ (a + b - 1 * a) := ⟨by omega, one_dvd _⟩
    rw [if_pos hcond] at h1
    simp only [one_mul, Nat.add_sub_cancel_left, Nat.div_one] at h1
    exact h h1
  exact Polynomial.le_natDegree_of_ne_zero hne

lemma natDegree_le_tdeg {R : Type*} [CommRing R] (F : R[X][X]) : F.natDegree ≤ tdeg F := by
  by_cases h0 : F = 0
  · subst h0; simp [tdeg]
  have hlc : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
  have hne : (F.coeff F.natDegree).coeff F.leadingCoeff.natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hlc
  have := coeff_ne_zero_add_le_tdeg hne
  omega

lemma tdeg_le_iff {R : Type*} [CommRing R] {F : R[X][X]} {d : ℕ} :
    tdeg F ≤ d ↔ ∀ b a : ℕ, (F.coeff b).coeff a ≠ 0 → a + b ≤ d := by
  constructor
  · intro h b a hne; exact (coeff_ne_zero_add_le_tdeg hne).trans h
  · intro h
    unfold tdeg
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro W hW
    ext a
    rw [coeff_zero, weightHom_coeff_coeff (by norm_num)]
    split_ifs with hcond
    · by_contra hne
      have := h ((W - 1 * a) / 1) a hne
      omega
    · rfl

lemma tdeg_mul {R : Type*} [CommRing R] [IsDomain R] {G H : R[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) :
    tdeg (G * H) = tdeg G + tdeg H := by
  unfold tdeg
  rw [map_mul, Polynomial.natDegree_mul]
  · intro h0; exact hG (weightHom_injective (m := 1) (n := 1) (by norm_num) (by rw [h0, map_zero]))
  · intro h0; exact hH (weightHom_injective (m := 1) (n := 1) (by norm_num) (by rw [h0, map_zero]))

lemma tdeg_eq_zero_iff {R : Type*} [CommRing R] (F : R[X][X]) :
    tdeg F = 0 ↔ ∃ c : R, F = C (C c) := by
  constructor
  · intro h
    refine ⟨(F.coeff 0).coeff 0, ?_⟩
    ext b a
    by_cases hba : b = 0 ∧ a = 0
    · rcases hba with ⟨rfl, rfl⟩; simp
    · have h0 : (F.coeff b).coeff a = 0 := by
        by_contra hne
        have := coeff_ne_zero_add_le_tdeg hne
        omega
      rw [h0]
      rcases eq_or_ne b 0 with rfl | hb
      · have ha : a ≠ 0 := fun ha => hba ⟨rfl, ha⟩
        simp [Polynomial.coeff_C, ha]
      · simp [Polynomial.coeff_C, hb]
  · rintro ⟨c, rfl⟩
    refine Nat.eq_zero_of_le_zero (tdeg_le_iff.mpr fun b a hne => ?_)
    by_cases hb : b = 0
    · subst hb
      simp only [coeff_C, ↓reduceIte] at hne
      by_cases ha : a = 0
      · subst ha; omega
      · simp only [ha, ↓reduceIte] at hne; exact absurd rfl hne
    · simp [coeff_C, hb] at hne

lemma isUnit_biv_iff {K : Type*} [Field K] (F : K[X][X]) :
    IsUnit F ↔ F ≠ 0 ∧ tdeg F = 0 := by
  constructor
  · intro hU
    have hne : F ≠ 0 := hU.ne_zero
    obtain ⟨G, hG⟩ := hU.exists_right_inv
    have hGne : G ≠ 0 := fun h0 => by rw [h0, mul_zero] at hG; exact zero_ne_one hG
    have h1 : tdeg (F * G) = tdeg F + tdeg G := tdeg_mul hne hGne
    have h0 : tdeg (1 : K[X][X]) = 0 := (tdeg_eq_zero_iff 1).mpr ⟨1, by simp⟩
    rw [hG, h0] at h1
    exact ⟨hne, by omega⟩
  · rintro ⟨hne, ht⟩
    obtain ⟨c, rfl⟩ := (tdeg_eq_zero_iff F).mp ht
    have hc : c ≠ 0 := fun h0 => hne (by simp [h0])
    exact isUnit_iff_exists_inv.mpr ⟨C (C c⁻¹), by rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]⟩

/-- Ehrenfeucht's Theorem: for any field `K` and univariate polynomials `p, q ∈ K[X]` of
coprime positive degrees `m, n`, `p(r) - q(s)` is irreducible in `K[r][s]`. -/
lemma ehrenfeucht_irreducible {K : Type*} [Field K] (p q : K[X]) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n)
    (hp : p.natDegree = m) (hq : q.natDegree = n) :
    Irreducible (C p - q.map C : K[X][X]) := by
  set F : K[X][X] := C p - q.map C
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hp; omega
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hq; omega
  have hF_coeff : ∀ b a : ℕ, (F.coeff b).coeff a =
      (if b = 0 then p.coeff a else 0) - (if a = 0 then q.coeff b else 0) := by
    intro b a
    simp only [F, coeff_sub, coeff_C, coeff_map]
    split_ifs <;> simp
  -- Compute natDegree and leadingCoeff of weightHom m n F
  have hWF_deg_le : (weightHom m n F).natDegree ≤ m * n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro W hW
    ext a
    rw [coeff_zero, weightHom_coeff_coeff hm]
    split_ifs with hcond
    · rw [hF_coeff]
      have h1 : (if (W - n * a) / m = 0 then p.coeff a else 0) = 0 := by
        split_ifs with hb0
        · have hWa : W - n * a = 0 := by
            have := Nat.mul_div_cancel' hcond.2; rw [hb0, mul_zero] at this; exact this.symm
          have hna : n * a = W := by omega
          have ham : m < a := by nlinarith
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rfl
      have h2 : (if a = 0 then q.coeff ((W - n * a) / m) else 0) = 0 := by
        split_ifs with ha0
        · subst ha0
          have hmul : m * (W / m) = W := by simpa using Nat.mul_div_cancel' hcond.2
          have hbn : n < (W - n * 0) / m := by simp only [mul_zero, Nat.sub_zero]; nlinarith
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rfl
      rw [h1, h2, sub_self]
    · rfl
  have hWF_mn_m : (((weightHom m n F).coeff (m * n)).coeff m) = p.leadingCoeff := by
    rw [weightHom_coeff_coeff hm]
    have hcond : n * m ≤ m * n ∧ m ∣ (m * n - n * m) := ⟨by rw [mul_comm], by simp⟩
    rw [if_pos hcond]
    have hsub : (m * n - n * m) / m = 0 := by rw [mul_comm m n, Nat.sub_self, Nat.zero_div]
    rw [hsub, hF_coeff, if_pos rfl, if_neg (by omega), sub_zero, ← hp, Polynomial.leadingCoeff]
  have hWF_mn_0 : (((weightHom m n F).coeff (m * n)).coeff 0) = -q.leadingCoeff := by
    rw [weightHom_coeff_coeff hm]
    have hcond : n * 0 ≤ m * n ∧ m ∣ (m * n - n * 0) := ⟨Nat.zero_le _, ⟨n, by simp⟩⟩
    rw [if_pos hcond]
    have hsub : (m * n - n * 0) / m = n := by
      simp only [mul_zero, Nat.sub_zero]
      exact Nat.mul_div_cancel_left n (by omega)
    rw [hsub, hF_coeff, if_neg (by omega), if_pos rfl, zero_sub, ← hq, Polynomial.leadingCoeff]
  have hWF_deg : (weightHom m n F).natDegree = m * n := by
    refine le_antisymm hWF_deg_le (Polynomial.le_natDegree_of_ne_zero fun h0 => ?_)
    have h1 := congr_arg (fun r => r.coeff m) h0
    rw [hWF_mn_m, coeff_zero] at h1
    exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne h1
  have hF_not_unit : ¬ IsUnit F := by
    rw [isUnit_biv_iff]
    rintro ⟨_, ht0⟩
    obtain ⟨c, hc⟩ := (tdeg_eq_zero_iff F).mp ht0
    have h1 := congr_arg (fun P => (P.coeff 0).coeff m) hc
    rw [hF_coeff, if_pos rfl, if_neg (by omega), sub_zero] at h1
    simp only [coeff_C, show m ≠ 0 by omega, ↓reduceIte] at h1
    rw [← hp] at h1
    exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne h1
  refine ⟨hF_not_unit, fun G H hGH => ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hGu, hHu⟩
  have hFne : F ≠ 0 := fun h0 => by
    have : (weightHom m n F).natDegree = 0 := by rw [h0, map_zero, natDegree_zero]
    rw [hWF_deg] at this; nlinarith
  have hGne : G ≠ 0 := fun h0 => hFne (by rw [hGH, h0, zero_mul])
  have hHne : H ≠ 0 := fun h0 => hFne (by rw [hGH, h0, mul_zero])
  have hWGne : weightHom m n G ≠ 0 := fun h0 => hGne (weightHom_injective hm (by rw [h0, map_zero]))
  have hWHne : weightHom m n H ≠ 0 := fun h0 => hHne (weightHom_injective hm (by rw [h0, map_zero]))
  have hWdeg_pos : ∀ P : K[X][X], P ≠ 0 → ¬ IsUnit P → 1 ≤ (weightHom m n P).natDegree := by
    intro P hPne hPnu
    by_contra h0
    have hdeg0 : (weightHom m n P).natDegree = 0 := by omega
    apply hPnu
    rw [isUnit_biv_iff]
    refine ⟨hPne, Nat.eq_zero_of_le_zero (tdeg_le_iff.mpr fun b a hne => ?_)⟩
    have h1 : (weightHom m n P).coeff (n * a + m * b) ≠ 0 := by
      intro hz
      have h2 := congr_arg (fun r => r.coeff a) hz
      rw [coeff_zero, weightHom_coeff_coeff hm] at h2
      have hcond : n * a ≤ n * a + m * b ∧ m ∣ (n * a + m * b - n * a) :=
        ⟨Nat.le_add_right _ _, ⟨b, by omega⟩⟩
      rw [if_pos hcond, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left b (by omega)] at h2
      exact hne h2
    have hle : n * a + m * b ≤ (weightHom m n P).natDegree := Polynomial.le_natDegree_of_ne_zero h1
    rw [hdeg0] at hle
    nlinarith
  have hWG_pos : 1 ≤ (weightHom m n G).natDegree := hWdeg_pos G hGne hGu
  have hWH_pos : 1 ≤ (weightHom m n H).natDegree := hWdeg_pos H hHne hHu
  have hWadd : (weightHom m n G).natDegree + (weightHom m n H).natDegree = m * n := by
    rw [← Polynomial.natDegree_mul hWGne hWHne, ← map_mul, ← hGH, hWF_deg]
  -- Any P with weightHom natDegree < m * n has a monomial leadingCoeff
  have hmonomial : ∀ P : K[X][X], weightHom m n P ≠ 0 → (weightHom m n P).natDegree < m * n →
      ∃ c : K, ∃ a : ℕ, c ≠ 0 ∧ (weightHom m n P).leadingCoeff = monomial a c := by
    intro P hWPne hWlt
    set L := (weightHom m n P).leadingCoeff
    have hLne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hWPne
    set a0 := L.natDegree
    have hc0 : L.coeff a0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hLne
    refine ⟨L.coeff a0, a0, hc0, ?_⟩
    ext a
    rw [coeff_monomial]
    by_cases ha : a0 = a
    · subst ha; rw [if_pos rfl]
    · rw [if_neg ha]
      by_contra hne
      have hprop : ∀ x : ℕ, L.coeff x ≠ 0 →
          n * x ≤ (weightHom m n P).natDegree ∧ m ∣ ((weightHom m n P).natDegree - n * x) := by
        intro x hx
        change ((weightHom m n P).coeff (weightHom m n P).natDegree).coeff x ≠ 0 at hx
        rw [weightHom_coeff_coeff hm] at hx
        by_contra hnc; rw [if_neg hnc] at hx; exact hx rfl
      have h1 := hprop a0 hc0
      have h2 := hprop a hne
      have ha0_lt : a0 < m := by nlinarith
      have ha_lt : a < m := by nlinarith
      have hdvd_diff : (m : ℤ) ∣ (n : ℤ) * ((a : ℤ) - (a0 : ℤ)) := by
        obtain ⟨b0, hb0⟩ := h1.2
        obtain ⟨b1, hb1⟩ := h2.2
        refine ⟨(b0 : ℤ) - (b1 : ℤ), ?_⟩
        have h1Z : ((weightHom m n P).natDegree : ℤ) - (n : ℤ) * (a0 : ℤ) = (m : ℤ) * (b0 : ℤ) := by
          have h1N : (weightHom m n P).natDegree = n * a0 + m * b0 := by omega
          have : ((weightHom m n P).natDegree : ℤ) = (n : ℤ) * (a0 : ℤ) + (m : ℤ) * (b0 : ℤ) := by
            exact_mod_cast h1N
          linarith
        have h2Z : ((weightHom m n P).natDegree : ℤ) - (n : ℤ) * (a : ℤ) = (m : ℤ) * (b1 : ℤ) := by
          have h2N : (weightHom m n P).natDegree = n * a + m * b1 := by omega
          have : ((weightHom m n P).natDegree : ℤ) = (n : ℤ) * (a : ℤ) + (m : ℤ) * (b1 : ℤ) := by
            exact_mod_cast h2N
          linarith
        linarith
      have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := by exact_mod_cast hcop.isCoprime
      have hdvd : (m : ℤ) ∣ ((a : ℤ) - (a0 : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd_diff
      obtain ⟨t, ht⟩ := hdvd
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      exact ha (by omega)
  obtain ⟨c1, a1, hc1, hLG⟩ := hmonomial G hWGne (by omega)
  obtain ⟨c2, a2, hc2, hLH⟩ := hmonomial H hWHne (by omega)
  have hLF : (weightHom m n F).leadingCoeff = monomial (a1 + a2) (c1 * c2) := by
    rw [hGH, map_mul, Polynomial.leadingCoeff_mul, hLG, hLH, Polynomial.monomial_mul_monomial]
  have hcoeff0 : ((weightHom m n F).leadingCoeff).coeff 0 ≠ 0 := by
    change ((weightHom m n F).coeff (weightHom m n F).natDegree).coeff 0 ≠ 0
    rw [hWF_deg, hWF_mn_0]
    exact neg_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
  have hcoeffm : ((weightHom m n F).leadingCoeff).coeff m ≠ 0 := by
    change ((weightHom m n F).coeff (weightHom m n F).natDegree).coeff m ≠ 0
    rw [hWF_deg, hWF_mn_m]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  rw [hLF, coeff_monomial] at hcoeff0 hcoeffm
  split_ifs at hcoeff0 with h0
  · split_ifs at hcoeffm with hm'
    · omega
    · exact hcoeffm rfl
  · exact hcoeff0 rfl

/-- The symmetric difference polynomial `P_k(u) = (u + 1)^k - (u - 1)^k` over a commutative ring. -/
noncomputable def polyPk {R : Type*} [CommRing R] (k : ℕ) : R[X] :=
  (X + 1) ^ k - (X - 1) ^ k

lemma polyPk_coeff {R : Type*} [CommRing R] (k i : ℕ) :
    (polyPk (R := R) k).coeff i =
      if i ≤ k then (Nat.choose k i : R) * (1 - (-1 : R) ^ (k - i)) else 0 := by
  unfold polyPk
  rw [coeff_sub]
  have hpow_c : ∀ c : R, ((X + C c : R[X]) ^ k).coeff i =
      if i ≤ k then (Nat.choose k i : R) * c ^ (k - i) else 0 := by
    intro c
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ j : ℕ, ((X ^ j * (C c) ^ (k - j) * (Nat.choose k j : R[X])).coeff i) =
        if j = i then (Nat.choose k j : R) * c ^ (k - j) else 0 := by
      intro j
      have hcast : X ^ j * (C c) ^ (k - j) * (Nat.choose k j : R[X]) =
          C ((Nat.choose k j : R) * c ^ (k - j)) * X ^ j := by
        rw [← C_pow, ← C_eq_natCast, C_mul]; ring
      rw [hcast, coeff_C_mul_X_pow]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    simp_rw [hterm]
    by_cases hi : i ≤ k
    · rw [if_pos hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (mem_range.mpr (by omega)) hi'
    · rw [if_neg hi, Finset.sum_eq_zero]
      intro j hj; rw [mem_range] at hj; simp [show j ≠ i by omega]
  have h1 : ((X + 1 : R[X]) ^ k).coeff i = if i ≤ k then (Nat.choose k i : R) else 0 := by
    simpa [C_1] using hpow_c 1
  have h2 : ((X - 1 : R[X]) ^ k).coeff i =
      if i ≤ k then (Nat.choose k i : R) * (-1 : R) ^ (k - i) else 0 := by
    simpa [sub_eq_add_neg, C_neg, C_1] using hpow_c (-1)
  rw [h1, h2]
  split_ifs <;> ring

lemma polyPk_natDegree_leadingCoeff {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    (polyPk (R := K) k).natDegree = k - 1 ∧ (polyPk (R := K) k).leadingCoeff = 2 * (k : K) := by
  have hdeg_le : (polyPk (R := K) k).natDegree ≤ k - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [polyPk_coeff]
    by_cases hik : i ≤ k
    · have hik' : i = k := by omega
      subst hik'; simp
    · simp [hik]
  have hcoeff : (polyPk (R := K) k).coeff (k - 1) = 2 * (k : K) := by
    rw [polyPk_coeff, if_pos (by omega)]
    have hsub : k - (k - 1) = 1 := by omega
    have hch : Nat.choose k (k - 1) = k := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ k), hsub, Nat.choose_one_right]
    rw [hsub, pow_one, hch]
    ring
  have hne : (polyPk (R := K) k).coeff (k - 1) ≠ 0 := by
    rw [hcoeff]
    have : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero two_ne_zero this
  have hdeg : (polyPk (R := K) k).natDegree = k - 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff]⟩

lemma polyPk_derivative {R : Type*} [CommRing R] {k : ℕ} (_hk : 1 ≤ k) :
    (polyPk (R := R) k).derivative = C (k : R) * ((X + 1) ^ (k - 1) - (X - 1) ^ (k - 1)) := by
  unfold polyPk
  rw [derivative_sub, derivative_pow, derivative_pow, derivative_add, derivative_sub,
    derivative_X, derivative_one, add_zero, sub_zero, mul_one, mul_one]
  ring

lemma polyPk_ne_zero_at_crit {k : ℕ} (hk : 2 ≤ k) {u : ℂ}
    (hcrit : (polyPk (R := ℂ) k).derivative.eval u = 0) :
    (polyPk (R := ℂ) k).eval u ≠ 0 := by
  rw [polyPk_derivative (by omega)] at hcrit
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one] at hcrit
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (u + 1) ^ (k - 1) = (u - 1) ^ (k - 1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcrit).resolve_left hk0)
  have hu1 : u - 1 ≠ 0 := by
    intro h0
    have hu : u = 1 := sub_eq_zero.mp h0
    rw [hu, sub_self, zero_pow (by omega : k - 1 ≠ 0)] at heq
    have h2 : (2 : ℂ) ^ (k - 1) = 0 := by rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact heq
    exact pow_ne_zero (k - 1) two_ne_zero h2
  have heval : (polyPk (R := ℂ) k).eval u = 2 * (u - 1) ^ (k - 1) := by
    simp only [polyPk, eval_sub, eval_pow, eval_add, eval_X, eval_one]
    have hpow : ∀ z : ℂ, z ^ k = z * z ^ (k - 1) := fun z => by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow (u + 1), hpow (u - 1), heq]
    ring
  rw [heval]
  exact mul_ne_zero two_ne_zero (pow_ne_zero (k - 1) hu1)

/-- Finite set of critical value ratios `Λ_k` of `P_k` over `ℂ`, of cardinality `≤ (k - 2)^2`. -/
noncomputable def critRatios (k : ℕ) : Finset ℂ :=
  let R := (polyPk (R := ℂ) k).derivative.roots.toFinset
  (R ×ˢ R).image (fun p => (polyPk (R := ℂ) k).eval p.1 / (polyPk (R := ℂ) k).eval p.2)

lemma critRatios_card_le {k : ℕ} (hk : 3 ≤ k) : (critRatios k).card ≤ (k - 2) ^ 2 := by
  unfold critRatios
  set R := (polyPk (R := ℂ) k).derivative.roots.toFinset
  have hdeg : (polyPk (R := ℂ) k).derivative.natDegree ≤ k - 2 := by
    have h1 := (polyPk_natDegree_leadingCoeff (K := ℂ) (by omega : 2 ≤ k)).1
    exact (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hR : R.card ≤ k - 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
  calc ((R ×ˢ R).image _).card ≤ (R ×ˢ R).card := card_image_le
    _ = R.card * R.card := card_product _ _
    _ ≤ (k - 2) * (k - 2) := Nat.mul_le_mul hR hR
    _ = (k - 2) ^ 2 := (sq _).symm

/-- Homogenized univariate evaluation in `v` of a bivariate polynomial `G ∈ ℂ[u][v]` of total degree `≤ d`. -/
noncomputable def homEval (d : ℕ) (G : ℂ[X][X]) (u z : ℂ) : ℂ[X] :=
  ∑ b ∈ range (d + 1),
    C (∑ a ∈ range (d + 1 - b), ((G.coeff b).coeff a) * u ^ a * z ^ (d - a - b)) * X ^ b

lemma homEval_coeff (d : ℕ) (G : ℂ[X][X]) (u z : ℂ) (b : ℕ) :
    (homEval d G u z).coeff b =
      if b ≤ d then ∑ a ∈ range (d + 1 - b), ((G.coeff b).coeff a) * u ^ a * z ^ (d - a - b) else 0 := by
  unfold homEval
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hb : b ≤ d
  · rw [if_pos hb, Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb.symm]
    · intro hb'; exact absurd (mem_range.mpr (by omega)) hb'
  · rw [if_neg hb, Finset.sum_eq_zero]
    intro j hj; rw [mem_range] at hj; simp [show b ≠ j by omega]

lemma homEval_natDegree_le (d : ℕ) (G : ℂ[X][X]) (u z : ℂ) :
    (homEval d G u z).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro b hb; rw [homEval_coeff, if_neg (by omega)]

lemma homEval_eval_of_ne_zero {d : ℕ} {G : ℂ[X][X]} (hd : tdeg G ≤ d) {u v z : ℂ} (hz : z ≠ 0) :
    (homEval d G u z).eval v = z ^ d * eval2D (u / z) (v / z) G := by
  have h1 : eval2D (u / z) (v / z) G =
      ∑ b ∈ range (d + 1), (∑ a ∈ range (d + 1 - b), ((G.coeff b).coeff a) * (u / z) ^ a) * (v / z) ^ b := by
    have hdegG : G.natDegree ≤ d := (natDegree_le_tdeg G).trans hd
    have hGeq : eval2D (u / z) (v / z) G = ∑ b ∈ range (d + 1), (G.coeff b).eval (u / z) * (v / z) ^ b := by
      simp only [eval2D, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
      rw [Polynomial.eval_eq_sum_range' (n := d + 1)]
      · refine sum_congr rfl fun b _ => ?_; simp
      · exact Polynomial.natDegree_map_le.trans_lt (by omega)
    rw [hGeq]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    congr 1
    rw [Polynomial.eval_eq_sum_range' (n := d + 1 - b)]
    by_cases hcb : G.coeff b = 0
    · rw [hcb, natDegree_zero]; omega
    · have hlc := Polynomial.leadingCoeff_ne_zero.mpr hcb
      have := coeff_ne_zero_add_le_tdeg (show (G.coeff b).coeff (G.coeff b).natDegree ≠ 0 from hlc)
      omega
  rw [h1, Finset.mul_sum]
  unfold homEval
  rw [Polynomial.eval_finsetSum]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  simp only [eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [div_pow, div_pow]
  have hpow : z ^ d = z ^ (d - a - b) * z ^ a * z ^ b := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hpow]
  field_simp [hz]

lemma homEval_mul {d1 d2 : ℕ} {G1 G2 : ℂ[X][X]} (h1 : tdeg G1 ≤ d1) (h2 : tdeg G2 ≤ d2)
    (u z : ℂ) :
    homEval (d1 + d2) (G1 * G2) u z = homEval d1 G1 u z * homEval d2 G2 u z := by
  have h12 : tdeg (G1 * G2) ≤ d1 + d2 := by
    by_cases hg1 : G1 = 0
    · subst hg1; simp [tdeg]
    by_cases hg2 : G2 = 0
    · subst hg2; simp [tdeg]
    rw [tdeg_mul hg1 hg2]; omega
  apply Polynomial.funext
  intro v
  rw [eval_mul]
  let f1 : ℂ → ℂ := fun w => (homEval (d1 + d2) (G1 * G2) u w).eval v
  let f2 : ℂ → ℂ := fun w => (homEval d1 G1 u w).eval v * (homEval d2 G2 u w).eval v
  have hc : ∀ (d : ℕ) (G : ℂ[X][X]), Continuous (fun w : ℂ => (homEval d G u w).eval v) := by
    intro d G
    unfold homEval
    simp_rw [Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact continuous_finsetSum _ fun b _ =>
      (continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_pow _)).mul continuous_const
  have heq_ne : ∀ w : ℂ, w ≠ 0 → f1 w = f2 w := by
    intro w hw
    dsimp only [f1, f2]
    rw [homEval_eval_of_ne_zero h12 hw, homEval_eval_of_ne_zero h1 hw, homEval_eval_of_ne_zero h2 hw,
      map_mul, pow_add]
    ring
  have hcont1 : Continuous f1 := hc (d1 + d2) (G1 * G2)
  have hcont2 : Continuous f2 := (hc d1 G1).mul (hc d2 G2)
  by_cases hz : z = 0
  · subst hz
    have htend : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹) atTop (nhds 0) := by
      have hR : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hR
      have heq_fn : (fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹) = Complex.ofReal ∘ (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) := by
        ext n; simp
      rw [heq_fn]; simpa using hcomp
    have h1t : Tendsto (fun n : ℕ => f1 (((n + 1 : ℕ) : ℂ)⁻¹)) atTop (nhds (f1 0)) :=
      (hcont1.tendsto 0).comp htend
    have h2t : Tendsto (fun n : ℕ => f2 (((n + 1 : ℕ) : ℂ)⁻¹)) atTop (nhds (f2 0)) :=
      (hcont2.tendsto 0).comp htend
    have h12eq : (fun n : ℕ => f1 (((n + 1 : ℕ) : ℂ)⁻¹)) = (fun n : ℕ => f2 (((n + 1 : ℕ) : ℂ)⁻¹)) :=
      funext fun n => heq_ne _ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    rw [h12eq] at h1t
    exact tendsto_nhds_unique h1t h2t
  · exact heq_ne z hz

lemma homEval_scale (d : ℕ) (G : ℂ[X][X]) (u z t : ℂ) (b : ℕ) :
    (homEval d G (t * u) (t * z)).coeff b = t ^ (d - b) * (homEval d G u z).coeff b := by
  rw [homEval_coeff, homEval_coeff]
  split_ifs with hb
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    rw [mul_pow, mul_pow]
    have hpow : t ^ a * t ^ (d - a - b) = t ^ (d - b) := by
      rw [← pow_add]; congr 1; omega
    calc ((G.coeff b).coeff a) * (t ^ a * u ^ a) * (t ^ (d - a - b) * z ^ (d - a - b))
        = (t ^ a * t ^ (d - a - b)) * (((G.coeff b).coeff a) * u ^ a * z ^ (d - a - b)) := by ring
      _ = t ^ (d - b) * (((G.coeff b).coeff a) * u ^ a * z ^ (d - a - b)) := by rw [hpow]
  · ring

lemma homEval_resultant_scale (d1 d2 : ℕ) (G1 G2 : ℂ[X][X]) (u z t : ℂ) (ht : t ≠ 0) :
    Polynomial.resultant (homEval d1 G1 (t * u) (t * z)) (homEval d2 G2 (t * u) (t * z)) d1 d2 =
      t ^ (d1 * d2) * Polynomial.resultant (homEval d1 G1 u z) (homEval d2 G2 u z) d1 d2 := by
  -- Use row/column scaling on Matrix.det of Polynomial.sylvester!
  let S := Polynomial.sylvester (homEval d1 G1 u z) (homEval d2 G2 u z) d1 d2
  let St := Polynomial.sylvester (homEval d1 G1 (t * u) (t * z)) (homEval d2 G2 (t * u) (t * z)) d1 d2
  let colExp : Fin (d1 + d2) → ℕ := fun j =>
    j.addCases (fun j1 => d2 + j1.val) (fun j1 => d1 + j1.val)
  -- Check: t ^ i.val * St i j = t ^ (colExp j) * S i j for all i, j!
  have hentry : ∀ i j : Fin (d1 + d2), t ^ i.val * St i j = t ^ colExp j * S i j := by
    intro i j
    simp only [St, S, Polynomial.sylvester, Matrix.of_apply, colExp]
    induction j using Fin.addCases with
    | left j1 =>
      simp only [Fin.addCases_left, Set.mem_Icc]
      split_ifs with h
      · rw [homEval_scale, ← mul_assoc, ← pow_add]
        congr 2; omega
      · simp
    | right j1 =>
      simp only [Fin.addCases_right, Set.mem_Icc]
      split_ifs with h
      · rw [homEval_scale, ← mul_assoc, ← pow_add]
        congr 2; omega
      · simp
  have hdet_eq : (∏ i : Fin (d1 + d2), t ^ i.val) * St.det =
      (∏ j : Fin (d1 + d2), t ^ colExp j) * S.det := by
    have h1 : (Matrix.of fun i j => t ^ i.val * St i j).det =
        (∏ i : Fin (d1 + d2), t ^ i.val) * St.det :=
      Matrix.det_mul_column (fun i : Fin (d1 + d2) => t ^ i.val) St
    have h2 : (Matrix.of fun i j => t ^ colExp j * S i j).det =
        (∏ j : Fin (d1 + d2), t ^ colExp j) * S.det :=
      Matrix.det_mul_row (fun j : Fin (d1 + d2) => t ^ colExp j) S
    rw [← h1, ← h2]
    congr 1; ext i j; exact hentry i j
  have hsum_exp : ∑ j : Fin (d1 + d2), colExp j = d1 * d2 + ∑ i : Fin (d1 + d2), i.val := by
    have hsum_range : ∀ n : ℕ, 2 * ∑ i : Fin n, i.val = n * (n - 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        have : 2 * (∑ i : Fin n, i.val + n) = 2 * ∑ i : Fin n, i.val + 2 * n := by ring
        rw [this, ih]
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          ring
    have hcol : ∑ j : Fin (d1 + d2), colExp j =
        (∑ j1 : Fin d1, (d2 + j1.val)) + (∑ j1 : Fin d2, (d1 + j1.val)) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine sum_congr rfl fun j1 _ => by simp [colExp]
      · refine sum_congr rfl fun j1 _ => by simp [colExp]
    rw [hcol, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 := hsum_range d1
    have h2 := hsum_range d2
    have h3 := hsum_range (d1 + d2)
    have hmul : 2 * (d1 * d2 + ∑ j1 : Fin d1, j1.val + (d2 * d1 + ∑ j1 : Fin d2, j1.val)) =
        2 * (d1 * d2 + ∑ i : Fin (d1 + d2), i.val) := by
      have ha : 2 * (d1 * d2 + ∑ j1 : Fin d1, j1.val + (d2 * d1 + ∑ j1 : Fin d2, j1.val)) =
          4 * d1 * d2 + 2 * ∑ j1 : Fin d1, j1.val + 2 * ∑ j1 : Fin d2, j1.val := by ring
      have hb : 2 * (d1 * d2 + ∑ i : Fin (d1 + d2), i.val) =
          2 * d1 * d2 + 2 * ∑ i : Fin (d1 + d2), i.val := by ring
      rw [ha, hb, h1, h2, h3]
      cases d1 with
      | zero => simp
      | succ a =>
        cases d2 with
        | zero => simp
        | succ b =>
          simp only [Nat.add_sub_cancel]
          have : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
          rw [this]; ring
    omega
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum_exp, pow_add, mul_assoc] at hdet_eq
  have hne : t ^ ∑ i : Fin (d1 + d2), i.val ≠ 0 := pow_ne_zero _ ht
  exact mul_left_cancel₀ hne (by simpa [Polynomial.resultant, St, S, mul_left_comm] using hdet_eq)

/-- Two bivariate polynomials over `ℂ` of positive total degrees with nonzero constant leading
`v`-coefficients always have a common projective zero `(u0, v0, z0) ≠ (0, 0, 0)`. -/
lemma homEval_exists_common_zero {d1 d2 : ℕ} (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    {G1 G2 : ℂ[X][X]} (_ht1 : tdeg G1 ≤ d1) (_ht2 : tdeg G2 ≤ d2)
    {c1 c2 : ℂ} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (hlc1 : (G1.coeff d1).coeff 0 = c1) (hlc2 : (G2.coeff d2).coeff 0 = c2) :
    ∃ u0 v0 z0 : ℂ, (u0 ≠ 0 ∨ v0 ≠ 0 ∨ z0 ≠ 0) ∧
      (homEval d1 G1 u0 z0).eval v0 = 0 ∧ (homEval d2 G2 u0 z0).eval v0 = 0 := by
  let R : ℂ → ℂ → ℂ := fun u z =>
    Polynomial.resultant (homEval d1 G1 u z) (homEval d2 G2 u z) d1 d2
  -- Show u ↦ R u 1 is a polynomial in ℂ[X]
  let homPoly1 : ℂ[X][X] :=
    ∑ b ∈ range (d1 + 1),
      C (∑ a ∈ range (d1 + 1 - b), C ((G1.coeff b).coeff a) * X ^ a) * X ^ b
  let homPoly2 : ℂ[X][X] :=
    ∑ b ∈ range (d2 + 1),
      C (∑ a ∈ range (d2 + 1 - b), C ((G2.coeff b).coeff a) * X ^ a) * X ^ b
  have hmap1 : ∀ u : ℂ, homPoly1.map (Polynomial.evalRingHom u) = homEval d1 G1 u 1 := by
    intro u; simp [homPoly1, homEval, Polynomial.map_sum]
  have hmap2 : ∀ u : ℂ, homPoly2.map (Polynomial.evalRingHom u) = homEval d2 G2 u 1 := by
    intro u; simp [homPoly2, homEval, Polynomial.map_sum]
  let rPoly : ℂ[X] := Polynomial.resultant homPoly1 homPoly2 d1 d2
  have hrPoly_eval : ∀ u : ℂ, rPoly.eval u = R u 1 := by
    intro u
    change (Polynomial.evalRingHom u) (Polynomial.resultant homPoly1 homPoly2 d1 d2) = _
    rw [← Polynomial.resultant_map_map, hmap1 u, hmap2 u]
  -- Find (u0, z0) ≠ (0, 0) with R u0 z0 = 0
  obtain ⟨u0, z0, huz_ne, hR0⟩ : ∃ u0 z0 : ℂ, (u0 ≠ 0 ∨ z0 ≠ 0) ∧ R u0 z0 = 0 := by
    by_cases hdeg0 : rPoly.degree = 0
    · have hconst : ∃ c0 : ℂ, ∀ u : ℂ, R u 1 = c0 := by
        refine ⟨rPoly.coeff 0, fun u => ?_⟩
        rw [← hrPoly_eval u, Polynomial.eq_C_of_degree_le_zero (le_of_eq hdeg0), eval_C, coeff_C_zero]
      obtain ⟨c0, hc0⟩ := hconst
      have hR1z : ∀ z : ℂ, z ≠ 0 → R 1 z = c0 * z ^ (d1 * d2) := by
        intro z hz
        have hsc := homEval_resultant_scale d1 d2 G1 G2 (1 / z) 1 z hz
        rw [mul_one_div_cancel hz, mul_one] at hsc
        change R 1 z = z ^ (d1 * d2) * R (1 / z) 1 at hsc
        rw [hsc, hc0, mul_comm]
      have hcontR : Continuous (fun z : ℂ => R 1 z) := by
        change Continuous (fun z : ℂ =>
          (Polynomial.sylvester (homEval d1 G1 1 z) (homEval d2 G2 1 z) d1 d2).det)
        simp_rw [Matrix.det_apply]
        refine continuous_finsetSum _ fun σ _ => (continuous_finsetProd _ fun i _ => ?_).const_smul _
        simp only [Polynomial.sylvester, Matrix.of_apply]
        induction i using Fin.addCases with
        | left j1 =>
          simp only [Fin.addCases_left, Set.mem_Icc]
          split_ifs
          · simp_rw [homEval_coeff]; split_ifs
            · exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_pow _)
            · exact continuous_const
          · exact continuous_const
        | right j1 =>
          simp only [Fin.addCases_right, Set.mem_Icc]
          split_ifs
          · simp_rw [homEval_coeff]; split_ifs
            · exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_pow _)
            · exact continuous_const
          · exact continuous_const
      have htend : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹) atTop (nhds 0) := by
        have hR : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hR
        have heq_fn : (fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹) = Complex.ofReal ∘ (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) := by
          ext n; simp
        rw [heq_fn]; simpa using hcomp
      have ht1' : Tendsto (fun n : ℕ => R 1 (((n + 1 : ℕ) : ℂ)⁻¹)) atTop (nhds (R 1 0)) :=
        (hcontR.tendsto 0).comp htend
      have hcont2 : Continuous (fun z : ℂ => c0 * z ^ (d1 * d2)) :=
        continuous_const.mul (continuous_pow _)
      have ht2' : Tendsto (fun n : ℕ => c0 * (((n + 1 : ℕ) : ℂ)⁻¹) ^ (d1 * d2)) atTop (nhds (c0 * (0 : ℂ) ^ (d1 * d2))) :=
        (hcont2.tendsto 0).comp htend
      have heqseq : (fun n : ℕ => R 1 (((n + 1 : ℕ) : ℂ)⁻¹)) =
          (fun n : ℕ => c0 * (((n + 1 : ℕ) : ℂ)⁻¹) ^ (d1 * d2)) :=
        funext fun n => hR1z _ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
      rw [heqseq] at ht1'
      have hR10 : R 1 0 = 0 := by
        have h := tendsto_nhds_unique ht1' ht2'
        rw [zero_pow (by nlinarith : d1 * d2 ≠ 0), mul_zero] at h
        exact h
      exact ⟨1, 0, Or.inl one_ne_zero, hR10⟩
    · by_cases hr0 : rPoly = 0
      · exact ⟨0, 1, Or.inr one_ne_zero, by rw [← hrPoly_eval 0, hr0, eval_zero]⟩
      · have hpos : 0 < rPoly.degree :=
          lt_of_le_of_ne (Polynomial.zero_le_degree_iff.mpr hr0) (Ne.symm hdeg0)
        obtain ⟨u0, hu0⟩ := Complex.exists_root hpos
        exact ⟨u0, 1, Or.inr one_ne_zero, by rw [← hrPoly_eval u0]; exact hu0⟩
  have hdeg_e1 : (homEval d1 G1 u0 z0).natDegree = d1 := by
    refine le_antisymm (homEval_natDegree_le d1 G1 u0 z0) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [homEval_coeff, if_pos le_rfl]
    simp [hlc1, hc1]
  have hdeg_e2 : (homEval d2 G2 u0 z0).natDegree = d2 := by
    refine le_antisymm (homEval_natDegree_le d2 G2 u0 z0) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [homEval_coeff, if_pos le_rfl]
    simp [hlc2, hc2]
  have hres0 : Polynomial.resultant (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0) = 0 := by
    change Polynomial.resultant (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0)
      (homEval d1 G1 u0 z0).natDegree (homEval d2 G2 u0 z0).natDegree = 0
    rw [hdeg_e1, hdeg_e2]; exact hR0
  have hnotcop : ¬ IsCoprime (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0) :=
    ((Polynomial.resultant_eq_zero_iff).mp hres0).2
  set g := EuclideanDomain.gcd (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0)
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have h1 : g ∣ homEval d1 G1 u0 z0 := EuclideanDomain.gcd_dvd_left _ _
    rw [h0, zero_dvd_iff] at h1
    have : (homEval d1 G1 u0 z0).natDegree = 0 := by rw [h1, natDegree_zero]
    omega
  have hg_deg : 0 < g.degree := by
    have hdeg_ne0 : g.degree ≠ 0 := by
      intro h0
      have hU : IsUnit g := by
        have hgc : g = C (g.coeff 0) := Polynomial.eq_C_of_degree_le_zero (le_of_eq h0)
        have hc : g.coeff 0 ≠ 0 := fun h => hg_ne0 (by rw [hgc, h, C_0])
        rw [hgc]; exact isUnit_C.mpr (Ne.isUnit hc)
      apply hnotcop
      have hab : g = homEval d1 G1 u0 z0 * EuclideanDomain.gcdA (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0) +
          homEval d2 G2 u0 z0 * EuclideanDomain.gcdB (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0) :=
        EuclideanDomain.gcd_eq_gcd_ab (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0)
      obtain ⟨u, hu⟩ := hU.exists_left_inv
      refine ⟨u * EuclideanDomain.gcdA (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0),
        u * EuclideanDomain.gcdB (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0), ?_⟩
      calc (u * EuclideanDomain.gcdA (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0)) * homEval d1 G1 u0 z0 +
            (u * EuclideanDomain.gcdB (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0)) * homEval d2 G2 u0 z0
          = u * (homEval d1 G1 u0 z0 * EuclideanDomain.gcdA (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0) +
            homEval d2 G2 u0 z0 * EuclideanDomain.gcdB (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0)) := by ring
        _ = u * g := by rw [← hab]
        _ = 1 := hu
    exact lt_of_le_of_ne (Polynomial.zero_le_degree_iff.mpr hg_ne0) (Ne.symm hdeg_ne0)
  obtain ⟨v0, hv0⟩ := Complex.exists_root hg_deg
  obtain ⟨q1, hq1⟩ := EuclideanDomain.gcd_dvd_left (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0)
  obtain ⟨q2, hq2⟩ := EuclideanDomain.gcd_dvd_right (homEval d1 G1 u0 z0) (homEval d2 G2 u0 z0)
  refine ⟨u0, v0, z0, ?_, ?_, ?_⟩
  · rcases huz_ne with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
  · rw [hq1, eval_mul, hv0, zero_mul]
  · rw [hq2, eval_mul, hv0, zero_mul]

/-- Smoothness outside `critRatios k`: for `k ≥ 4`, `λ ∈ ℂ \ {0}`, and `λ ∉ critRatios k`,
`H_λ(u, v) = P_k(u) - λ P_k(v)` is irreducible in `ℂ[u][v]`. -/
lemma Hlam_irreducible_complex {k : ℕ} (hk : 4 ≤ k) {lam : ℂ} (hlam0 : lam ≠ 0)
    (hlam_not : lam ∉ critRatios k) :
    Irreducible (C (polyPk (R := ℂ) k) - C (C lam) * (polyPk (R := ℂ) k).map C : ℂ[X][X]) := by
  set H : ℂ[X][X] := C (polyPk (R := ℂ) k) - C (C lam) * (polyPk (R := ℂ) k).map C
  have hPk := polyPk_natDegree_leadingCoeff (K := ℂ) (by omega : 2 ≤ k)
  have hH_coeff : ∀ b a : ℕ, (H.coeff b).coeff a =
      (if b = 0 then (polyPk (R := ℂ) k).coeff a else 0) -
      (if a = 0 then lam * (polyPk (R := ℂ) k).coeff b else 0) := by
    intro b a
    simp only [H, coeff_sub, coeff_C, coeff_C_mul, coeff_map]
    split_ifs <;> simp
  have hH_tdeg_le : tdeg H ≤ k - 1 := by
    rw [tdeg_le_iff]
    intro b a hne
    rw [hH_coeff] at hne
    by_cases hb0 : b = 0
    · subst hb0
      by_cases ha0 : a = 0
      · subst ha0; omega
      · rw [if_pos rfl, if_neg ha0, sub_zero] at hne
        have := Polynomial.le_natDegree_of_ne_zero hne; omega
    · rw [if_neg hb0, zero_sub] at hne
      by_cases ha0 : a = 0
      · subst ha0
        rw [if_pos rfl] at hne
        have hne' : (polyPk (R := ℂ) k).coeff b ≠ 0 := fun h => hne (by simp [h])
        have := Polynomial.le_natDegree_of_ne_zero hne'; omega
      · simp [ha0] at hne
  have hH_lc : H.coeff (k - 1) = C (-lam * (2 * (k : ℂ))) := by
    ext a
    rw [hH_coeff, if_neg (by omega), zero_sub, coeff_C]
    split_ifs with ha0
    · subst ha0; rw [← hPk.1, ← Polynomial.leadingCoeff, hPk.2]; ring
    · simp
  have hH_lc_ne : (-lam * (2 * (k : ℂ))) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hlam0) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  have hH_deg : H.natDegree = k - 1 := by
    refine le_antisymm ((natDegree_le_tdeg H).trans hH_tdeg_le) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hH_lc]; exact C_ne_zero.mpr hH_lc_ne
  have hH_tdeg : tdeg H = k - 1 := le_antisymm hH_tdeg_le (hH_deg ▸ natDegree_le_tdeg H)
  have hH_nu : ¬ IsUnit H := by
    rw [isUnit_biv_iff]; rintro ⟨_, ht0⟩; omega
  refine ⟨hH_nu, fun G1 G2 hfac => ?_⟩
  by_contra hboth; push Not at hboth
  rcases hboth with ⟨hnu1, hnu2⟩
  have hHne : H ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hH_deg; omega
  have hne1 : G1 ≠ 0 := fun h0 => hHne (by rw [hfac, h0, zero_mul])
  have hne2 : G2 ≠ 0 := fun h0 => hHne (by rw [hfac, h0, mul_zero])
  have ht1_pos : 1 ≤ tdeg G1 := by
    by_contra h0; exact hnu1 ((isUnit_biv_iff G1).mpr ⟨hne1, by omega⟩)
  have ht2_pos : 1 ≤ tdeg G2 := by
    by_contra h0; exact hnu2 ((isUnit_biv_iff G2).mpr ⟨hne2, by omega⟩)
  set d1 := tdeg G1; set d2 := tdeg G2
  have hd_sum : d1 + d2 = k - 1 := by rw [← tdeg_mul hne1 hne2, ← hfac, hH_tdeg]
  have hdeg_sum : G1.natDegree + G2.natDegree = k - 1 := by
    rw [← Polynomial.natDegree_mul hne1 hne2, ← hfac, hH_deg]
  have hdeg1 : G1.natDegree = d1 := by
    have := natDegree_le_tdeg G1; have := natDegree_le_tdeg G2; omega
  have hdeg2 : G2.natDegree = d2 := by
    have := natDegree_le_tdeg G1; have := natDegree_le_tdeg G2; omega
  -- Leading v-coefficients of G1, G2 are nonzero constants c1, c2
  have hlc_mul : G1.leadingCoeff * G2.leadingCoeff = C (-lam * (2 * (k : ℂ))) := by
    rw [← Polynomial.leadingCoeff_mul, ← hfac, Polynomial.leadingCoeff, hH_deg, hH_lc]
  have hlc1_ne : G1.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne1
  have hlc2_ne : G2.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne2
  have hlc_deg : G1.leadingCoeff.natDegree + G2.leadingCoeff.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hlc1_ne hlc2_ne, hlc_mul, natDegree_C]
  have hc1_ne : (G1.coeff d1).coeff 0 ≠ 0 := by
    intro h0; apply hlc1_ne
    rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : G1.leadingCoeff.natDegree = 0),
      Polynomial.leadingCoeff, hdeg1, h0, C_0]
  have hc2_ne : (G2.coeff d2).coeff 0 ≠ 0 := by
    intro h0; apply hlc2_ne
    rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : G2.leadingCoeff.natDegree = 0),
      Polynomial.leadingCoeff, hdeg2, h0, C_0]
  -- Get a common projective zero (u0, v0, z0) ≠ (0, 0, 0)
  obtain ⟨u0, v0, z0, hnz, hG1z, hG2z⟩ :=
    homEval_exists_common_zero ht1_pos ht2_pos le_rfl le_rfl hc1_ne hc2_ne rfl rfl
  have hH_hom : homEval (k - 1) H u0 z0 = homEval d1 G1 u0 z0 * homEval d2 G2 u0 z0 := by
    rw [← hd_sum, hfac]; exact homEval_mul le_rfl le_rfl u0 z0
  by_cases hz0 : z0 = 0
  · subst hz0
    -- At z0 = 0: homEval (k - 1) H u0 0 = C (2*k*u0^(k-1)) - C (2*k*lam) * X^(k-1)
    have hHz0 : homEval (k - 1) H u0 0 = C (2 * (k : ℂ) * u0 ^ (k - 1)) - C (2 * (k : ℂ) * lam) * X ^ (k - 1) := by
      ext b
      have hR : (C (2 * (k : ℂ) * u0 ^ (k - 1)) - C (2 * (k : ℂ) * lam) * X ^ (k - 1)).coeff b =
          (if b = 0 then 2 * (k : ℂ) * u0 ^ (k - 1) else 0) -
          (if b = k - 1 then 2 * (k : ℂ) * lam else 0) := by
        rw [coeff_sub, coeff_C, coeff_C_mul_X_pow]
      rw [homEval_coeff, hR]
      by_cases hb : b ≤ k - 1
      · rw [if_pos hb]
        rw [Finset.sum_eq_single (k - 1 - b)]
        · have hsub : k - 1 - (k - 1 - b) - b = 0 := by omega
          rw [hsub, pow_zero, mul_one, hH_coeff]
          by_cases hb0 : b = 0
          · subst hb0
            simp only [Nat.sub_zero, ↓reduceIte, show k - 1 ≠ 0 by omega, sub_zero,
              show 0 ≠ k - 1 by omega]
            rw [← hPk.1, ← Polynomial.leadingCoeff, hPk.2]
          · by_cases hbk : b = k - 1
            · subst hbk
              simp only [hb0, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, zero_sub]
              rw [← hPk.1, ← Polynomial.leadingCoeff, hPk.2]; ring
            · simp only [hb0, ↓reduceIte, show k - 1 - b ≠ 0 by omega, sub_self, zero_mul, hbk]
        · intro a ha hne
          have hpos : k - 1 - a - b ≠ 0 := by rw [mem_range] at ha; omega
          rw [zero_pow hpos, mul_zero]
        · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
      · rw [if_neg hb, if_neg (by omega), if_neg (by omega), sub_self]
    have hHval : (homEval (k - 1) H u0 0).eval v0 = 0 := by rw [hH_hom, eval_mul, hG1z, zero_mul]
    have hHder : (homEval (k - 1) H u0 0).derivative.eval v0 = 0 := by
      rw [hH_hom, derivative_mul, eval_add, eval_mul, eval_mul, hG1z, hG2z, mul_zero, zero_mul, add_zero]
    rw [hHz0] at hHval hHder
    rw [derivative_sub, derivative_C, zero_sub, derivative_C_mul_X_pow] at hHder
    simp only [eval_neg, eval_mul, eval_C, eval_pow, eval_X] at hHder
    have hv0 : v0 = 0 := by
      have hne : -((2 * (k : ℂ) * lam) * ((k - 1 : ℕ) : ℂ)) ≠ 0 := by
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hkm1 : ((k - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hk0) hlam0) hkm1)
      have hvpow : v0 ^ (k - 1 - 1) = 0 := by
        have : -((2 * (k : ℂ) * lam) * ((k - 1 : ℕ) : ℂ)) * v0 ^ (k - 1 - 1) = 0 := by
          linear_combination hHder
        exact (mul_eq_zero.mp this).resolve_left hne
      exact pow_eq_zero_iff (by omega : k - 1 - 1 ≠ 0) |>.mp hvpow
    simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X, hv0,
      zero_pow (by omega : k - 1 ≠ 0), mul_zero, sub_zero] at hHval
    have hu0 : u0 = 0 := by
      have h2k : (2 * (k : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      exact pow_eq_zero_iff (by omega : k - 1 ≠ 0) |>.mp ((mul_eq_zero.mp hHval).resolve_left h2k)
    rcases hnz with h | h | h
    · exact h hu0
    · exact h hv0
    · exact h rfl
  · set u' := u0 / z0; set v' := v0 / z0
    have h1ev : eval2D u' v' G1 = 0 := by
      have h := homEval_eval_of_ne_zero (d := d1) (G := G1) (u := u0) (v := v0) le_rfl hz0
      rw [hG1z] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero d1 hz0)
    have h2ev : eval2D u' v' G2 = 0 := by
      have h := homEval_eval_of_ne_zero (d := d2) (G := G2) (u := u0) (v := v0) le_rfl hz0
      rw [hG2z] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero d2 hz0)
    have hHv : (C ((polyPk (R := ℂ) k).eval u') - C lam * polyPk (R := ℂ) k) =
        (G1.map (Polynomial.evalRingHom u')) * (G2.map (Polynomial.evalRingHom u')) := by
      have := congr_arg (Polynomial.mapRingHom (Polynomial.evalRingHom u')) hfac
      simp only [H, map_mul, map_sub, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.coe_evalRingHom, eval_C, Polynomial.map_map] at this
      have hcomp : (Polynomial.evalRingHom u').comp C = RingHom.id ℂ := by ext x; simp
      rwa [hcomp, Polynomial.map_id] at this
    have hcrit_v : (polyPk (R := ℂ) k).derivative.eval v' = 0 := by
      have hd := congr_arg (fun p => p.derivative.eval v') hHv
      rw [derivative_sub, derivative_C, zero_sub, derivative_C_mul, derivative_mul] at hd
      simp only [eval_neg, eval_mul, eval_C, eval_add] at hd
      have h1v : (G1.map (Polynomial.evalRingHom u')).eval v' = 0 := h1ev
      have h2v : (G2.map (Polynomial.evalRingHom u')).eval v' = 0 := h2ev
      rw [h1v, h2v, mul_zero, zero_mul, add_zero] at hd
      exact (mul_eq_zero.mp (neg_eq_zero.mp hd)).resolve_left hlam0
    let evalS : ℂ[X][X] →+* ℂ[X] := Polynomial.evalRingHom (C v')
    have hevalS_eval : ∀ P : ℂ[X][X], (evalS P).eval u' = eval2D u' v' P := by
      intro P
      induction P using Polynomial.induction_on' with
      | add f g hf hg => simp [map_add, hf, hg]
      | monomial b p => simp [evalS, eval2D]
    have hHu : polyPk (R := ℂ) k - C (lam * (polyPk (R := ℂ) k).eval v') = evalS G1 * evalS G2 := by
      have := congr_arg evalS hfac
      rw [map_mul] at this
      have hHS : evalS H = polyPk (R := ℂ) k - C (lam * (polyPk (R := ℂ) k).eval v') := by
        simp only [H, evalS, map_sub, map_mul, Polynomial.coe_evalRingHom, eval_C]
        congr 1
        have : ((polyPk (R := ℂ) k).map C).eval (C v') = C ((polyPk (R := ℂ) k).eval v') :=
          Polynomial.eval_map_apply C v'
        rw [this]
      rwa [hHS] at this
    have hcrit_u : (polyPk (R := ℂ) k).derivative.eval u' = 0 := by
      have hd := congr_arg (fun p => p.derivative.eval u') hHu
      rw [derivative_sub, derivative_C, sub_zero, derivative_mul, eval_add, eval_mul, eval_mul,
        hevalS_eval, hevalS_eval, h1ev, h2ev, mul_zero, zero_mul, add_zero] at hd
      exact hd
    have hHev : (polyPk (R := ℂ) k).eval u' = lam * (polyPk (R := ℂ) k).eval v' := by
      have h0 := congr_arg (fun p => p.eval v') hHv
      simp only [eval_sub, eval_C, eval_mul] at h0
      have h1v : (G1.map (Polynomial.evalRingHom u')).eval v' = 0 := h1ev
      rw [h1v, zero_mul] at h0
      exact sub_eq_zero.mp h0
    have hPv_ne : (polyPk (R := ℂ) k).eval v' ≠ 0 := polyPk_ne_zero_at_crit (by omega) hcrit_v
    have hlam_eq : lam = (polyPk (R := ℂ) k).eval u' / (polyPk (R := ℂ) k).eval v' :=
      (eq_div_iff hPv_ne).mpr hHev.symm
    have hderiv_ne : (polyPk (R := ℂ) k).derivative ≠ 0 := by
      intro h0
      have h1 := polyPk_natDegree_leadingCoeff (K := ℂ) (by omega : 2 ≤ k)
      have h2 := congr_arg (fun p => p.coeff (k - 2)) h0
      rw [coeff_zero, Polynomial.coeff_derivative] at h2
      have hidx : k - 2 + 1 = k - 1 := by omega
      rw [hidx, ← h1.1, ← Polynomial.leadingCoeff, h1.2] at h2
      have hcast : ((k - 2 : ℕ) : ℂ) + 1 = ((k - 1 : ℕ) : ℂ) := by exact_mod_cast hidx
      rw [hcast] at h2
      have hkm1 : ((k - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (mul_ne_zero two_ne_zero hk0) hkm1 h2
    apply hlam_not
    unfold critRatios
    refine mem_image.mpr ⟨(u', v'), mem_product.mpr ⟨?_, ?_⟩, hlam_eq.symm⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hderiv_ne]; exact hcrit_u
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hderiv_ne]; exact hcrit_v

/-- `H_λ(u, v) = P_k(u) - λ P_k(v)` has NO linear factor over `ℚ` for `k ≥ 4`, `λ > 0`, `λ ≠ 1`. -/
lemma Hlam_no_linear_factor {k : ℕ} (hk : 4 ≤ k) {lam : ℚ} (hlam_pos : 0 < lam) (hlam_ne1 : lam ≠ 1)
    {G : ℚ[X][X]} (hdvd : G ∣ C (polyPk (R := ℚ) k) - C (C lam) * (polyPk (R := ℚ) k).map C) :
    tdeg G ≠ 1 := by
  intro ht1
  set H : ℚ[X][X] := C (polyPk (R := ℚ) k) - C (C lam) * (polyPk (R := ℚ) k).map C
  obtain ⟨Q, hQ⟩ := hdvd
  have hPk := polyPk_natDegree_leadingCoeff (K := ℚ) (by omega : 2 ≤ k)
  have hH_coeff : ∀ b a : ℕ, (H.coeff b).coeff a =
      (if b = 0 then (polyPk (R := ℚ) k).coeff a else 0) -
      (if a = 0 then lam * (polyPk (R := ℚ) k).coeff b else 0) := by
    intro b a; simp only [H, coeff_sub, coeff_C, coeff_C_mul, coeff_map]; split_ifs <;> simp
  have hH_lc : H.coeff (k - 1) = C (-lam * (2 * (k : ℚ))) := by
    ext a; rw [hH_coeff, if_neg (by omega), zero_sub, coeff_C]
    split_ifs with ha0
    · subst ha0; rw [← hPk.1, ← Polynomial.leadingCoeff, hPk.2]; ring
    · simp
  have hH_lc_ne : (-lam * (2 * (k : ℚ))) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hlam_pos.ne') (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  have hH_tdeg_le : tdeg H ≤ k - 1 := by
    rw [tdeg_le_iff]; intro b a hne; rw [hH_coeff] at hne
    by_cases hb0 : b = 0
    · subst hb0; by_cases ha0 : a = 0; · omega
      rw [if_pos rfl, if_neg ha0, sub_zero] at hne
      have := Polynomial.le_natDegree_of_ne_zero hne; omega
    · rw [if_neg hb0, zero_sub] at hne
      by_cases ha0 : a = 0
      · subst ha0; rw [if_pos rfl] at hne
        have hne' : (polyPk (R := ℚ) k).coeff b ≠ 0 := fun h => hne (by simp [h])
        have := Polynomial.le_natDegree_of_ne_zero hne'; omega
      · simp [ha0] at hne
  have hH_deg : H.natDegree = k - 1 :=
    le_antisymm ((natDegree_le_tdeg H).trans hH_tdeg_le)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hH_lc]; exact C_ne_zero.mpr hH_lc_ne))
  have hH_tdeg : tdeg H = k - 1 := le_antisymm hH_tdeg_le (hH_deg ▸ natDegree_le_tdeg H)
  have hHne : H ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hH_deg; omega
  have hGne : G ≠ 0 := fun h0 => hHne (by rw [hQ, h0, zero_mul])
  have hQne : Q ≠ 0 := fun h0 => hHne (by rw [hQ, h0, mul_zero])
  have htQ : 1 + tdeg Q = k - 1 := by
    have hmul := tdeg_mul hGne hQne
    rw [← hQ, hH_tdeg, ht1] at hmul; exact hmul.symm
  have hdQ : G.natDegree + Q.natDegree = k - 1 := by
    rw [← Polynomial.natDegree_mul hGne hQne, ← hQ, hH_deg]
  have hGdeg : G.natDegree = 1 := by
    have := natDegree_le_tdeg G; have := natDegree_le_tdeg Q; omega
  have hlc_mul : G.leadingCoeff * Q.leadingCoeff = C (-lam * (2 * (k : ℚ))) := by
    rw [← Polynomial.leadingCoeff_mul, ← hQ, Polynomial.leadingCoeff, hH_deg, hH_lc]
  have hlcG_ne : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hGne
  have hlcQ_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
  have hlcG_deg0 : G.leadingCoeff.natDegree = 0 := by
    have h1 := Polynomial.natDegree_mul hlcG_ne hlcQ_ne
    rw [hlc_mul, natDegree_C] at h1; omega
  set c0 := (G.coeff 1).coeff 0
  have hc0 : c0 ≠ 0 := fun h0 => hlcG_ne (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hlcG_deg0, Polynomial.leadingCoeff, hGdeg]
    change C c0 = 0; rw [h0, C_0])
  have hG1 : G.coeff 1 = C c0 := by
    simpa [Polynomial.leadingCoeff, hGdeg, c0] using Polynomial.eq_C_of_natDegree_eq_zero hlcG_deg0
  have hG0_deg : (G.coeff 0).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro a ha; by_contra hne
    have := coeff_ne_zero_add_le_tdeg hne; omega
  let A : ℚ := -((G.coeff 0).coeff 1) / c0
  let B : ℚ := -((G.coeff 0).coeff 0) / c0
  let L : ℚ[X] := C A * X + C B
  have hGL : G.eval L = 0 := by
    have hGeq : G = C (G.coeff 0) + C (C c0) * X := by
      ext b; by_cases hb0 : b = 0
      · subst hb0; simp
      · by_cases hb1 : b = 1
        · subst hb1; simp [hG1]
        · have hgt : G.natDegree < b := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, coeff_add, coeff_C, if_neg hb0, zero_add,
            coeff_C_mul, coeff_X, if_neg (Ne.symm hb1), mul_zero]
    rw [hGeq, eval_add, eval_mul, eval_C, eval_C, eval_X]
    ext a
    simp only [coeff_add, coeff_C_mul, coeff_zero, L, coeff_C, coeff_X]
    by_cases ha0 : a = 0
    · subst ha0; simp [B]; field_simp [hc0]; ring
    · by_cases ha1 : a = 1
      · subst ha1; simp [A]; field_simp [hc0]; ring
      · have h0 : (G.coeff 0).coeff a = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h0, ha0, Ne.symm ha1]
  have hHL : polyPk (R := ℚ) k = C lam * (polyPk (R := ℚ) k).comp L := by
    have h0 : H.eval L = 0 := by rw [hQ, eval_mul, hGL, zero_mul]
    have hmapC_eval : ∀ p : ℚ[X], (p.map C).eval L = p.comp L := by
      intro p
      induction p using Polynomial.induction_on' with
      | add f g hf hg => simp [Polynomial.map_add, eval_add, add_comp, hf, hg]
      | monomial n a => simp [Polynomial.map_monomial, eval_monomial, Polynomial.monomial_comp]
    have hHev : H.eval L = polyPk (R := ℚ) k - C lam * (polyPk (R := ℚ) k).comp L := by
      simp only [H, eval_sub, eval_mul, eval_C, hmapC_eval]
    rw [hHev] at h0
    exact sub_eq_zero.mp h0
  have hcomp_eq : (polyPk (R := ℚ) k).comp L =
      (C A * X + C (B + 1)) ^ k - (C A * X + C (B - 1)) ^ k := by
    simp only [polyPk, sub_comp, pow_comp, add_comp, X_comp, one_comp, L, C_add, C_sub, C_1]
    ring
  rw [hcomp_eq] at hHL
  have hlin_pow_coeff : ∀ (c : ℚ) (i : ℕ), i ≤ k →
      ((C A * X + C c) ^ k).coeff i = (Nat.choose k i : ℚ) * A ^ i * c ^ (k - i) := by
    intro c i hi
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ j : ℕ, (((C A * X) ^ j * (C c) ^ (k - j) * (Nat.choose k j : ℚ[X])).coeff i) =
        if j = i then (Nat.choose k j : ℚ) * A ^ j * c ^ (k - j) else 0 := by
      intro j
      rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
      have : C (A ^ j) * X ^ j * C (c ^ (k - j)) * C (Nat.choose k j : ℚ) =
          C ((Nat.choose k j : ℚ) * A ^ j * c ^ (k - j)) * X ^ j := by
        simp only [C_mul]; ring
      rw [this, coeff_C_mul_X_pow]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    simp_rw [hterm]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi'; exact absurd (mem_range.mpr (by omega)) hi'
  have hc_km1 := congr_arg (fun p => p.coeff (k - 1)) hHL
  rw [polyPk_coeff, if_pos (by omega), coeff_C_mul, coeff_sub,
    hlin_pow_coeff (B + 1) (k - 1) (by omega), hlin_pow_coeff (B - 1) (k - 1) (by omega)] at hc_km1
  have hk1 : k - (k - 1) = 1 := by omega
  have hchk1 : Nat.choose k (k - 1) = k := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k), hk1, Nat.choose_one_right]
  rw [hk1, pow_one, pow_one, pow_one, hchk1] at hc_km1
  have hlamA : lam * A ^ (k - 1) = 1 := by
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2k : (2 * (k : ℚ)) ≠ 0 := mul_ne_zero two_ne_zero hk0
    apply mul_left_cancel₀ h2k
    linear_combination -hc_km1
  have hA0 : A ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega : k - 1 ≠ 0), mul_zero] at hlamA; exact zero_ne_one hlamA
  -- 2. Coefficient of X^(k - 2): 0 = lam * C(k, 2) * A^(k - 2) * ((B + 1)^2 - (B - 1)^2)
  have hc_km2 := congr_arg (fun p => p.coeff (k - 2)) hHL
  rw [polyPk_coeff, if_pos (by omega), coeff_C_mul, coeff_sub,
    hlin_pow_coeff (B + 1) (k - 2) (by omega), hlin_pow_coeff (B - 1) (k - 2) (by omega)] at hc_km2
  have hk2 : k - (k - 2) = 2 := by omega
  rw [hk2] at hc_km2
  have hB0 : B = 0 := by
    have hch2 : (Nat.choose k (k - 2) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have h1 : lam * (Nat.choose k (k - 2) : ℚ) * A ^ (k - 2) * (4 * B) = 0 := by
      linear_combination -hc_km2
    have hne : lam * (Nat.choose k (k - 2) : ℚ) * A ^ (k - 2) * 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hlam_pos.ne' hch2) (pow_ne_zero _ hA0)) (by norm_num)
    exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hne
  -- 3. Coefficient of X^(k - 3) (with B = 0): 2 * C(k, 3) = lam * 2 * C(k, 3) * A^(k - 3)
  have hc_km3 := congr_arg (fun p => p.coeff (k - 3)) hHL
  rw [polyPk_coeff, if_pos (by omega), coeff_C_mul, coeff_sub,
    hlin_pow_coeff (B + 1) (k - 3) (by omega), hlin_pow_coeff (B - 1) (k - 3) (by omega), hB0] at hc_km3
  have hk3 : k - (k - 3) = 3 := by omega
  rw [hk3] at hc_km3
  have hlamA3 : lam * A ^ (k - 3) = 1 := by
    have hch3 : (Nat.choose k (k - 3) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have h2c : (2 * (Nat.choose k (k - 3) : ℚ)) ≠ 0 := mul_ne_zero two_ne_zero hch3
    apply mul_left_cancel₀ h2c
    linear_combination -hc_km3
  -- Divide: A^2 = 1 ⇒ A = ±1 ⇒ lam = ±1, contradicting lam > 0 and lam ≠ 1!
  have hA2 : A ^ 2 = 1 := by
    have hpow : A ^ (k - 1) = A ^ 2 * A ^ (k - 3) := by rw [← pow_add]; congr 1; omega
    rw [hpow] at hlamA
    have : A ^ 2 * (lam * A ^ (k - 3)) = 1 := by linear_combination hlamA
    rwa [hlamA3, mul_one] at this
  rcases mul_eq_zero.mp (show (A - 1) * (A + 1) = 0 by linear_combination hA2) with hA1 | hAm1
  · have hAe : A = 1 := sub_eq_zero.mp hA1
    rw [hAe, one_pow, mul_one] at hlamA
    exact hlam_ne1 hlamA
  · have hAe : A = -1 := eq_neg_of_add_eq_zero_left hAm1
    rw [hAe] at hlamA
    rcases neg_one_pow_eq_or ℚ (k - 1) with h1 | hm1
    · rw [h1, mul_one] at hlamA; exact hlam_ne1 hlamA
    · rw [hm1, mul_neg_one] at hlamA; linarith

/-- Gauss-type factorization in `ℤ[X][X]`: any `F ∈ ℤ[X][X]` with nonzero constant leading
`s`-coefficient and `F.natDegree ≥ 1` factors as `C (C c0) * L.prod` where every `G ∈ L`
is irreducible in `ℚ[X][X]` with `1 ≤ G.natDegree` and nonzero constant leading `s`-coefficient. -/
lemma factor_int_biv_of_const_lc (F : ℤ[X][X]) (hdeg : 1 ≤ F.natDegree)
    {ℓ : ℤ} (hℓ : ℓ ≠ 0) (hlc : F.leadingCoeff = C ℓ) :
    ∃ (c0 : ℤ) (L : List (ℤ[X][X])), c0 ≠ 0 ∧ F = C (C c0) * L.prod ∧
      ∀ G ∈ L, Irreducible (polyMapR (Int.castRingHom ℚ) G) ∧
        1 ≤ G.natDegree ∧ (∃ c : ℤ, c ≠ 0 ∧ G.leadingCoeff = C c) := by
  -- Helper: a prime p : ℕ is prime in ℤ[X][X] (p ∣ A * B ⇒ p ∣ A ∨ p ∣ B)
  have hprime_dvd : ∀ (p : ℕ), p.Prime → ∀ (A B : ℤ[X][X]),
      C (C (p : ℤ)) ∣ A * B → C (C (p : ℤ)) ∣ A ∨ C (C (p : ℤ)) ∣ B := by
    intro p hp A B hdvd
    have : Fact p.Prime := ⟨hp⟩
    let φ : ℤ[X][X] →+* (ZMod p)[X][X] := polyMapR (Int.castRingHom (ZMod p))
    have hker : ∀ P : ℤ[X][X], φ P = 0 ↔ C (C (p : ℤ)) ∣ P := by
      intro P
      constructor
      · intro h0
        refine ⟨∑ b ∈ P.support, monomial b (∑ a ∈ (P.coeff b).support,
            monomial a (((P.coeff b).coeff a) / (p : ℤ))), ?_⟩
        ext b a
        have hd : (p : ℤ) ∣ (P.coeff b).coeff a := by
          have := congr_arg (fun Q => (Q.coeff b).coeff a) h0
          rw [polyMapR_coeff_coeff] at this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using this)
        simp only [coeff_C_mul, Polynomial.finsetSum_coeff, coeff_monomial]
        by_cases hb : b ∈ P.support
        · rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte, Polynomial.finsetSum_coeff, coeff_monomial]
            by_cases ha : a ∈ (P.coeff b).support
            · rw [Finset.sum_eq_single a]
              · simp only [↓reduceIte]; exact (Int.mul_ediv_cancel' hd).symm
              · intro j _ hja; simp [hja]
              · intro ha'; exact absurd ha ha'
            · rw [Finset.sum_eq_zero (fun j hj => if_neg (fun hje : j = a => ha (hje ▸ hj)))]
              rw [mul_zero]; exact Polynomial.notMem_support_iff.mp ha
          · intro j _ hjb; simp [hjb]
          · intro hb'; exact absurd hb hb'
        · rw [Finset.sum_eq_zero (fun j hj => by rw [if_neg (fun hje : j = b => hb (hje ▸ hj)), coeff_zero])]
          simp only [mul_zero]
          have hP0 : P.coeff b = 0 := Polynomial.notMem_support_iff.mp hb
          rw [hP0, coeff_zero]
      · rintro ⟨Q, rfl⟩
        rw [map_mul]
        have hp0 : φ (C (C (p : ℤ))) = 0 := by
          ext b a; rw [polyMapR_coeff_coeff]
          simp only [coeff_C, coeff_zero]
          split_ifs <;> simp
        rw [hp0, zero_mul]
    have h0 : φ A * φ B = 0 := by rw [← map_mul]; exact (hker _).mpr hdvd
    rcases mul_eq_zero.mp h0 with hA | hB
    · exact Or.inl ((hker A).mp hA)
    · exact Or.inr ((hker B).mp hB)
  -- Helper: clearing an integer scalar factor from m * G = A * B in ℤ[X][X]
  have hclear : ∀ (m : ℕ), 1 ≤ m → ∀ (G A B : ℤ[X][X]),
      C (C (m : ℤ)) * G = A * B →
      ∃ (A' B' : ℤ[X][X]) (m1 m2 : ℕ), 1 ≤ m1 ∧ 1 ≤ m2 ∧
        A = C (C (m1 : ℤ)) * A' ∧ B = C (C (m2 : ℤ)) * B' ∧ G = A' * B' := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm G A B hEq
      by_cases hm1 : m = 1
      · subst hm1; refine ⟨A, B, 1, 1, le_rfl, le_rfl, by simp, by simp, ?_⟩; simpa using hEq
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      let m' := m / p
      have hpm' : p * m' = m := Nat.mul_div_cancel' hpm
      have hm'1 : 1 ≤ m' := Nat.one_le_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hpm'; omega
      have hm'lt : m' < m := by
        calc m' = 1 * m' := (one_mul m').symm
          _ < p * m' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
          _ = m := hpm'
      have hdvdAB : C (C (p : ℤ)) ∣ A * B := by
        rw [← hEq, ← hpm', Nat.cast_mul, map_mul, map_mul, mul_assoc]
        exact dvd_mul_right _ _
      have hpne : (C (C (p : ℤ)) : ℤ[X][X]) ≠ 0 := by
        simp [hp.ne_zero]
      rcases hprime_dvd p hp A B hdvdAB with ⟨A1, hA1⟩ | ⟨B1, hB1⟩
      · have hEq' : C (C (m' : ℤ)) * G = A1 * B := by
          apply mul_left_cancel₀ hpne
          rw [← mul_assoc, ← map_mul, ← map_mul, ← Nat.cast_mul, hpm', hEq, hA1, mul_assoc]
        obtain ⟨A', B', m1, m2, hm1', hm2', hA', hB', hG'⟩ := ih m' hm'lt hm'1 G A1 B hEq'
        refine ⟨A', B', p * m1, m2, by nlinarith [hp.two_le], hm2', ?_, hB', hG'⟩
        rw [hA1, hA', ← mul_assoc, ← map_mul, ← map_mul, Nat.cast_mul]
      · have hEq' : C (C (m' : ℤ)) * G = A * B1 := by
          apply mul_left_cancel₀ hpne
          rw [← mul_assoc, ← map_mul, ← map_mul, ← Nat.cast_mul, hpm', hEq, hB1]
          ring
        obtain ⟨A', B', m1, m2, hm1', hm2', hA', hB', hG'⟩ := ih m' hm'lt hm'1 G A B1 hEq'
        refine ⟨A', B', m1, p * m2, hm1', by nlinarith [hp.two_le], hA', ?_, hG'⟩
        rw [hB1, hB', ← mul_assoc, ← map_mul, ← map_mul, Nat.cast_mul]
  -- Strong induction on F.natDegree
  suffices hmain : ∀ d : ℕ, ∀ F : ℤ[X][X], F.natDegree = d → 1 ≤ d →
      (∃ ℓ : ℤ, ℓ ≠ 0 ∧ F.leadingCoeff = C ℓ) →
      ∃ (c0 : ℤ) (L : List (ℤ[X][X])), c0 ≠ 0 ∧ F = C (C c0) * L.prod ∧
        ∀ G ∈ L, Irreducible (polyMapR (Int.castRingHom ℚ) G) ∧
          1 ≤ G.natDegree ∧ (∃ c : ℤ, c ≠ 0 ∧ G.leadingCoeff = C c) by
    exact hmain F.natDegree F rfl hdeg ⟨ℓ, hℓ, hlc⟩
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro F hFdeg hd1 ⟨ℓ, hℓ, hFlc⟩
    let φQ : ℤ[X][X] →+* ℚ[X][X] := polyMapR (Int.castRingHom ℚ)
    have hφQ_inj : Function.Injective φQ :=
      Polynomial.map_injective _ (Polynomial.map_injective _ Int.cast_injective)
    have hφQ_deg : ∀ P : ℤ[X][X], (φQ P).natDegree = P.natDegree := fun P =>
      Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective) P
    by_cases hirr : Irreducible (φQ F)
    · exact ⟨1, [F], one_ne_zero, by simp, fun G hG => by
        simp only [List.mem_singleton] at hG; subst hG
        exact ⟨hirr, by omega, ⟨ℓ, hℓ, hFlc⟩⟩⟩
    · have hnotU : ¬ IsUnit (φQ F) := by
        rw [isUnit_biv_iff]; rintro ⟨_, ht0⟩
        have := natDegree_le_tdeg (φQ F); rw [hφQ_deg, hFdeg] at this; omega
      have hreducible : ∃ AQ BQ : ℚ[X][X], φQ F = AQ * BQ ∧ ¬ IsUnit AQ ∧ ¬ IsUnit BQ := by
        by_contra h
        push Not at h
        exact hirr ⟨hnotU, fun a b hab => by
          by_cases ha : IsUnit a
          · exact Or.inl ha
          · exact Or.inr (h a b hab ha)⟩
      obtain ⟨AQ, BQ, hABQ, hnuA, hnuB⟩ := hreducible
      have hclear_rat : ∀ P : ℚ[X][X], ∃ (m : ℕ) (PZ : ℤ[X][X]), 1 ≤ m ∧
          C (C (m : ℚ)) * P = φQ PZ := by
        intro P
        let denoms : Finset ℕ := P.support.biUnion fun b => (P.coeff b).support.image fun a => ((P.coeff b).coeff a).den
        let m : ℕ := ∏ q ∈ denoms, q
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q hq => by
          simp only [denoms, mem_biUnion, mem_image] at hq
          obtain ⟨b, _, a, _, rfl⟩ := hq; exact Rat.den_nz _)
        have hdvd_all : ∀ b a : ℕ, ((P.coeff b).coeff a).den ∣ m := by
          intro b a
          by_cases hb : b ∈ P.support
          · by_cases ha : a ∈ (P.coeff b).support
            · exact Finset.dvd_prod_of_mem _ (mem_biUnion.mpr ⟨b, hb, mem_image.mpr ⟨a, ha, rfl⟩⟩)
            · have h0 : (P.coeff b).coeff a = 0 := Polynomial.notMem_support_iff.mp ha
              rw [h0]; simp
          · have h0 : P.coeff b = 0 := Polynomial.notMem_support_iff.mp hb
            rw [h0, coeff_zero]; simp
        let PZ : ℤ[X][X] := ∑ b ∈ P.support, monomial b (∑ a ∈ (P.coeff b).support,
          monomial a (((P.coeff b).coeff a).num * ((m / ((P.coeff b).coeff a).den : ℕ) : ℤ)))
        refine ⟨m, PZ, hm1, ?_⟩
        ext b a
        rw [polyMapR_coeff_coeff]
        simp only [coeff_C_mul]
        by_cases hb : b ∈ P.support
        · by_cases ha : a ∈ (P.coeff b).support
          · set q : ℚ := (P.coeff b).coeff a
            have hPZ : (PZ.coeff b).coeff a = q.num * ((m / q.den : ℕ) : ℤ) := by
              simp only [PZ, Polynomial.finsetSum_coeff, coeff_monomial]
              rw [Finset.sum_eq_single b]
              · simp only [↓reduceIte, Polynomial.finsetSum_coeff, coeff_monomial]
                rw [Finset.sum_eq_single a]
                · simp [q]
                · intro j _ hja; simp [hja]
                · intro ha'; exact absurd ha ha'
              · intro j _ hjb; simp [hjb]
              · intro hb'; exact absurd hb hb'
            rw [hPZ]
            have hmul : q.den * (m / q.den) = m := Nat.mul_div_cancel' (hdvd_all b a)
            have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
            have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz q)
            have hrat : (m : ℚ) * q = (q.num : ℚ) * ((m / q.den : ℕ) : ℚ) := by
              conv_lhs => rw [hq, ← hmul, Nat.cast_mul]
              field_simp [hd0]
            rw [hrat]
            change (q.num : ℚ) * ((m / q.den : ℕ) : ℚ) = ((q.num * ((m / q.den : ℕ) : ℤ) : ℤ) : ℚ)
            push_cast; rfl
          · have h0 : (P.coeff b).coeff a = 0 := Polynomial.notMem_support_iff.mp ha
            have hPZ0 : (PZ.coeff b).coeff a = 0 := by
              simp only [PZ, Polynomial.finsetSum_coeff, coeff_monomial]
              rw [Finset.sum_eq_single b]
              · simp only [↓reduceIte, Polynomial.finsetSum_coeff, coeff_monomial]
                exact Finset.sum_eq_zero fun j hj => if_neg (fun hje : j = a => ha (hje ▸ hj))
              · intro j _ hjb; simp [hjb]
              · intro hb'; exact absurd hb hb'
            simp [h0, hPZ0]
        · have h0 : P.coeff b = 0 := Polynomial.notMem_support_iff.mp hb
          have hPZ0 : PZ.coeff b = 0 := by
            simp only [PZ, Polynomial.finsetSum_coeff, coeff_monomial]
            exact Finset.sum_eq_zero fun j hj => if_neg (fun hje : j = b => hb (hje ▸ hj))
          simp [h0, hPZ0]
      obtain ⟨mA, AZ, hmA1, hAZ⟩ := hclear_rat AQ
      obtain ⟨mB, BZ, hmB1, hBZ⟩ := hclear_rat BQ
      have hmulZ : C (C ((mA * mB : ℕ) : ℤ)) * F = AZ * BZ := by
        apply hφQ_inj
        rw [map_mul, map_mul, ← hAZ, ← hBZ]
        have hcast : φQ (C (C ((mA * mB : ℕ) : ℤ))) = C (C (mA : ℚ)) * C (C (mB : ℚ)) := by
          simp [φQ, polyMapR, Nat.cast_mul, map_mul]
        rw [hcast, hABQ]; ring
      obtain ⟨A', B', m1, m2, hm1, hm2, hA'eq, hB'eq, hFAB'⟩ :=
        hclear (mA * mB) (by nlinarith) F AZ BZ hmulZ
      have hFne : F ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hFdeg; omega
      have hA'ne : A' ≠ 0 := fun h0 => hFne (by rw [hFAB', h0, zero_mul])
      have hB'ne : B' ≠ 0 := fun h0 => hFne (by rw [hFAB', h0, mul_zero])
      have hdeg_sum : A'.natDegree + B'.natDegree = d := by
        rw [← Polynomial.natDegree_mul hA'ne hB'ne, ← hFAB', hFdeg]
      have hlc_mul : A'.leadingCoeff * B'.leadingCoeff = C ℓ := by
        rw [← Polynomial.leadingCoeff_mul, ← hFAB', hFlc]
      have hlcA_ne : A'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA'ne
      have hlcB_ne : B'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB'ne
      have hlc_deg : A'.leadingCoeff.natDegree + B'.leadingCoeff.natDegree = 0 := by
        rw [← Polynomial.natDegree_mul hlcA_ne hlcB_ne, hlc_mul, natDegree_C]
      have hlcA_const : ∃ cA : ℤ, cA ≠ 0 ∧ A'.leadingCoeff = C cA :=
        ⟨A'.leadingCoeff.coeff 0, fun h0 => hlcA_ne (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : A'.leadingCoeff.natDegree = 0), h0, C_0]),
          Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
      have hlcB_const : ∃ cB : ℤ, cB ≠ 0 ∧ B'.leadingCoeff = C cB :=
        ⟨B'.leadingCoeff.coeff 0, fun h0 => hlcB_ne (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : B'.leadingCoeff.natDegree = 0), h0, C_0]),
          Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
      have hA'deg_pos : 1 ≤ A'.natDegree := by
        by_contra h0
        have hd0 : A'.natDegree = 0 := by omega
        obtain ⟨cA, hcA, hA'lc⟩ := hlcA_const
        have hA'eqC : A' = C (C cA) := by
          have h1 : A' = C (A'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          have h2 : A'.coeff 0 = A'.leadingCoeff := by rw [Polynomial.leadingCoeff, hd0]
          rw [h1, h2, hA'lc]
        apply hnuA
        have hAQ_eq : C (C (mA : ℚ)) * AQ = C (C ((m1 : ℚ) * (cA : ℚ))) := by
          rw [hAZ, hA'eq, hA'eqC]; simp [φQ, polyMapR, map_mul]
        have hmA_ne : (mA : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hAQ_C : AQ = C (C ((m1 : ℚ) * (cA : ℚ) / (mA : ℚ))) := by
          apply mul_left_cancel₀ (C_ne_zero.mpr (C_ne_zero.mpr hmA_ne))
          rw [hAQ_eq, ← C_mul, ← C_mul, mul_div_cancel₀ _ hmA_ne]
        rw [hAQ_C]
        have hcne : (m1 : ℚ) * (cA : ℚ) / (mA : ℚ) ≠ 0 :=
          div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr hcA)) hmA_ne
        exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit hcne))
      have hB'deg_pos : 1 ≤ B'.natDegree := by
        by_contra h0
        have hd0 : B'.natDegree = 0 := by omega
        obtain ⟨cB, hcB, hB'lc⟩ := hlcB_const
        have hB'eqC : B' = C (C cB) := by
          have h1 : B' = C (B'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          have h2 : B'.coeff 0 = B'.leadingCoeff := by rw [Polynomial.leadingCoeff, hd0]
          rw [h1, h2, hB'lc]
        apply hnuB
        have hBQ_eq : C (C (mB : ℚ)) * BQ = C (C ((m2 : ℚ) * (cB : ℚ))) := by
          rw [hBZ, hB'eq, hB'eqC]; simp [φQ, polyMapR, map_mul]
        have hmB_ne : (mB : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hBQ_C : BQ = C (C ((m2 : ℚ) * (cB : ℚ) / (mB : ℚ))) := by
          apply mul_left_cancel₀ (C_ne_zero.mpr (C_ne_zero.mpr hmB_ne))
          rw [hBQ_eq, ← C_mul, ← C_mul, mul_div_cancel₀ _ hmB_ne]
        rw [hBQ_C]
        have hcne : (m2 : ℚ) * (cB : ℚ) / (mB : ℚ) ≠ 0 :=
          div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr hcB)) hmB_ne
        exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit hcne))
      obtain ⟨c1, L1, hc1, hL1eq, hL1prop⟩ := ih A'.natDegree (by omega) A' rfl hA'deg_pos hlcA_const
      obtain ⟨c2, L2, hc2, hL2eq, hL2prop⟩ := ih B'.natDegree (by omega) B' rfl hB'deg_pos hlcB_const
      refine ⟨c1 * c2, L1 ++ L2, mul_ne_zero hc1 hc2, ?_, ?_⟩
      · rw [hFAB', hL1eq, hL2eq, List.prod_append, map_mul, map_mul]; ring
      · intro G hG
        rcases List.mem_append.mp hG with h1 | h2
        · exact hL1prop G h1
        · exact hL2prop G h2

/-- Affine change of variables `(r, s) ↦ (α r + β, γ s)` on bivariate polynomials `R[r][s]`. -/
noncomputable def affineHomBiv {R : Type*} [CommRing R] (α β γ : R) : R[X][X] →+* R[X][X] :=
  Polynomial.eval₂RingHom
    (C.comp (Polynomial.eval₂RingHom C (C α * X + C β)))
    (C (C γ) * X)

lemma affineHomBiv_C {R : Type*} [CommRing R] (α β γ : R) (p : R[X]) :
    affineHomBiv α β γ (C p) = C (p.comp (C α * X + C β)) := by
  simp [affineHomBiv, Polynomial.comp]

lemma affineHomBiv_X {R : Type*} [CommRing R] (α β γ : R) :
    affineHomBiv α β γ X = C (C γ) * X := by
  simp [affineHomBiv]

lemma affineHomBiv_map_C {R : Type*} [CommRing R] (α β γ : R) (q : R[X]) :
    affineHomBiv α β γ (q.map C) = (q.comp (C γ * X)).map C := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => simp [Polynomial.map_add, map_add, add_comp, hf, hg]
  | monomial b c =>
    rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, affineHomBiv_C,
      affineHomBiv_X, Polynomial.C_comp, Polynomial.monomial_comp]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]

lemma affineHomBiv_comp {R : Type*} [CommRing R] (α1 β1 γ1 α2 β2 γ2 : R) (F : R[X][X]) :
    affineHomBiv α2 β2 γ2 (affineHomBiv α1 β1 γ1 F) =
      affineHomBiv (α1 * α2) (α1 * β2 + β1) (γ1 * γ2) F := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial b p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      affineHomBiv_C, affineHomBiv_C, affineHomBiv_C, affineHomBiv_X, affineHomBiv_X,
      map_mul, affineHomBiv_C, affineHomBiv_X, Polynomial.C_comp, Polynomial.comp_assoc]
    congr 1
    · congr 2
      simp only [add_comp, mul_comp, C_comp, X_comp, C_mul, C_add]; ring
    · congr 1
      simp only [C_mul]; ring

lemma affineHomBiv_id {R : Type*} [CommRing R] (F : R[X][X]) :
    affineHomBiv (1 : R) 0 1 F = F := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial b p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, affineHomBiv_C, affineHomBiv_X]
    simp [Polynomial.comp_X]

lemma tdeg_add_le {R : Type*} [CommRing R] (F G : R[X][X]) :
    tdeg (F + G) ≤ max (tdeg F) (tdeg G) := by
  rw [tdeg_le_iff]
  intro b a hne
  rw [coeff_add, coeff_add] at hne
  by_cases hF : (F.coeff b).coeff a = 0
  · rw [hF, zero_add] at hne
    exact (coeff_ne_zero_add_le_tdeg hne).trans (le_max_right _ _)
  · exact (coeff_ne_zero_add_le_tdeg hF).trans (le_max_left _ _)

lemma tdeg_sum_le {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X][X]) (d : ℕ)
    (h : ∀ i ∈ s, tdeg (f i) ≤ d) : tdeg (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tdeg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (tdeg_add_le _ _).trans (max_le (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi)))

lemma tdeg_mul_le {R : Type*} [CommRing R] (F G : R[X][X]) :
    tdeg (F * G) ≤ tdeg F + tdeg G := by
  unfold tdeg; rw [map_mul]; exact Polynomial.natDegree_mul_le

lemma tdeg_pow_le {R : Type*} [CommRing R] (F : R[X][X]) (n : ℕ) :
    tdeg (F ^ n) ≤ n * tdeg F := by
  induction n with
  | zero => simp [tdeg]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (tdeg_mul_le _ _).trans (Nat.add_le_add_right ih _)

lemma tdeg_affineHomBiv_le {R : Type*} [CommRing R] (α β γ : R) (F : R[X][X]) :
    tdeg (affineHomBiv α β γ F) ≤ tdeg F := by
  have hlin : tdeg (C (C α * X + C β)) ≤ 1 := by
    rw [tdeg_le_iff]; intro b a hne
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [coeff_C, ↓reduceIte, coeff_add, coeff_C_mul, coeff_X] at hne
      by_cases ha0 : a = 0; · omega
      by_cases ha1 : a = 1; · omega
      simp [ha0, Ne.symm ha1] at hne
    · simp [coeff_C, hb] at hne
  have hX : tdeg (C (C γ) * X) ≤ 1 := by
    rw [tdeg_le_iff]; intro b a hne
    simp only [coeff_C_mul, coeff_X] at hne
    by_cases hb1 : b = 1
    · subst hb1; simp only [↓reduceIte, coeff_one] at hne
      by_cases ha0 : a = 0; · omega
      simp [ha0] at hne
    · simp [Ne.symm hb1] at hne
  have hFsum : F = ∑ b ∈ F.support, ∑ a ∈ (F.coeff b).support,
      monomial b (monomial a ((F.coeff b).coeff a)) := by
    conv_lhs => rw [Polynomial.as_sum_support F]
    refine sum_congr rfl fun b _ => ?_
    rw [← map_sum]
    congr 1
    exact Polynomial.as_sum_support (F.coeff b)
  conv_lhs => rw [hFsum]
  rw [map_sum]
  refine tdeg_sum_le _ _ _ fun b hb => ?_
  rw [map_sum]
  refine tdeg_sum_le _ _ _ fun a ha => ?_
  have hne : (F.coeff b).coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
  have hle : a + b ≤ tdeg F := coeff_ne_zero_add_le_tdeg hne
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, affineHomBiv_C, affineHomBiv_X,
    Polynomial.monomial_comp, map_mul, map_pow]
  have hcc : tdeg (C (C ((F.coeff b).coeff a))) ≤ 0 := by
    rw [(tdeg_eq_zero_iff _).mpr ⟨_, rfl⟩]
  calc tdeg (C (C ((F.coeff b).coeff a)) * C (C α * X + C β) ^ a * (C (C γ) * X) ^ b)
      ≤ tdeg (C (C ((F.coeff b).coeff a)) * C (C α * X + C β) ^ a) + tdeg ((C (C γ) * X) ^ b) :=
        tdeg_mul_le _ _
    _ ≤ (tdeg (C (C ((F.coeff b).coeff a))) + tdeg (C (C α * X + C β) ^ a)) +
          tdeg ((C (C γ) * X) ^ b) :=
        Nat.add_le_add_right (tdeg_mul_le _ _) _
    _ ≤ (0 + a * 1) + b * 1 :=
        Nat.add_le_add (Nat.add_le_add hcc ((tdeg_pow_le _ a).trans (Nat.mul_le_mul_left a hlin)))
          ((tdeg_pow_le _ b).trans (Nat.mul_le_mul_left b hX))
    _ = a + b := by ring
    _ ≤ tdeg F := hle

/-- Invertible affine change of variables `(r, s) ↦ (α r + β, γ s)` on `K[r][s]` over a field `K`. -/
noncomputable def affineEquivBiv {K : Type*} [Field K] (α β γ : K) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    K[X][X] ≃+* K[X][X] where
  toFun := affineHomBiv α β γ
  invFun := affineHomBiv α⁻¹ (-β / α) γ⁻¹
  left_inv F := by
    rw [affineHomBiv_comp]
    have h1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
    have h2 : α * (-β / α) + β = 0 := by field_simp [hα]; ring
    have h3 : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ
    rw [h1, h2, h3, affineHomBiv_id]
  right_inv F := by
    rw [affineHomBiv_comp]
    have h1 : α⁻¹ * α = 1 := inv_mul_cancel₀ hα
    have h2 : α⁻¹ * β + -β / α = 0 := by field_simp [hα]; ring
    have h3 : γ⁻¹ * γ = 1 := inv_mul_cancel₀ hγ
    rw [h1, h2, h3, affineHomBiv_id]
  map_mul' := map_mul (affineHomBiv α β γ)
  map_add' := map_add (affineHomBiv α β γ)

lemma affineEquivBiv_tdeg {K : Type*} [Field K] (α β γ : K) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (F : K[X][X]) : tdeg (affineEquivBiv α β γ hα hγ F) = tdeg F := by
  refine le_antisymm (tdeg_affineHomBiv_le α β γ F) ?_
  have h := tdeg_affineHomBiv_le α⁻¹ (-β / α) γ⁻¹ (affineEquivBiv α β γ hα hγ F)
  have hinv : affineHomBiv α⁻¹ (-β / α) γ⁻¹ (affineEquivBiv α β γ hα hγ F) = F :=
    (affineEquivBiv α β γ hα hγ).left_inv F
  rwa [hinv] at h

lemma affineEquivBiv_irreducible_iff {K : Type*} [Field K] (α β γ : K) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (F : K[X][X]) : Irreducible (affineEquivBiv α β γ hα hγ F) ↔ Irreducible F :=
  MulEquiv.irreducible_iff (affineEquivBiv α β γ hα hγ).toMulEquiv

lemma Hlam_irreducible_rat {k : ℕ} (hk : 4 ≤ k) {lam : ℚ} (hlam0 : lam ≠ 0)
    (hlam_not : (lam : ℂ) ∉ critRatios k) :
    Irreducible (C (polyPk (R := ℚ) k) - C (C lam) * (polyPk (R := ℚ) k).map C) := by
  set H : ℚ[X][X] := C (polyPk (R := ℚ) k) - C (C lam) * (polyPk (R := ℚ) k).map C
  let ι : ℚ[X][X] →+* ℂ[X][X] := polyMapR (algebraMap ℚ ℂ)
  have hι_inj : Function.Injective ι :=
    Polynomial.map_injective _ (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)
  have htdeg_ι : ∀ P : ℚ[X][X], tdeg (ι P) = tdeg P := by
    intro P
    refine le_antisymm ?_ ?_
    · rw [tdeg_le_iff]; intro b a hne
      rw [polyMapR_coeff_coeff] at hne
      exact coeff_ne_zero_add_le_tdeg (fun h0 => hne (by rw [h0, map_zero]))
    · rw [tdeg_le_iff]; intro b a hne
      apply coeff_ne_zero_add_le_tdeg (F := ι P)
      rw [polyMapR_coeff_coeff]
      exact fun h0 => hne ((algebraMap ℚ ℂ).injective (by rw [h0, map_zero]))
  have hisUnit_ι : ∀ P : ℚ[X][X], IsUnit (ι P) ↔ IsUnit P := by
    intro P
    rw [isUnit_biv_iff, isUnit_biv_iff, htdeg_ι]
    constructor
    · rintro ⟨hne, ht⟩; exact ⟨fun h0 => hne (by rw [h0, map_zero]), ht⟩
    · rintro ⟨hne, ht⟩; exact ⟨fun h0 => hne (hι_inj (by rw [h0, map_zero])), ht⟩
  have hιH : ι H = C (polyPk (R := ℂ) k) - C (C (lam : ℂ)) * (polyPk (R := ℂ) k).map C := by
    have hPk_map : (polyPk (R := ℚ) k).map (algebraMap ℚ ℂ) = polyPk (R := ℂ) k := by
      simp [polyPk, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add]
    have hmapC : ((polyPk (R := ℚ) k).map C).map (Polynomial.mapRingHom (algebraMap ℚ ℂ)) =
        (polyPk (R := ℂ) k).map C := by
      rw [Polynomial.map_map, ← hPk_map, Polynomial.map_map]
      congr 1; ext x; simp
    change H.map (Polynomial.mapRingHom (algebraMap ℚ ℂ)) = _
    simp only [H, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.coe_mapRingHom, hPk_map, hmapC]
    rfl
  have hirrC : Irreducible (ι H) := by
    rw [hιH]
    exact Hlam_irreducible_complex hk (by exact_mod_cast hlam0) hlam_not
  refine ⟨fun hU => hirrC.not_isUnit ((hisUnit_ι H).mpr hU), fun A B hAB => ?_⟩
  have hιAB : ι H = ι A * ι B := by rw [hAB, map_mul]
  rcases hirrC.isUnit_or_isUnit hιAB with hA | hB
  · exact Or.inl ((hisUnit_ι A).mp hA)
  · exact Or.inr ((hisUnit_ι B).mp hB)

/-
## Section 6: Square-Box p-adic Determinant Method over Z / p^E Z
-/

/-- A polynomial `f ∈ ℤ[X]` is `p`-adically scaled if `p^d ∣ f.coeff d` for all `d`. -/
def IsPAdicScaled (p : ℕ) (f : ℤ[X]) : Prop :=
  ∀ d : ℕ, (p : ℤ) ^ d ∣ f.coeff d

lemma isPAdicScaled_C (p : ℕ) (a : ℤ) : IsPAdicScaled p (C a) := by
  intro d
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [coeff_C, if_neg hd]; exact dvd_zero _

lemma isPAdicScaled_linear (p : ℕ) (r0 : ℤ) : IsPAdicScaled p (C r0 + C (p : ℤ) * X) := by
  intro d
  rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rcases eq_or_ne d 1 with rfl | hd1
    · simp
    · simp [hd0, Ne.symm hd1]

lemma isPAdicScaled_add {p : ℕ} {f g : ℤ[X]} (hf : IsPAdicScaled p f) (hg : IsPAdicScaled p g) :
    IsPAdicScaled p (f + g) := fun d => by rw [coeff_add]; exact dvd_add (hf d) (hg d)

lemma isPAdicScaled_sub {p : ℕ} {f g : ℤ[X]} (hf : IsPAdicScaled p f) (hg : IsPAdicScaled p g) :
    IsPAdicScaled p (f - g) := fun d => by rw [coeff_sub]; exact dvd_sub (hf d) (hg d)

lemma isPAdicScaled_mul {p : ℕ} {f g : ℤ[X]} (hf : IsPAdicScaled p f) (hg : IsPAdicScaled p g) :
    IsPAdicScaled p (f * g) := by
  intro d
  rw [Polynomial.coeff_mul]
  refine Finset.dvd_sum fun ij hij => ?_
  have hsum : ij.1 + ij.2 = d := by simpa using hij
  rw [← hsum, pow_add]
  exact mul_dvd_mul (hf ij.1) (hg ij.2)

lemma isPAdicScaled_pow {p : ℕ} {f : ℤ[X]} (hf : IsPAdicScaled p f) (n : ℕ) :
    IsPAdicScaled p (f ^ n) := by
  induction n with
  | zero => simpa [pow_zero] using isPAdicScaled_C p 1
  | succ n ih => rw [pow_succ]; exact isPAdicScaled_mul ih hf

lemma isPAdicScaled_comp {p : ℕ} (q : ℤ[X]) {f : ℤ[X]} (hf : IsPAdicScaled p f) :
    IsPAdicScaled p (q.comp f) := by
  induction q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 => rw [add_comp]; exact isPAdicScaled_add h1 h2
  | monomial n a =>
    rw [Polynomial.monomial_comp]
    exact isPAdicScaled_mul (isPAdicScaled_C p a) (isPAdicScaled_pow hf n)

/-- Substitution of univariate polynomials `(f(u), g(u))` into a bivariate polynomial `G(r, s)`. -/
noncomputable def substBiv (G : ℤ[X][X]) (f g : ℤ[X]) : ℤ[X] :=
  G.eval₂ (Polynomial.eval₂RingHom C f) g

lemma substBiv_eq_map_eval (G : ℤ[X][X]) (f g : ℤ[X]) :
    substBiv G f g = (G.map (Polynomial.eval₂RingHom C f)).eval g := by
  induction G using Polynomial.induction_on' with
  | add G1 G2 h1 h2 =>
    rw [substBiv, Polynomial.eval₂_add, Polynomial.map_add, eval_add]
    exact congrArg₂ (· + ·) h1 h2
  | monomial b q =>
    simp [substBiv, Polynomial.eval₂_monomial, Polynomial.map_monomial, eval_monomial]

lemma substBiv_eval (G : ℤ[X][X]) (f g : ℤ[X]) (u : ℤ) :
    (substBiv G f g).eval u = eval2D (f.eval u) (g.eval u) G := by
  induction G using Polynomial.induction_on' with
  | add G1 G2 h1 h2 =>
    rw [substBiv, Polynomial.eval₂_add, eval_add, map_add]
    exact congrArg₂ (· + ·) h1 h2
  | monomial b q =>
    simp only [substBiv, Polynomial.eval₂_monomial, Polynomial.coe_eval₂RingHom, eval_mul, eval_pow,
      eval2D, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
      Polynomial.map_monomial, eval_monomial]
    congr 1
    change (q.comp f).eval u = q.eval (f.eval u)
    exact Polynomial.eval_comp

lemma isPAdicScaled_substBiv {p : ℕ} (G : ℤ[X][X]) {f g : ℤ[X]}
    (hf : IsPAdicScaled p f) (hg : IsPAdicScaled p g) :
    IsPAdicScaled p (substBiv G f g) := by
  induction G using Polynomial.induction_on' with
  | add G1 G2 h1 h2 =>
    rw [substBiv, Polynomial.eval₂_add]
    exact isPAdicScaled_add h1 h2
  | monomial b q =>
    rw [substBiv, Polynomial.eval₂_monomial]
    exact isPAdicScaled_mul (isPAdicScaled_comp q hf) (isPAdicScaled_pow hg b)

lemma substBiv_map_zmod {p : ℕ} (G : ℤ[X][X]) {f g : ℤ[X]} {r0 s0 : ℤ}
    (hf : f.map (Int.castRingHom (ZMod p)) = C (r0 : ZMod p))
    (hg : g.map (Int.castRingHom (ZMod p)) = C (s0 : ZMod p)) :
    (substBiv G f g).map (Int.castRingHom (ZMod p)) = C ((eval2D r0 s0 G : ℤ) : ZMod p) := by
  let φ := Int.castRingHom (ZMod p)
  have hcomp : ∀ q : ℤ[X], (q.comp f).map φ = C (φ (q.eval r0)) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q1 q2 h1 h2 => simp [add_comp, Polynomial.map_add, eval_add, map_add, h1, h2]
    | monomial n a =>
      rw [Polynomial.monomial_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, hf,
        show (r0 : ZMod p) = φ r0 from rfl, eval_monomial, ← C_pow, ← C_mul, ← map_pow, ← map_mul]
  induction G using Polynomial.induction_on' with
  | add G1 G2 h1 h2 =>
    rw [substBiv, Polynomial.eval₂_add, Polynomial.map_add, map_add, Int.cast_add, C_add]
    exact congrArg₂ (· + ·) h1 h2
  | monomial b q =>
    rw [substBiv, Polynomial.eval₂_monomial, Polynomial.map_mul, Polynomial.map_pow, hg]
    change (q.comp f).map φ * C (s0 : ZMod p) ^ b = _
    rw [hcomp q, ← C_pow, ← C_mul]
    simp [eval2D, φ]

lemma dvd_poly_coeff_iff_C_dvd (m : ℤ) (P : ℤ[X]) :
    (∀ d : ℕ, m ∣ P.coeff d) ↔ C m ∣ P := by
  constructor
  · intro h
    refine ⟨∑ d ∈ P.support, monomial d (P.coeff d / m), ?_⟩
    ext d
    simp only [coeff_C_mul, Polynomial.finsetSum_coeff, coeff_monomial]
    by_cases hd : d ∈ P.support
    · rw [Finset.sum_eq_single d]
      · simp only [↓reduceIte]; exact (Int.mul_ediv_cancel' (h d)).symm
      · intro j _ hjd; simp [hjd]
      · intro hd'; exact absurd hd hd'
    · rw [Finset.sum_eq_zero fun j hj => if_neg (fun hje : j = d => hd (hje ▸ hj)), mul_zero]
      exact Polynomial.notMem_support_iff.mp hd
  · rintro ⟨Q, rfl⟩ d
    rw [coeff_C_mul]; exact dvd_mul_right m _

lemma poly_taylor_two {R : Type*} [CommRing R] (P : R[X]) (y δ : R) :
    ∃ Q : R, P.eval (y + δ) = P.eval y + δ * P.derivative.eval y + δ ^ 2 * Q := by
  have hpow : ∀ n : ℕ, ∃ Q : R,
      (y + δ) ^ n = y ^ n + δ * ((n : R) * y ^ (n - 1)) + δ ^ 2 * Q := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨Q, hQ⟩ := ih
      cases n with
      | zero => exact ⟨0, by simp⟩
      | succ m =>
        refine ⟨((m + 1 : ℕ) : R) * y ^ m + (y + δ) * Q, ?_⟩
        rw [pow_succ', hQ]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
  induction P using Polynomial.induction_on' with
  | add P1 P2 h1 h2 =>
    obtain ⟨Q1, hQ1⟩ := h1
    obtain ⟨Q2, hQ2⟩ := h2
    refine ⟨Q1 + Q2, ?_⟩
    rw [eval_add, eval_add, derivative_add, eval_add, hQ1, hQ2]; ring
  | monomial n a =>
    obtain ⟨Q, hQ⟩ := hpow n
    refine ⟨a * Q, ?_⟩
    rw [eval_monomial, eval_monomial, derivative_monomial, eval_monomial, hQ]
    ring

/-- Polynomial Hensel lifting to modulus `p^n`: constructs a `p`-adically scaled polynomial `φ`
parametrizing every solution `(r0 + p u, s)` with `s ≡ s0 (mod p)` uniquely modulo `p^n`. -/
lemma hensel_lift_poly {p : ℕ} (hp : p.Prime) (G : ℤ[X][X]) (r0 s0 : ℤ)
    (hG0 : (p : ℤ) ∣ eval2D r0 s0 G) (hD0 : ¬ (p : ℤ) ∣ eval2D r0 s0 G.derivative)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ φ : ℤ[X], IsPAdicScaled p φ ∧
      (∀ u : ℤ, (p : ℤ) ∣ φ.eval u - s0) ∧
      (∀ u s : ℤ, (p : ℤ) ∣ s - s0 → eval2D (r0 + (p : ℤ) * u) s G = 0 →
        (p : ℤ) ^ n ∣ s - φ.eval u) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Inverse of G_s(r0, s0) mod p
  have hD0_zmod : ((eval2D r0 s0 G.derivative : ℤ) : ZMod p) ≠ 0 := by
    intro h0; exact hD0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  let inv : ℤ := ((((eval2D r0 s0 G.derivative : ℤ) : ZMod p)⁻¹).val : ℤ)
  have hinv : (p : ℤ) ∣ inv * eval2D r0 s0 G.derivative - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [inv]
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hD0_zmod, sub_self]
  -- Construct φ_n by induction on n ≥ 1
  have hlift : ∀ m : ℕ, 1 ≤ m →
      ∃ φ : ℤ[X], IsPAdicScaled p φ ∧
        (∀ d : ℕ, (p : ℤ) ∣ (φ - C s0).coeff d) ∧
        (∀ d : ℕ, (p : ℤ) ^ m ∣ (substBiv G (C r0 + C (p : ℤ) * X) φ).coeff d) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · refine ⟨C s0, isPAdicScaled_C p s0, fun d => by simp, fun d => ?_⟩
        rw [pow_one]
        rcases eq_or_ne d 0 with rfl | hd
        · have h0 : (substBiv G (C r0 + C (p : ℤ) * X) (C s0)).coeff 0 = eval2D r0 s0 G := by
            rw [Polynomial.coeff_zero_eq_eval_zero, substBiv_eval]
            simp
          rw [h0]; exact hG0
        · have hsc := isPAdicScaled_substBiv G (isPAdicScaled_linear p r0) (isPAdicScaled_C p s0) d
          exact dvd_trans (dvd_pow_self (p : ℤ) hd) hsc
      · obtain ⟨φ, hφ_sc, hφ_mod, hφ_van⟩ := ih (by omega)
        set f : ℤ[X] := C r0 + C (p : ℤ) * X
        set H : ℤ[X] := substBiv G f φ
        set φ' : ℤ[X] := φ - C inv * H
        have hH_sc : IsPAdicScaled p H := isPAdicScaled_substBiv G (isPAdicScaled_linear p r0) hφ_sc
        have hφ'_sc : IsPAdicScaled p φ' :=
          isPAdicScaled_sub hφ_sc (isPAdicScaled_mul (isPAdicScaled_C p inv) hH_sc)
        have hφ'_mod : ∀ d : ℕ, (p : ℤ) ∣ (φ' - C s0).coeff d := by
          intro d
          have hsub : φ' - C s0 = (φ - C s0) - C inv * H := by simp only [φ']; ring
          rw [hsub, coeff_sub, coeff_C_mul]
          exact dvd_sub (hφ_mod d) (dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self (p : ℤ) hm0) (hφ_van d)) _)
        have hf_zmod : f.map (Int.castRingHom (ZMod p)) = C (r0 : ZMod p) := by
          simp [f, Polynomial.map_add, Polynomial.map_mul]
        have hφ_zmod : φ.map (Int.castRingHom (ZMod p)) = C (s0 : ZMod p) := by
          ext d
          have hd : (p : ℤ) ∣ (φ - C s0).coeff d := hφ_mod d
          have hz : (((φ - C s0).coeff d : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
          rw [coeff_sub] at hz
          simp only [Polynomial.coeff_map, Int.coe_castRingHom]
          have hsub : ((φ.coeff d : ℤ) : ZMod p) = (((C s0).coeff d : ℤ) : ZMod p) :=
            sub_eq_zero.mp (by simpa using hz)
          rw [hsub]
          by_cases hd0 : d = 0
          · subst hd0; simp
          · rw [coeff_C, if_neg hd0, coeff_C, if_neg hd0, Int.cast_zero]
        have hH_dvd : C ((p : ℤ) ^ m) ∣ H := (dvd_poly_coeff_iff_C_dvd _ _).mp hφ_van
        obtain ⟨H1, hH1⟩ := hH_dvd
        -- Taylor expand G(f, φ') = G(f, φ + (-(C inv * H)))
        let ψ : ℤ[X] →+* ℤ[X] := Polynomial.eval₂RingHom C f
        obtain ⟨Q, hQ⟩ := poly_taylor_two (G.map ψ) φ (-(C inv * H))
        have hsubst_φ' : substBiv G f φ' =
            H * (1 - C inv * substBiv G.derivative f φ) + (C inv) ^ 2 * H ^ 2 * Q := by
          have h1 : substBiv G f φ' = (G.map ψ).eval (φ + -(C inv * H)) := by
            rw [substBiv_eq_map_eval]; simp [φ', sub_eq_add_neg, ψ]
          have h2 : (G.map ψ).eval φ = H := (substBiv_eq_map_eval G f φ).symm
          have h3 : (G.map ψ).derivative.eval φ = substBiv G.derivative f φ := by
            rw [Polynomial.derivative_map, ← substBiv_eq_map_eval]
          rw [h1, hQ, h2, h3]; ring
        have hfactor_dvd : C (p : ℤ) ∣ (1 - C inv * substBiv G.derivative f φ) := by
          rw [← dvd_poly_coeff_iff_C_dvd]
          intro d
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hmap : (1 - C inv * substBiv G.derivative f φ).map (Int.castRingHom (ZMod p)) = 0 := by
            rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
              substBiv_map_zmod G.derivative hf_zmod hφ_zmod, ← C_1, ← C_mul, ← C_sub]
            have h0 : ((1 - inv * eval2D r0 s0 G.derivative : ℤ) : ZMod p) = 0 := by
              rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
              simpa using dvd_neg.mpr hinv
            have h0' : (1 : ZMod p) - (inv : ZMod p) * ((eval2D r0 s0 G.derivative : ℤ) : ZMod p) = 0 := by
              simpa using h0
            rw [show (Int.castRingHom (ZMod p)) inv = (inv : ZMod p) from rfl, h0', C_0]
          have hd := congr_arg (fun P => P.coeff d) hmap
          rw [Polynomial.coeff_map, coeff_zero] at hd
          exact hd
        obtain ⟨K1, hK1⟩ := hfactor_dvd
        have hH'_dvd : C ((p : ℤ) ^ (m + 1)) ∣ substBiv G f φ' := by
          rw [hsubst_φ', hH1, hK1]
          have hpow1 : C ((p : ℤ) ^ m) * C (p : ℤ) = C ((p : ℤ) ^ (m + 1)) := by
            rw [← C_mul, pow_succ]
          have hpow2 : (C ((p : ℤ) ^ m)) ^ 2 = C ((p : ℤ) ^ (m + 1)) * C ((p : ℤ) ^ (m - 1)) := by
            rw [← C_pow, ← C_mul, ← pow_mul, ← pow_add]; congr 2; omega
          refine ⟨H1 * K1 + C inv ^ 2 * C ((p : ℤ) ^ (m - 1)) * H1 ^ 2 * Q, ?_⟩
          calc C ((p : ℤ) ^ m) * H1 * (C (p : ℤ) * K1) + C inv ^ 2 * (C ((p : ℤ) ^ m) * H1) ^ 2 * Q
              = (C ((p : ℤ) ^ m) * C (p : ℤ)) * (H1 * K1) +
                  C inv ^ 2 * (C ((p : ℤ) ^ m)) ^ 2 * H1 ^ 2 * Q := by ring
            _ = C ((p : ℤ) ^ (m + 1)) * (H1 * K1) +
                  C inv ^ 2 * (C ((p : ℤ) ^ (m + 1)) * C ((p : ℤ) ^ (m - 1))) * H1 ^ 2 * Q := by
                rw [hpow1, hpow2]
            _ = C ((p : ℤ) ^ (m + 1)) * (H1 * K1 + C inv ^ 2 * C ((p : ℤ) ^ (m - 1)) * H1 ^ 2 * Q) := by
                ring
        exact ⟨φ', hφ'_sc, hφ'_mod, (dvd_poly_coeff_iff_C_dvd _ _).mpr hH'_dvd⟩
  obtain ⟨φ, hφ_sc, hφ_mod, hφ_van⟩ := hlift n hn
  have hφ_eval_mod : ∀ u : ℤ, (p : ℤ) ∣ φ.eval u - s0 := by
    intro u
    obtain ⟨R, hR⟩ := (dvd_poly_coeff_iff_C_dvd _ _).mp hφ_mod
    have h1 := congr_arg (Polynomial.eval u) hR
    simp only [eval_sub, eval_C, eval_mul] at h1
    exact ⟨R.eval u, h1⟩
  have hH_eval_dvd : ∀ u : ℤ, (p : ℤ) ^ n ∣ eval2D (r0 + (p : ℤ) * u) (φ.eval u) G := by
    intro u
    obtain ⟨R, hR⟩ := (dvd_poly_coeff_iff_C_dvd _ _).mp hφ_van
    have h1 := congr_arg (Polynomial.eval u) hR
    rw [substBiv_eval, eval_mul, eval_C] at h1
    have hf : (C r0 + C (p : ℤ) * X).eval u = r0 + (p : ℤ) * u := by simp
    rw [hf] at h1
    exact ⟨R.eval u, h1⟩
  refine ⟨φ, hφ_sc, hφ_eval_mod, fun u s hs hG => ?_⟩
  -- Uniqueness modulo p^j for 1 ≤ j ≤ n by induction on j
  have huniq : ∀ j : ℕ, 1 ≤ j → j ≤ n → (p : ℤ) ^ j ∣ s - φ.eval u := by
    intro j hj1 hjn
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [pow_one]
        have : s - φ.eval u = (s - s0) - (φ.eval u - s0) := by ring
        rw [this]; exact dvd_sub hs (hφ_eval_mod u)
      · have hprev : (p : ℤ) ^ j ∣ s - φ.eval u := ih (by omega) (by omega)
        obtain ⟨t, ht⟩ := hprev
        set δ : ℤ := s - φ.eval u
        have hδ2 : (p : ℤ) ^ (j + 1) ∣ δ ^ 2 := by
          have : δ ^ 2 = (p : ℤ) ^ (j + 1) * ((p : ℤ) ^ (j - 1) * t ^ 2) := by
            rw [ht]; rw [mul_pow, ← pow_mul]
            have hpow : (p : ℤ) ^ (j * 2) = (p : ℤ) ^ (j + 1) * (p : ℤ) ^ (j - 1) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]; ring
          exact ⟨_, this⟩
        obtain ⟨Q, hQ⟩ := poly_taylor_two (G.map (Polynomial.evalRingHom (r0 + (p : ℤ) * u))) (φ.eval u) δ
        have hGs : (G.map (Polynomial.evalRingHom (r0 + (p : ℤ) * u))).eval (φ.eval u + δ) = 0 := by
          have : φ.eval u + δ = s := by simp only [δ]; ring
          rw [this]; exact hG
        have hGφ : (G.map (Polynomial.evalRingHom (r0 + (p : ℤ) * u))).eval (φ.eval u) =
            eval2D (r0 + (p : ℤ) * u) (φ.eval u) G := rfl
        have hGD : (G.map (Polynomial.evalRingHom (r0 + (p : ℤ) * u))).derivative.eval (φ.eval u) =
            eval2D (r0 + (p : ℤ) * u) (φ.eval u) G.derivative := by
          rw [Polynomial.derivative_map]; rfl
        rw [hGs, hGφ, hGD] at hQ
        have hdvd_prod : (p : ℤ) ^ (j + 1) ∣ δ * eval2D (r0 + (p : ℤ) * u) (φ.eval u) G.derivative := by
          have heq : δ * eval2D (r0 + (p : ℤ) * u) (φ.eval u) G.derivative =
              -(eval2D (r0 + (p : ℤ) * u) (φ.eval u) G) - δ ^ 2 * Q := by linear_combination -hQ
          rw [heq]
          exact dvd_sub (dvd_neg.mpr (dvd_trans (pow_dvd_pow (p : ℤ) hjn) (hH_eval_dvd u)))
            (dvd_mul_of_dvd_left hδ2 Q)
        have hdvd_tD : (p : ℤ) ∣ t * eval2D (r0 + (p : ℤ) * u) (φ.eval u) G.derivative := by
          rw [ht, pow_succ] at hdvd_prod
          obtain ⟨w, hw⟩ := hdvd_prod
          refine ⟨w, mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.mpr hp.ne_zero)) ?_⟩
          linear_combination hw
        have hD_ndvd : ¬ (p : ℤ) ∣ eval2D (r0 + (p : ℤ) * u) (φ.eval u) G.derivative := by
          intro hdiv
          apply hD0
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have h1 : ((eval2D (r0 + (p : ℤ) * u) (φ.eval u) G.derivative : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
          have heq_z : ∀ P : ℤ[X][X],
              ((eval2D (r0 + (p : ℤ) * u) (φ.eval u) P : ℤ) : ZMod p) =
                ((eval2D r0 s0 P : ℤ) : ZMod p) := by
            intro P
            have hr : ((r0 + (p : ℤ) * u : ℤ) : ZMod p) = (r0 : ZMod p) := by simp
            have hs' : ((φ.eval u : ℤ) : ZMod p) = (s0 : ZMod p) := by
              have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hφ_eval_mod u)
              exact sub_eq_zero.mp (by simpa using h0)
            induction P using Polynomial.induction_on' with
            | add P1 P2 h1' h2' => simp [map_add, h1', h2']
            | monomial b q =>
              simp only [eval2D, RingHom.comp_apply, Polynomial.coe_mapRingHom,
                Polynomial.coe_evalRingHom, Polynomial.map_monomial, eval_monomial,
                Int.cast_mul, Int.cast_pow, hs']
              congr 1
              have hq : ∀ q' : ℤ[X], ((q'.eval (r0 + (p : ℤ) * u) : ℤ) : ZMod p) =
                  ((q'.eval r0 : ℤ) : ZMod p) := by
                intro q'
                induction q' using Polynomial.induction_on' with
                | add q1 q2 hq1 hq2 => simp [eval_add, hq1, hq2]
                | monomial a c => simp [eval_monomial, hr]
              exact hq q
          rw [← heq_z G.derivative]; exact h1
        have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
        have hpt : (p : ℤ) ∣ t := (hp_int.dvd_or_dvd hdvd_tD).resolve_right hD_ndvd
        obtain ⟨t', rfl⟩ := hpt
        exact ⟨t', by rw [ht, pow_succ]; ring⟩
  exact huniq n hn le_rfl

lemma sum_injective_fin_ge {M E : ℕ} (f : Fin M → Fin E) (hf : Function.Injective f) :
    M * (M - 1) / 2 ≤ ∑ i : Fin M, (f i).val := by
  have hfinset : ∀ n : ℕ, ∀ T : Finset ℕ, T.card = n → n * (n - 1) ≤ 2 * ∑ x ∈ T, x := by
    intro n
    induction n with
    | zero => intro T _; simp
    | succ n ih =>
      intro T hT
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.max' hne
      have hm_mem : m ∈ T := Finset.max'_mem T hne
      have hsub : T ⊆ range (m + 1) := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T x hx))
      have hm_ge : n ≤ m := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, hT] at hle; omega
      have herase_card : (T.erase m).card = n := by rw [Finset.card_erase_of_mem hm_mem, hT]; omega
      have hsum : ∑ x ∈ T, x = m + ∑ x ∈ T.erase m, x := (Finset.add_sum_erase T id hm_mem).symm
      have hih := ih (T.erase m) herase_card
      rw [hsum]
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel] at hih ⊢
        have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        omega
  let T : Finset ℕ := Finset.univ.image (fun i : Fin M => (f i).val)
  have hinj : Function.Injective (fun i : Fin M => (f i).val) := Fin.val_injective.comp hf
  have hTcard : T.card = M := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hTsum : ∑ x ∈ T, x = ∑ i : Fin M, (f i).val :=
    Finset.sum_image (fun i _ j _ h => hinj h)
  have h2 := hfinset M T hTcard
  rw [hTsum] at h2
  omega

/-- Key `p`-adic determinant divisibility: the `M × M` monomial evaluation determinant on `M`
solutions in a single smooth residue class `(r0, s0) mod p` is divisible by `p^(M(M-1)/2)`. -/
lemma det_dvd_pow_choose_two {p : ℕ} (hp : p.Prime) (M : ℕ) (G : ℤ[X][X]) (r0 s0 : ℤ)
    (hG0 : (p : ℤ) ∣ eval2D r0 s0 G) (hD0 : ¬ (p : ℤ) ∣ eval2D r0 s0 G.derivative)
    (u s : Fin M → ℤ) (a b : Fin M → ℕ)
    (hs_mod : ∀ i : Fin M, (p : ℤ) ∣ s i - s0)
    (hsol : ∀ i : Fin M, eval2D (r0 + (p : ℤ) * u i) (s i) G = 0) :
    ((p : ℤ) ^ (M * (M - 1) / 2)) ∣
      (Matrix.of fun i j : Fin M => (r0 + (p : ℤ) * u i) ^ a j * (s i) ^ b j).det := by
  by_cases hM : M ≤ 1
  · have hE0 : M * (M - 1) / 2 = 0 := by
      interval_cases M <;> norm_num
    rw [hE0, pow_zero]; exact one_dvd _
  set E : ℕ := M * (M - 1) / 2
  have hE1 : 1 ≤ E := by
    have : 2 ≤ M * (M - 1) := by
      have h1 : 2 ≤ M := by omega
      have h2 : 1 ≤ M - 1 := by omega
      nlinarith
    omega
  obtain ⟨φ, hφ_sc, _, hφ_uniq⟩ := hensel_lift_poly hp G r0 s0 hG0 hD0 E hE1
  let R := ZMod (p ^ E)
  rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; rfl]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let A : Matrix (Fin M) (Fin M) ℤ :=
    Matrix.of fun i j => (r0 + (p : ℤ) * u i) ^ a j * (s i) ^ b j
  change ((Int.castRingHom R) A.det) = 0
  rw [RingHom.map_det]
  -- Write P_j(u) = (r0 + p u)^(a j) * φ(u)^(b j), which is p-adically scaled
  let P : Fin M → ℤ[X] := fun j => (C r0 + C (p : ℤ) * X) ^ a j * φ ^ b j
  have hP_sc : ∀ j : Fin M, IsPAdicScaled p (P j) := fun j =>
    isPAdicScaled_mul (isPAdicScaled_pow (isPAdicScaled_linear p r0) (a j))
      (isPAdicScaled_pow hφ_sc (b j))
  let c : Fin E → Fin M → ℤ := fun d j => Classical.choose (hP_sc j d.val)
  have hc_spec : ∀ (d : Fin E) (j : Fin M), (P j).coeff d.val = (p : ℤ) ^ d.val * c d j :=
    fun d j => Classical.choose_spec (hP_sc j d.val)
  let V : Matrix (Fin M) (Fin E) R := Matrix.of fun i d => (p : R) ^ d.val * (u i : R) ^ d.val
  let Cmat : Matrix (Fin E) (Fin M) R := Matrix.of fun d j => (c d j : R)
  have hfac : (Int.castRingHom R).mapMatrix A = V * Cmat := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, A, Matrix.of_apply,
      Matrix.mul_apply, V, Cmat]
    have hs_eq : (s i : R) = ((φ.eval (u i) : ℤ) : R) := by
      have hd := hφ_uniq (u i) (s i) (hs_mod i) (hsol i)
      rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; rfl] at hd
      exact sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)
    have hA_eq : (((r0 + (p : ℤ) * u i) ^ a j * (s i) ^ b j : ℤ) : R) =
        (((P j).eval (u i) : ℤ) : R) := by
      have hPeval : (P j).eval (u i) = (r0 + (p : ℤ) * u i) ^ a j * (φ.eval (u i)) ^ b j := by
        simp [P]
      dsimp only [R]
      rw [hPeval]; push_cast; rw [hs_eq]
    rw [hA_eq]
    set N := max ((P j).natDegree + 1) E
    have hsum_P : (P j).eval (u i) = ∑ d ∈ range N, (P j).coeff d * (u i) ^ d :=
      Polynomial.eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) (u i)
    rw [hsum_P, Int.cast_sum]
    have hsplit : ∑ d ∈ range N, (((P j).coeff d * (u i) ^ d : ℤ) : R) =
        ∑ d ∈ range E, (((P j).coeff d * (u i) ^ d : ℤ) : R) := by
      refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_).symm
      intro d _ hdE
      rw [mem_range] at hdE
      have hdvdE : ((p ^ E : ℕ) : ℤ) ∣ (P j).coeff d := by
        rw [show ((p ^ E : ℕ) : ℤ) = (p : ℤ) ^ E by push_cast; rfl]
        exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) (hP_sc j d)
      have h0 : (((P j).coeff d : ℤ) : R) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdE
      rw [Int.cast_mul, h0, zero_mul]
    rw [hsplit, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun d _ => ?_
    rw [hc_spec d j]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]; ring
  rw [hfac, ← Matrix.det_transpose, Matrix.det_apply]
  -- Expand det((V * Cmat).transpose) as a sum over f : Fin M → Fin E
  have hexp : ∑ σ : Equiv.Perm (Fin M),
      Equiv.Perm.sign σ • ∏ i : Fin M, (V * Cmat).transpose (σ i) i =
      ∑ f : Fin M → Fin E, (∏ i : Fin M, V i (f i)) *
        (Matrix.of fun i j : Fin M => Cmat (f i) j).det := by
    have h1 : ∀ σ : Equiv.Perm (Fin M),
        ∏ i : Fin M, (V * Cmat).transpose (σ i) i =
          ∑ f : Fin M → Fin E, (∏ i : Fin M, V i (f i)) * (∏ i : Fin M, Cmat (f i) (σ i)) := by
      intro σ
      simp only [Matrix.transpose_apply, Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [h1, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    ring
  rw [hexp]
  refine Finset.sum_eq_zero fun f _ => ?_
  by_cases hinj : Function.Injective f
  · have hge : E ≤ ∑ i : Fin M, (f i).val := sum_injective_fin_ge f hinj
    have hVprod : ∏ i : Fin M, V i (f i) = 0 := by
      simp only [V, Matrix.of_apply]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hpE : (p : R) ^ E = 0 := by
        have h0 : ((p ^ E : ℕ) : R) = 0 := ZMod.natCast_self (p ^ E)
        rwa [Nat.cast_pow] at h0
      have hpow0 : (p : R) ^ (∑ i : Fin M, (f i).val) = 0 := by
        rw [show ∑ i : Fin M, (f i).val = E + (∑ i : Fin M, (f i).val - E) by omega,
          pow_add, hpE, zero_mul]
      rw [hpow0, zero_mul]
    rw [hVprod, zero_mul]
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i1, i2, hfeq, hne⟩ := hinj
    have hdet0 : (Matrix.of fun i j : Fin M => Cmat (f i) j).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun j => by simp [hfeq])
    rw [hdet0, mul_zero]

lemma det_abs_le_factorial_pow (M : ℕ) {B : ℤ} (hB : 0 ≤ B)
    (x y : Fin M → ℤ) (hxy : ∀ i : Fin M, |x i| ≤ B ∧ |y i| ≤ B) (a b : Fin M → ℕ) :
    |(Matrix.of fun i j : Fin M => (x i) ^ a j * (y i) ^ b j).det| ≤
      (M.factorial : ℤ) * B ^ (∑ j : Fin M, (a j + b j)) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin M),
          Equiv.Perm.sign σ • ∏ j : Fin M, (x (σ j)) ^ a j * (y (σ j)) ^ b j|
      ≤ ∑ σ : Equiv.Perm (Fin M),
          |Equiv.Perm.sign σ • ∏ j : Fin M, (x (σ j)) ^ a j * (y (σ j)) ^ b j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin M), B ^ (∑ j : Fin M, (a j + b j)) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have habs_sign : |Equiv.Perm.sign σ • ∏ j : Fin M, (x (σ j)) ^ a j * (y (σ j)) ^ b j| =
            |∏ j : Fin M, (x (σ j)) ^ a j * (y (σ j)) ^ b j| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [habs_sign, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ => ?_
        rw [abs_mul, abs_pow, abs_pow, pow_add]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hxy (σ j)).1 _)
          (pow_le_pow_left₀ (abs_nonneg _) (hxy (σ j)).2 _)
          (pow_nonneg (abs_nonneg _) _) (pow_nonneg hB _)
    _ = (M.factorial : ℤ) * B ^ (∑ j : Fin M, (a j + b j)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- If every `M × M` minor of an `S × M` matrix over `ℚ` has determinant `0`, there exists
a nonzero column-combination `c : Fin M → ℚ` vanishing on every row `s ∈ S`. -/
lemma exists_nonzero_kernel_of_all_det_zero {α : Type*} [DecidableEq α]
    (S : Finset α) (M : ℕ) (_hM : 1 ≤ M) (ev : α → Fin M → ℚ)
    (hdet : ∀ x : Fin M → S, (Matrix.of fun i j : Fin M => ev (x i).val j).det = 0) :
    ∃ c : Fin M → ℚ, c ≠ 0 ∧ ∀ s ∈ S, ∑ j : Fin M, c j * ev s j = 0 := by
  let v : S → (Fin M → ℚ) := fun s j => ev s.val j
  let W : Submodule ℚ (Fin M → ℚ) := Submodule.span ℚ (Set.range v)
  have hfin_lt : Module.finrank ℚ W < M := by
    by_contra hge
    have hle_top : Module.finrank ℚ W ≤ Module.finrank ℚ (Fin M → ℚ) := Submodule.finrank_le W
    have hM_eq : Module.finrank ℚ (Fin M → ℚ) = M := Module.finrank_fin_fun ℚ
    have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℚ (Set.range v)
    have ht_fin : t.Finite := (Set.finite_range v).subset ht_sub
    let _ : Fintype t := ht_fin.fintype
    have hspan_top : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : t → Fin M → ℚ)) := by
      rw [Subtype.range_coe, ht_span, ← hW_top]
    let b : Module.Basis t ℚ (Fin M → ℚ) := Module.Basis.mk ht_li hspan_top
    have hcard_t : Fintype.card t = M := by
      rw [← Module.finrank_eq_card_basis b, hM_eq]
    let e : Fin M ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
    let x : Fin M → S := fun i => Classical.choose (ht_sub (e i).property)
    have hx_spec : ∀ i : Fin M, v (x i) = (e i).val :=
      fun i => Classical.choose_spec (ht_sub (e i).property)
    have hli_x : LinearIndependent ℚ (fun i : Fin M => v (x i)) := by
      have h1 : (fun i : Fin M => v (x i)) = ((↑) : t → Fin M → ℚ) ∘ e := funext hx_spec
      rw [h1]
      exact ht_li.comp e e.injective
    let B : Matrix (Fin M) (Fin M) ℚ := Matrix.of fun i j => ev (x i).val j
    have hinj_BT : Function.Injective B.transpose.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      ext i
      refine Fintype.linearIndependent_iff.mp hli_x c ?_ i
      ext j
      have hj := congr_fun hc j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        B, Matrix.of_apply, Pi.zero_apply] at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, mul_comm] using hj
    have hsurj_BT : Function.Surjective B.transpose.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj_BT
    let C : Matrix (Fin M) (Fin M) ℚ :=
      Matrix.of fun i k => Classical.choose (hsurj_BT (Pi.single k 1)) i
    have hBC : B.transpose * C = 1 := by
      ext j k
      have hk := congr_fun (Classical.choose_spec (hsurj_BT (Pi.single k 1))) j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hk
      simp only [Matrix.mul_apply, Matrix.one_apply, C, Matrix.of_apply]
      simpa [Pi.single_apply, eq_comm] using hk
    have hdet_ne : B.det ≠ 0 := by
      intro h0
      have h1 := congr_arg Matrix.det hBC
      rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    exact hdet_ne (hdet x)
  let bW := Module.finBasis ℚ W
  let Φ : (Fin M → ℚ) →ₗ[ℚ] (Fin (Module.finrank ℚ W) → ℚ) :=
    { toFun := fun c i => ∑ j : Fin M, c j * (bW i : Fin M → ℚ) j
      map_add' := fun c1 c2 => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext i; simp [Finset.mul_sum, mul_assoc] }
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange_le : Module.finrank ℚ (LinearMap.range Φ) ≤ Module.finrank ℚ W := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    rwa [Module.finrank_fin_fun] at this
  have hM_eq : Module.finrank ℚ (Fin M → ℚ) = M := Module.finrank_fin_fun ℚ
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker Φ) := by omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun h0 => by
    rw [h0, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨c, hc_ne, fun s hs => ?_⟩
  have hw_mem : v ⟨s, hs⟩ ∈ W := Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
  let w : W := ⟨v ⟨s, hs⟩, hw_mem⟩
  have hcomb : w = ∑ i : Fin (Module.finrank ℚ W), bW.repr w i • bW i := (bW.sum_repr w).symm
  have hval : ∀ j : Fin M, ev s j = ∑ i : Fin (Module.finrank ℚ W), bW.repr w i * (bW i : Fin M → ℚ) j := by
    intro j
    have h1 := congr_fun (congr_arg Subtype.val hcomb) j
    simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] using h1
  simp_rw [hval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : ∑ j : Fin M, c j * (bW i : Fin M → ℚ) j = 0 := congr_fun hc_mem i
  calc ∑ j : Fin M, c j * (bW.repr w i * (bW i : Fin M → ℚ) j)
      = bW.repr w i * ∑ j : Fin M, c j * (bW i : Fin M → ℚ) j := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => by ring
    _ = bW.repr w i * 0 := by rw [hi]
    _ = 0 := mul_zero _

lemma resultant_ne_zero_of_irreducible_const_lc {GQ H : ℚ[X][X]} {d : ℕ} (_hd : 2 ≤ d)
    (hGQirr : Irreducible GQ) (hGQdeg : GQ.natDegree = d)
    {c : ℚ} (hc : c ≠ 0) (hGQlc : GQ.leadingCoeff = C c)
    (hHne : H ≠ 0) (hHdeg : H.natDegree < d) :
    Polynomial.resultant GQ H d H.natDegree ≠ 0 := by
  let K := FractionRing ℚ[X]
  let ι : ℚ[X] →+* K := algebraMap ℚ[X] K
  have hι_inj : Function.Injective ι := IsFractionRing.injective ℚ[X] K
  have hGQprim : GQ.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro p hp
    obtain ⟨Q, hQ⟩ := hp
    have hGQne : GQ ≠ 0 := hGQirr.ne_zero
    have hQne : Q ≠ 0 := fun h0 => hGQne (by rw [hQ, h0, mul_zero])
    have hpne : p ≠ 0 := fun h0 => hGQne (by rw [hQ, h0, C_0, zero_mul])
    have hlc : GQ.leadingCoeff = p * Q.leadingCoeff := by
      rw [hQ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have hdvd_lc : p ∣ C c := ⟨Q.leadingCoeff, by rw [← hGQlc, hlc]⟩
    exact isUnit_of_dvd_unit hdvd_lc (isUnit_C.mpr (Ne.isUnit hc))
  have hirrK : Irreducible (GQ.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hGQprim).mp hGQirr
  have hHmap_ne : H.map ι ≠ 0 := fun h0 =>
    hHne (Polynomial.map_injective ι hι_inj (by rw [h0, Polynomial.map_zero]))
  have hnotdvd : ¬ (GQ.map ι ∣ H.map ι) := by
    rintro ⟨Q, hQ⟩
    have hQne : Q ≠ 0 := fun h0 => hHmap_ne (by rw [hQ, h0, mul_zero])
    have hGQmap_ne : GQ.map ι ≠ 0 := hirrK.ne_zero
    have hdeg_le : (GQ.map ι).natDegree ≤ (H.map ι).natDegree := by
      rw [hQ, Polynomial.natDegree_mul hGQmap_ne hQne]; omega
    rw [Polynomial.natDegree_map_eq_of_injective hι_inj,
      Polynomial.natDegree_map_eq_of_injective hι_inj, hGQdeg] at hdeg_le
    omega
  have hcop : IsCoprime (GQ.map ι) (H.map ι) := by
    set g := EuclideanDomain.gcd (GQ.map ι) (H.map ι)
    have hg1 : g ∣ GQ.map ι := EuclideanDomain.gcd_dvd_left _ _
    have hg2 : g ∣ H.map ι := EuclideanDomain.gcd_dvd_right _ _
    obtain ⟨q, hq⟩ := hg1
    rcases hirrK.isUnit_or_isUnit hq with hgU | hqU
    · obtain ⟨u, hu⟩ := hgU.exists_left_inv
      have hab : g = GQ.map ι * EuclideanDomain.gcdA (GQ.map ι) (H.map ι) +
          H.map ι * EuclideanDomain.gcdB (GQ.map ι) (H.map ι) :=
        EuclideanDomain.gcd_eq_gcd_ab _ _
      refine ⟨u * EuclideanDomain.gcdA (GQ.map ι) (H.map ι),
        u * EuclideanDomain.gcdB (GQ.map ι) (H.map ι), ?_⟩
      calc (u * EuclideanDomain.gcdA (GQ.map ι) (H.map ι)) * GQ.map ι +
            (u * EuclideanDomain.gcdB (GQ.map ι) (H.map ι)) * H.map ι
          = u * (GQ.map ι * EuclideanDomain.gcdA (GQ.map ι) (H.map ι) +
              H.map ι * EuclideanDomain.gcdB (GQ.map ι) (H.map ι)) := by ring
        _ = u * g := by rw [← hab]
        _ = 1 := hu
    · exfalso
      obtain ⟨u, hu⟩ := hqU.exists_right_inv
      have hdvdG : GQ.map ι ∣ g := ⟨u, by rw [hq, mul_assoc, hu, mul_one]⟩
      exact hnotdvd (dvd_trans hdvdG hg2)
  have hresK_ne : Polynomial.resultant (GQ.map ι) (H.map ι) ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ hcop
  intro h0
  apply hresK_ne
  have hdeg1 : (GQ.map ι).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hGQdeg]
  have hdeg2 : (H.map ι).natDegree = H.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hι_inj H
  change Polynomial.resultant (GQ.map ι) (H.map ι) (GQ.map ι).natDegree (H.map ι).natDegree = 0
  rw [hdeg1, hdeg2, Polynomial.resultant_map_map, h0, map_zero]

lemma natDegree_det_le : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ[X]) (colDeg : Fin n → ℕ),
    (∀ i j, (A i j).natDegree ≤ colDeg j) →
    A.det.natDegree ≤ ∑ j : Fin n, colDeg j
  | 0, _, _, _ => by simp
  | n + 1, A, colDeg, hA => by
    have hsum_deg : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℚ[X]) (N : ℕ),
        (∀ a ∈ s, (f a).natDegree ≤ N) → (∑ a ∈ s, f a).natDegree ≤ N := by
      intro s f N hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi)))
    rw [Matrix.det_succ_row_zero]
    refine hsum_deg (Finset.univ : Finset (Fin (n + 1))) _ _ fun j _ => ?_
    have hsub : (A.submatrix Fin.succ j.succAbove).det.natDegree ≤
        ∑ k : Fin n, colDeg (j.succAbove k) :=
      natDegree_det_le n (A.submatrix Fin.succ j.succAbove) (fun k => colDeg (j.succAbove k))
        (fun i k => hA i.succ (j.succAbove k))
    have hsign_deg : ((-1 : ℚ[X]) ^ (j : ℕ)).natDegree = 0 := by
      rcases neg_one_pow_eq_or ℚ[X] (j : ℕ) with h | h <;> rw [h] <;> simp
    have hmul1 : ((-1 : ℚ[X]) ^ (j : ℕ) * A 0 j).natDegree ≤ colDeg j :=
      (Polynomial.natDegree_mul_le).trans (by rw [hsign_deg, zero_add]; exact hA 0 j)
    calc ((-1 : ℚ[X]) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det).natDegree
        ≤ ((-1 : ℚ[X]) ^ (j : ℕ) * A 0 j).natDegree +
            (A.submatrix Fin.succ j.succAbove).det.natDegree := Polynomial.natDegree_mul_le
      _ ≤ colDeg j + ∑ k : Fin n, colDeg (j.succAbove k) := Nat.add_le_add hmul1 hsub
      _ = ∑ i : Fin (n + 1), colDeg i := (Fin.sum_univ_succAbove colDeg j).symm

lemma natDegree_resultant_le {GQ H : ℚ[X][X]} {d m k D : ℕ}
    (hGQinner : ∀ b : ℕ, (GQ.coeff b).natDegree ≤ k)
    (hHinner : ∀ b : ℕ, (H.coeff b).natDegree ≤ D) :
    (Polynomial.resultant GQ H d m).natDegree ≤ d * D + m * k := by
  have hdeg := natDegree_det_le (d + m) (Polynomial.sylvester GQ H d m)
    (fun j => j.addCases (fun _ => D) (fun _ => k)) fun i j => by
      simp only [Polynomial.sylvester, Matrix.of_apply]
      induction j using Fin.addCases with
      | left j1 =>
        simp only [Fin.addCases_left, Set.mem_Icc]
        split_ifs
        · exact hHinner _
        · simp
      | right j1 =>
        simp only [Fin.addCases_right, Set.mem_Icc]
        split_ifs
        · exact hGQinner _
        · simp
  have hsum : ∑ j : Fin (d + m), j.addCases (fun _ => D) (fun _ => k) = d * D + m * k := by
    rw [Fin.sum_univ_add]
    simp [Finset.sum_const, smul_eq_mul]
  simpa only [Polynomial.resultant, hsum] using hdeg

/-- Resultant cut: if `G ∈ ℤ[r][s]` is irreducible over `ℚ` of `s`-degree `d ≥ 2`, constant
leading `s`-coefficient `ℓ ≠ 0`, and inner `r`-degree `≤ k`, and `H ∈ ℚ[r][s]` is nonzero with
`H.natDegree < d` and inner `r`-degree `≤ D`, then `G` and `H` have at most `d * (d * D + d * k)`
common integer zeros. -/
lemma resultant_cut_bound (G : ℤ[X][X]) {d k D : ℕ} (hd : 2 ≤ d)
    (hGirr : Irreducible (polyMapR (Int.castRingHom ℚ) G))
    (hGdeg : G.natDegree = d)
    (hGinner : ∀ b : ℕ, (G.coeff b).natDegree ≤ k)
    {ℓ : ℤ} (hℓ : ℓ ≠ 0) (hGl : G.leadingCoeff = C ℓ)
    (H : ℚ[X][X]) (hHne : H ≠ 0) (hHdeg : H.natDegree < d)
    (hHinner : ∀ b : ℕ, (H.coeff b).natDegree ≤ D)
    (T : Finset (ℤ × ℤ))
    (hT : ∀ pt ∈ T, eval2D pt.1 pt.2 G = 0 ∧ eval2D (pt.1 : ℚ) (pt.2 : ℚ) H = 0) :
    T.card ≤ d * (d * D + d * k) := by
  let GQ : ℚ[X][X] := polyMapR (Int.castRingHom ℚ) G
  have hGQdeg : GQ.natDegree = d := by
    rw [← hGdeg]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective) G
  have hGQlc : GQ.leadingCoeff = C (ℓ : ℚ) := by
    rw [Polynomial.leadingCoeff, hGQdeg]
    ext a
    rw [polyMapR_coeff_coeff]
    have hGla := congr_arg (fun p => p.coeff a) hGl
    rw [Polynomial.leadingCoeff, hGdeg] at hGla
    rw [hGla]
    by_cases ha : a = 0
    · subst ha; simp
    · rw [coeff_C, if_neg ha, coeff_C, if_neg ha, map_zero]
  have hGQinner : ∀ b : ℕ, (GQ.coeff b).natDegree ≤ k := fun b => by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro a ha
    rw [polyMapR_coeff_coeff]
    have := Polynomial.coeff_eq_zero_of_natDegree_lt ((hGinner b).trans_lt ha)
    simp [this]
  have hGQeval : ∀ r s : ℤ, eval2D (r : ℚ) (s : ℚ) GQ = (eval2D r s G : ℚ) :=
    fun r s => eval2D_polyMapR (Int.castRingHom ℚ) G r s
  -- Fiber bound: for each r : ℤ, at most d values of s satisfy (r, s) ∈ T
  have hfiber : ∀ r : ℤ, (T.filter fun pt => pt.1 = r).card ≤ d := by
    intro r
    let Pr : ℚ[X] := GQ.map (Polynomial.evalRingHom (r : ℚ))
    have hPr_deg_le : Pr.natDegree ≤ d := hGQdeg ▸ Polynomial.natDegree_map_le
    have hPr_ne : Pr ≠ 0 := by
      intro h0
      have hd_coeff := congr_arg (fun p => p.coeff d) h0
      simp only [Pr, Polynomial.coeff_map, Polynomial.coe_evalRingHom, coeff_zero] at hd_coeff
      have hlc' : GQ.coeff d = C (ℓ : ℚ) := by rw [← hGQdeg]; exact hGQlc
      rw [hlc', eval_C] at hd_coeff
      exact Int.cast_ne_zero.mpr hℓ hd_coeff
    let f_inj : ℤ × ℤ → ℚ := fun pt => (pt.2 : ℚ)
    have hinj : Set.InjOn f_inj (T.filter fun pt => pt.1 = r) := by
      intro p1 hp1 p2 hp2 heq
      rw [mem_coe, mem_filter] at hp1 hp2
      exact Prod.ext (hp1.2.trans hp2.2.symm) (Int.cast_injective heq)
    have hsub : (T.filter fun pt => pt.1 = r).image f_inj ⊆ Pr.roots.toFinset := by
      intro y hy
      obtain ⟨pt, hpt, rfl⟩ := mem_image.mp hy
      rw [mem_filter] at hpt
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPr_ne]
      have h0 := (hT pt hpt.1).1
      have hGQ0 : eval2D (pt.1 : ℚ) (pt.2 : ℚ) GQ = 0 := by rw [hGQeval, h0, Int.cast_zero]
      rw [hpt.2] at hGQ0
      exact hGQ0
    calc (T.filter fun pt => pt.1 = r).card
        = ((T.filter fun pt => pt.1 = r).image f_inj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Pr.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Pr.roots.card := Multiset.toFinset_card_le _
      _ ≤ Pr.natDegree := Polynomial.card_roots' _
      _ ≤ d := hPr_deg_le
  -- Base bound: (T.image Prod.fst).card ≤ d * D + d * k
  have hbase : (T.image Prod.fst).card ≤ d * D + d * k := by
    by_cases hH0 : H.natDegree = 0
    · set h : ℚ[X] := H.coeff 0
      have hHeq : H = C h := Polynomial.eq_C_of_natDegree_eq_zero hH0
      have hhne : h ≠ 0 := fun h0 => hHne (by rw [hHeq, h0, C_0])
      have hsub : (T.image Prod.fst).image (Int.cast : ℤ → ℚ) ⊆ h.roots.toFinset := by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
        obtain ⟨pt, hpt, rfl⟩ := mem_image.mp hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hhne]
        have h0 := (hT pt hpt).2
        rw [hHeq] at h0
        simpa [eval2D] using h0
      calc (T.image Prod.fst).card
          = ((T.image Prod.fst).image (Int.cast : ℤ → ℚ)).card :=
            (Finset.card_image_of_injective _ Int.cast_injective).symm
        _ ≤ h.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ h.roots.card := Multiset.toFinset_card_le _
        _ ≤ h.natDegree := Polynomial.card_roots' _
        _ ≤ D := hHinner 0
        _ ≤ d * D + d * k := by nlinarith
    · let Rpoly : ℚ[X] := Polynomial.resultant GQ H d H.natDegree
      -- 1. Degree bound on Rpoly
      have hRdeg : Rpoly.natDegree ≤ d * D + d * k :=
        (natDegree_resultant_le hGQinner hHinner).trans (Nat.add_le_add_left (Nat.mul_le_mul_right k hHdeg.le) _)
      -- 2. Rpoly ≠ 0 via Gauss's Lemma over FractionRing ℚ[X]
      have hRne : Rpoly ≠ 0 :=
        resultant_ne_zero_of_irreducible_const_lc hd hGirr hGQdeg (Int.cast_ne_zero.mpr hℓ) hGQlc hHne hHdeg
      -- 3. Rpoly vanishes at every r ∈ T.image Prod.fst
      obtain ⟨P1, P2, _, _, hbez⟩ :=
        Polynomial.exists_mul_add_mul_eq_C_resultant GQ H (le_of_eq hGQdeg) le_rfl (Or.inl (by omega))
      have hsub : (T.image Prod.fst).image (Int.cast : ℤ → ℚ) ⊆ Rpoly.roots.toFinset := by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
        obtain ⟨pt, hpt, rfl⟩ := mem_image.mp hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne]
        have hev := congr_arg (eval2D (pt.1 : ℚ) (pt.2 : ℚ)) hbez
        rw [map_add, map_mul, map_mul] at hev
        have h1 : eval2D (pt.1 : ℚ) (pt.2 : ℚ) GQ = 0 := by rw [hGQeval, (hT pt hpt).1, Int.cast_zero]
        have h2 : eval2D (pt.1 : ℚ) (pt.2 : ℚ) H = 0 := (hT pt hpt).2
        rw [h1, h2, zero_mul, zero_mul, add_zero] at hev
        have hC : eval2D (pt.1 : ℚ) (pt.2 : ℚ) (C Rpoly) = Rpoly.eval (pt.1 : ℚ) := by
          simp [eval2D]
        rw [Polynomial.IsRoot.def, ← hC]; exact hev.symm
      calc (T.image Prod.fst).card
          = ((T.image Prod.fst).image (Int.cast : ℤ → ℚ)).card :=
            (Finset.card_image_of_injective _ Int.cast_injective).symm
        _ ≤ Rpoly.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Rpoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ Rpoly.natDegree := Polynomial.card_roots' _
        _ ≤ d * D + d * k := hRdeg
  -- Combine fiber and base bounds
  have hT_sub : T ⊆ (T.image Prod.fst).biUnion fun r => T.filter fun pt => pt.1 = r := by
    intro pt hpt
    exact mem_biUnion.mpr ⟨pt.1, mem_image.mpr ⟨pt, hpt, rfl⟩, mem_filter.mpr ⟨hpt, rfl⟩⟩
  calc T.card
      ≤ ((T.image Prod.fst).biUnion fun r => T.filter fun pt => pt.1 = r).card :=
        Finset.card_le_card hT_sub
    _ ≤ ∑ r ∈ T.image Prod.fst, (T.filter fun pt => pt.1 = r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ T.image Prod.fst, d := Finset.sum_le_sum fun r _ => hfiber r
    _ = (T.image Prod.fst).card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (d * D + d * k) * d := Nat.mul_le_mul_right d hbase
    _ = d * (d * D + d * k) := Nat.mul_comm _ _

/-- Combinatorial bounds for the monomial set in `square_box_det_method`. -/
lemma square_box_det_comb (k d : ℕ) (hk : 4 ≤ k) (hd2 : 2 ≤ d) (hdk : d ≤ k - 1) :
    let D : ℕ := 200 * k ^ 2
    let monoms : Finset (ℕ × ℕ) :=
      ((range (D + 1)) ×ˢ (range d)).filter fun ab => ab.1 + ab.2 ≤ D
    let M : ℕ := monoms.card
    let E : ℕ := M * (M - 1) / 2
    let Sdeg : ℕ := ∑ ab ∈ monoms, (ab.1 + ab.2)
    2 * E = M * (M - 1) ∧ 1 ≤ E ∧ 20 * d * Sdeg + E ≤ (20 + d) * E := by
  intro D monoms M E Sdeg
  have hM_ge : d * (D - d) ≤ M := by
    have hsub : (range (D - d)) ×ˢ (range d) ⊆ monoms := by
      intro ab hab
      rw [mem_product, mem_range, mem_range] at hab
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr hab.2⟩, by omega⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range, Finset.card_range] at hle
    exact (Nat.mul_comm _ _).le.trans hle
  have h2E_eq : 2 * E = M * (M - 1) := by
    have hdiv : 2 ∣ M * (M - 1) := by
      rcases Nat.even_or_odd M with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (M - 1), by rw [ht]; ring⟩
      · have hM1 : M - 1 = 2 * t := by omega
        exact ⟨M * t, by rw [hM1]; ring⟩
    exact Nat.mul_div_cancel' hdiv
  have h2S_le : 2 * Sdeg ≤ d * D * (D + 1) := by
    have hpart : monoms = (range d).biUnion fun b => (range (D + 1 - b)).image fun a => (a, b) := by
      ext ⟨a, b⟩
      simp only [monoms, mem_filter, mem_product, mem_range, mem_biUnion, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨b, hb, a, by omega, rfl, rfl⟩
      · rintro ⟨b', hb', a', ha', rfl, rfl⟩
        exact ⟨⟨by omega, hb'⟩, by omega⟩
    have hdisj : Set.PairwiseDisjoint (range d : Set ℕ)
        (fun b => (range (D + 1 - b)).image fun a => (a, b)) := by
      intro b1 _ b2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ab h1 h2
      obtain ⟨a1, _, rfl⟩ := mem_image.mp h1
      obtain ⟨a2, _, heq⟩ := mem_image.mp h2
      exact hne (Prod.mk.inj heq).2.symm
    have hSeq : Sdeg = ∑ b ∈ range d, ∑ a ∈ range (D + 1 - b), (a + b) := by
      dsimp only [Sdeg]
      rw [hpart, Finset.sum_biUnion hdisj]
      refine sum_congr rfl fun b _ => ?_
      rw [Finset.sum_image (fun a1 _ a2 _ h => (Prod.mk.inj h).1)]
    have hrow : ∀ b ∈ range d, 2 * ∑ a ∈ range (D + 1 - b), (a + b) ≤ D * (D + 1) := by
      intro b hb
      rw [mem_range] at hb
      have hle : ∑ a ∈ range (D + 1 - b), (a + b) ≤ ∑ t ∈ range (D + 1), t := by
        have hsub : (range (D + 1 - b)).image (fun a => a + b) ⊆ range (D + 1) := by
          intro t ht
          obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
          rw [mem_range] at ha ⊢; omega
        calc ∑ a ∈ range (D + 1 - b), (a + b)
            = ∑ t ∈ (range (D + 1 - b)).image (fun a => a + b), t :=
              (Finset.sum_image (f := id) (fun a1 _ a2 _ h => by omega)).symm
          _ ≤ ∑ t ∈ range (D + 1), t := Finset.sum_le_sum_of_subset hsub
      have hsum_range : 2 * ∑ t ∈ range (D + 1), t = D * (D + 1) := by
        clear hle hb
        induction D with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, ih]; ring
      omega
    rw [hSeq, Finset.mul_sum]
    calc ∑ b ∈ range d, 2 * ∑ a ∈ range (D + 1 - b), (a + b)
        ≤ ∑ _b ∈ range d, D * (D + 1) := Finset.sum_le_sum hrow
      _ = d * (D * (D + 1)) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = d * D * (D + 1) := (Nat.mul_assoc _ _ _).symm
  have hE_pos : 1 ≤ E := by
    have h1 : 199 * k ^ 2 ≤ D - d := by
      have : k ≤ k ^ 2 := by nlinarith
      dsimp only [D]; omega
    have h2 : 2 ≤ M := by nlinarith
    have h3 : 2 ≤ M * (M - 1) := by
      have : 1 ≤ M - 1 := by omega
      exact Nat.mul_le_mul h2 this
    omega
  have hexp_gap : 20 * d * Sdeg + E ≤ (20 + d) * E := by
    have hDd1 : 199 * k ^ 2 ≤ D - d - 1 := by
      have : k + 1 ≤ k ^ 2 := by nlinarith
      dsimp only [D]; omega
    have hM1 : d * (199 * k ^ 2) ≤ M - 1 := by
      have h1 : d * (D - d - 1) ≤ M - 1 := by
        have hpos : 1 ≤ D - d := by
          have : k ≤ k ^ 2 := by nlinarith
          dsimp only [D]; omega
        have heq : d * (D - d) = d * (D - d - 1) + d := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
        omega
      exact (Nat.mul_le_mul_left d hDd1).trans h1
    have hM0 : d * (199 * k ^ 2) ≤ M := hM1.trans (Nat.sub_le M 1)
    have h2E_ge : d ^ 2 * (199 * 199 * k ^ 4) ≤ 2 * E := by
      rw [h2E_eq]
      calc d ^ 2 * (199 * 199 * k ^ 4)
          = (d * (199 * k ^ 2)) * (d * (199 * k ^ 2)) := by ring
        _ ≤ M * (M - 1) := Nat.mul_le_mul hM0 hM1
    have htight : 20 * d * (2 * Sdeg) ≤ d ^ 2 * (20 * 200 * 201 * k ^ 4) := by
      have hD1 : D + 1 ≤ 201 * k ^ 2 := by dsimp only [D]; nlinarith
      have hD0 : D = 200 * k ^ 2 := rfl
      calc 20 * d * (2 * Sdeg)
          ≤ 20 * d * (d * D * (D + 1)) := Nat.mul_le_mul_left _ h2S_le
        _ ≤ 20 * d * (d * (200 * k ^ 2) * (201 * k ^ 2)) := by
            rw [hD0]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD1)
        _ = d ^ 2 * (20 * 200 * 201 * k ^ 4) := by ring
    have hcomp : d ^ 2 * (20 * 200 * 201 * k ^ 4) ≤ 21 * (d ^ 2 * (199 * 199 * k ^ 4)) := by
      have : 20 * 200 * 201 ≤ 21 * (199 * 199) := by norm_num
      calc d ^ 2 * (20 * 200 * 201 * k ^ 4)
          = (20 * 200 * 201) * (d ^ 2 * k ^ 4) := by ring
        _ ≤ (21 * (199 * 199)) * (d ^ 2 * k ^ 4) := Nat.mul_le_mul_right _ this
        _ = 21 * (d ^ 2 * (199 * 199 * k ^ 4)) := by ring
    have hA : 20 * d * (2 * Sdeg) ≤ 21 * (2 * E) :=
      htight.trans (hcomp.trans (Nat.mul_le_mul_left 21 h2E_ge))
    have hB : 21 * (2 * E) ≤ (19 + d) * (2 * E) := Nat.mul_le_mul_right _ (by omega)
    have h2LHS : 2 * (20 * d * Sdeg + E) ≤ 2 * ((20 + d) * E) := by
      calc 2 * (20 * d * Sdeg + E)
          = 20 * d * (2 * Sdeg) + 2 * E := by ring
        _ ≤ (19 + d) * (2 * E) + 2 * E := Nat.add_le_add_right (hA.trans hB) _
        _ = 2 * ((20 + d) * E) := by ring
    omega
  exact ⟨h2E_eq, hE_pos, hexp_gap⟩

/-- Square-box `p`-adic determinant method over `ℤ / p^E ℤ`: for any irreducible curve `G(r, s) = 0`
of `s`-degree `2 ≤ d ≤ k - 1`, inner `r`-degree `≤ k`, and constant leading `s`-coefficient
`1 ≤ |ℓ| ≤ k X`, the number of integer points `(r, s) ∈ [-2 X, 2 X]^2` with
`1 ≤ |∂_s G(r, s)| ≤ k 2^(k-2) X^(k-1)` is `≪_k X^(1/d + 1/20)`. -/
lemma square_box_det_method (k d : ℕ) (hk : 4 ≤ k) (hd2 : 2 ≤ d) (hdk : d ≤ k - 1) :
    ∃ C_det : ℝ, 0 < C_det ∧ ∃ X0 : ℕ, 1 ≤ X0 ∧
      ∀ X : ℕ, X0 ≤ X →
        ∀ G : ℤ[X][X],
          Irreducible (polyMapR (Int.castRingHom ℚ) G) →
          G.natDegree = d →
          (∀ b : ℕ, (G.coeff b).natDegree ≤ k) →
          (∃ ℓ : ℤ, 1 ≤ |ℓ| ∧ |ℓ| ≤ (k : ℤ) * (X : ℤ) ∧ G.leadingCoeff = C ℓ) →
          ∀ S : Finset (ℤ × ℤ),
            (∀ pt ∈ S, |pt.1| ≤ 2 * (X : ℤ) ∧ |pt.2| ≤ 2 * (X : ℤ) ∧
              eval2D pt.1 pt.2 G = 0 ∧
              1 ≤ |eval2D pt.1 pt.2 G.derivative| ∧
              |eval2D pt.1 pt.2 G.derivative| ≤ (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1)) →
            (S.card : ℝ) ≤ C_det * (X : ℝ) ^ ((1 : ℝ) / (d : ℝ) + 1 / 20) := by
  let D : ℕ := 200 * k ^ 2
  let L : ℕ := k ^ 2 + k
  let monoms : Finset (ℕ × ℕ) :=
    ((range (D + 1)) ×ˢ (range d)).filter fun ab => ab.1 + ab.2 ≤ D
  let M : ℕ := monoms.card
  let E : ℕ := M * (M - 1) / 2
  let Sdeg : ℕ := ∑ ab ∈ monoms, (ab.1 + ab.2)
  obtain ⟨h2E_eq, hE_pos, hexp_gap⟩ := square_box_det_comb k d hk hd2 hdk
  -- Choose explicit C_det and X0 depending only on k and d
  let C_det : ℝ := ((L * d * 2 ^ L * (d * (d * D + d * k)) + 1 : ℕ) : ℝ)
  let X0 : ℕ :=
    max (max (2 ^ (20 * d)) ((M.factorial * 2 ^ (Sdeg + E) + 1) ^ (20 * d)))
      (max ((k * 2 ^ k + 1) ^ 20) (k * 2 ^ (k + k ^ 2) + 1))
  have hX0_pos : 1 ≤ X0 := le_trans (Nat.one_le_pow _ _ (by norm_num))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_det, by dsimp only [C_det]; exact Nat.cast_pos.mpr (Nat.succ_pos _), X0, hX0_pos,
    fun X hX G hGirr hGdeg hGinner ⟨ℓ, hℓ1, hℓ_le, hGl⟩ S hS => ?_⟩
  have hX1_nat : 1 ≤ X := hX0_pos.trans hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1_nat
  set α : ℝ := (1 : ℝ) / (d : ℝ) + 1 / 20
  have hα_pos : 0 < α := by positivity
  set P : ℕ := Nat.floor ((X : ℝ) ^ α)
  have hXα_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ α := by
    have hX1 : (2 : ℝ) ^ (20 * d) ≤ (X : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have h1 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / ((20 * d : ℕ) : ℝ)) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (20 * d)) ^ ((1 : ℝ) / ((20 * d : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            have : ((20 * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [mul_one_div_cancel this, Real.rpow_one]
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / ((20 * d : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hX1 (by positivity)
    have hle_exp : (1 : ℝ) / ((20 * d : ℕ) : ℝ) ≤ α := by
      dsimp only [α]
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have h1' : (1 : ℝ) / ((20 * d : ℕ) : ℝ) ≤ 1 / (d : ℝ) := by
        rw [one_div_le_one_div (by positivity) hdpos]
        push_cast; linarith
      linarith
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 hle_exp)
  have hP_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ α ≤ (P : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ α)
    change (X : ℝ) ^ α - 1 < (P : ℝ) at hfl
    linarith
  have hP_le : (P : ℝ) ≤ (X : ℝ) ^ α := Nat.floor_le (by positivity)
  have hP_pos : 1 ≤ P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by linarith
    exact_mod_cast this
  -- Key inequality 1: M! * (2 * X)^Sdeg < P^E
  have hdet_lt_PE : (M.factorial : ℤ) * (2 * (X : ℤ)) ^ Sdeg < (P : ℤ) ^ E := by
    suffices hR : ((M.factorial : ℝ) * (2 * (X : ℝ)) ^ Sdeg) < (P : ℝ) ^ E by
      exact_mod_cast hR
    have hX2 : ((M.factorial * 2 ^ (Sdeg + E) + 1 : ℕ) : ℝ) ^ (20 * d) ≤ (X : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hpow_lb : ((M.factorial * 2 ^ (Sdeg + E) + 1 : ℕ) : ℝ) ≤
        (X : ℝ) ^ ((1 : ℝ) / ((20 * d : ℕ) : ℝ)) := by
      calc ((M.factorial * 2 ^ (Sdeg + E) + 1 : ℕ) : ℝ)
          = (((M.factorial * 2 ^ (Sdeg + E) + 1 : ℕ) : ℝ) ^ (20 * d)) ^
              ((1 : ℝ) / ((20 * d : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            have : ((20 * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [mul_one_div_cancel this, Real.rpow_one]
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / ((20 * d : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hX2 (by positivity)
    have hexp_R : (1 : ℝ) / ((20 * d : ℕ) : ℝ) ≤ (E : ℝ) * α - (Sdeg : ℝ) := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have hgapR : (20 : ℝ) * (d : ℝ) * (Sdeg : ℝ) + (E : ℝ) ≤ (20 + (d : ℝ)) * (E : ℝ) := by
        exact_mod_cast hexp_gap
      have hE1R : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE_pos
      have hmul : (1 : ℝ) / ((20 * d : ℕ) : ℝ) * (20 * (d : ℝ)) ≤
          ((E : ℝ) * α - (Sdeg : ℝ)) * (20 * (d : ℝ)) := by
        have h1 : (1 : ℝ) / ((20 * d : ℕ) : ℝ) * (20 * (d : ℝ)) = 1 := by
          push_cast; field_simp [hdpos.ne']
        have h2 : ((E : ℝ) * α - (Sdeg : ℝ)) * (20 * (d : ℝ)) =
            (20 + (d : ℝ)) * (E : ℝ) - 20 * (d : ℝ) * (Sdeg : ℝ) := by
          dsimp only [α]; field_simp [hdpos.ne']
        rw [h1, h2]; linarith
      exact le_of_mul_le_mul_right hmul (by positivity)
    have hX_margin : (M.factorial : ℝ) * (2 : ℝ) ^ (Sdeg + E) < (X : ℝ) ^ ((E : ℝ) * α - (Sdeg : ℝ)) := by
      calc (M.factorial : ℝ) * (2 : ℝ) ^ (Sdeg + E)
          < ((M.factorial * 2 ^ (Sdeg + E) + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / ((20 * d : ℕ) : ℝ)) := hpow_lb
        _ ≤ (X : ℝ) ^ ((E : ℝ) * α - (Sdeg : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_R
    have hPE_lb : ((1 / 2 : ℝ) ^ E) * (X : ℝ) ^ ((E : ℝ) * α) ≤ (P : ℝ) ^ E := by
      calc ((1 / 2 : ℝ) ^ E) * (X : ℝ) ^ ((E : ℝ) * α)
          = ((1 / 2 : ℝ) * (X : ℝ) ^ α) ^ E := by
            rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ α), ← Real.rpow_mul hX_pos.le, mul_comm α (E : ℝ)]
        _ ≤ (P : ℝ) ^ E := pow_le_pow_left₀ (by positivity) hP_ge_half E
    have hXsplit : (X : ℝ) ^ ((E : ℝ) * α) = (X : ℝ) ^ ((E : ℝ) * α - (Sdeg : ℝ)) * (X : ℝ) ^ Sdeg := by
      rw [← Real.rpow_natCast (X : ℝ) Sdeg, ← Real.rpow_add hX_pos, sub_add_cancel]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
    calc (M.factorial : ℝ) * (2 * (X : ℝ)) ^ Sdeg
        = (1 / 2 : ℝ) ^ E * ((M.factorial : ℝ) * (2 : ℝ) ^ (Sdeg + E)) * (X : ℝ) ^ Sdeg := by
          rw [mul_pow, pow_add, one_div_pow]; field_simp [h2pos.ne']
      _ < (1 / 2 : ℝ) ^ E * (X : ℝ) ^ ((E : ℝ) * α - (Sdeg : ℝ)) * (X : ℝ) ^ Sdeg := by
          have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ E := by positivity
          have h2 : (0 : ℝ) < (X : ℝ) ^ Sdeg := by positivity
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hX_margin h1) h2
      _ = (1 / 2 : ℝ) ^ E * (X : ℝ) ^ ((E : ℝ) * α) := by rw [mul_assoc, ← hXsplit]
      _ ≤ (P : ℝ) ^ E := hPE_lb
  -- Key inequality 2: k * X < P^k
  have hℓ_lt_Pk : (k : ℤ) * (X : ℤ) < (P : ℤ) ^ k := by
    suffices hR : (k : ℝ) * (X : ℝ) < (P : ℝ) ^ k by exact_mod_cast hR
    have hX3 : ((k * 2 ^ k + 1 : ℕ) : ℝ) ^ 20 ≤ (X : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
    have hX120 : ((k * 2 ^ k + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 20) := by
      calc ((k * 2 ^ k + 1 : ℕ) : ℝ)
          = (((k * 2 ^ k + 1 : ℕ) : ℝ) ^ 20) ^ ((1 : ℝ) / 20) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) hX3 (by positivity)
    have hka : (1 : ℝ) + 1 / 20 ≤ (k : ℝ) * α := by
      have hdle : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show d ≤ k by omega)
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have hk1 : (1 : ℝ) ≤ (k : ℝ) / (d : ℝ) := (one_le_div hdpos).mpr hdle
      have hk2 : (1 : ℝ) / 20 ≤ (k : ℝ) / 20 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        linarith
      dsimp only [α]
      rw [mul_add, mul_one_div, mul_one_div]
      linarith
    calc (k : ℝ) * (X : ℝ)
        = (1 / 2 : ℝ) ^ k * ((k : ℝ) * (2 : ℝ) ^ k) * (X : ℝ) := by
          have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          rw [one_div_pow]; field_simp [this.ne']
      _ < (1 / 2 : ℝ) ^ k * ((k * 2 ^ k + 1 : ℕ) : ℝ) * (X : ℝ) := by
          have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ h1) hX_pos
          push_cast; linarith
      _ ≤ (1 / 2 : ℝ) ^ k * (X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX120 (by positivity)) hX_pos.le
      _ = (1 / 2 : ℝ) ^ k * (X : ℝ) ^ ((1 : ℝ) + 1 / 20) := by
          rw [mul_assoc, Real.rpow_add hX_pos, Real.rpow_one, mul_comm (X : ℝ)]
      _ ≤ (1 / 2 : ℝ) ^ k * (X : ℝ) ^ ((k : ℝ) * α) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 hka) (by positivity)
      _ = ((1 / 2 : ℝ) * (X : ℝ) ^ α) ^ k := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ α), ← Real.rpow_mul hX_pos.le, mul_comm α (k : ℝ)]
      _ ≤ (P : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hP_ge_half k
  -- Key inequality 3: k * 2^(k - 2) * X^(k - 1) < P^(k^2)
  have hD_lt_Pk2 : (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1) < (P : ℤ) ^ (k ^ 2) := by
    suffices hR : (k : ℝ) * 2 ^ (k - 2) * (X : ℝ) ^ (k - 1) < (P : ℝ) ^ (k ^ 2) by exact_mod_cast hR
    have hX4 : ((k * 2 ^ (k + k ^ 2) + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    have hk2a : (k : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) * α := by
      have hdle : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show d ≤ k by omega)
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have h1 : (k : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hdpos]
        have hnat : k * d ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left k (by omega)
        exact_mod_cast hnat
      dsimp only [α]
      have h2 : (0 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) * (1 / 20) := by positivity
      calc (k : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) / (d : ℝ) := h1
        _ ≤ ((k ^ 2 : ℕ) : ℝ) * (1 / (d : ℝ)) + ((k ^ 2 : ℕ) : ℝ) * (1 / 20) := by
            rw [mul_one_div]; linarith
        _ = ((k ^ 2 : ℕ) : ℝ) * (1 / (d : ℝ) + 1 / 20) := by ring
    have h2le : (2 : ℝ) ^ (k - 2 + k ^ 2) ≤ (2 : ℝ) ^ (k + k ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hlt_coeff : (k : ℝ) * (2 : ℝ) ^ (k - 2 + k ^ 2) < ((k * 2 ^ (k + k ^ 2) + 1 : ℕ) : ℝ) := by
      have hmul : (k : ℝ) * (2 : ℝ) ^ (k - 2 + k ^ 2) ≤ (k : ℝ) * (2 : ℝ) ^ (k + k ^ 2) :=
        mul_le_mul_of_nonneg_left h2le (by positivity)
      push_cast; linarith
    calc (k : ℝ) * 2 ^ (k - 2) * (X : ℝ) ^ (k - 1)
        = (1 / 2 : ℝ) ^ (k ^ 2) * ((k : ℝ) * 2 ^ (k - 2 + k ^ 2)) * (X : ℝ) ^ (k - 1) := by
          have : (0 : ℝ) < (2 : ℝ) ^ (k ^ 2) := by positivity
          rw [pow_add, one_div_pow]; field_simp [this.ne']
      _ < (1 / 2 : ℝ) ^ (k ^ 2) * ((k * 2 ^ (k + k ^ 2) + 1 : ℕ) : ℝ) * (X : ℝ) ^ (k - 1) := by
          have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k ^ 2) := by positivity
          have h2 : (0 : ℝ) < (X : ℝ) ^ (k - 1) := by positivity
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt_coeff h1) h2
      _ ≤ (1 / 2 : ℝ) ^ (k ^ 2) * (X : ℝ) * (X : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX4 (by positivity)) (by positivity)
      _ = (1 / 2 : ℝ) ^ (k ^ 2) * (X : ℝ) ^ (k : ℝ) := by
          rw [mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega, Real.rpow_natCast]
      _ ≤ (1 / 2 : ℝ) ^ (k ^ 2) * (X : ℝ) ^ (((k ^ 2 : ℕ) : ℝ) * α) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 hk2a) (by positivity)
      _ = ((1 / 2 : ℝ) * (X : ℝ) ^ α) ^ (k ^ 2) := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ α), ← Real.rpow_mul hX_pos.le,
            mul_comm α ((k ^ 2 : ℕ) : ℝ)]
      _ ≤ (P : ℝ) ^ (k ^ 2) := pow_le_pow_left₀ (by positivity) hP_ge_half (k ^ 2)
  -- Pick L = k^2 + k distinct primes in (P, 2^L * P]
  obtain ⟨pSeq, hpSeq_prime, hpSeq_mono, hpSeq_bnds⟩ := bertrand_primes L P hP_pos
  let ps : Finset ℕ := Finset.univ.image pSeq
  have hps_card : ps.card = L := by
    rw [Finset.card_image_of_injective _ hpSeq_mono.injective, Finset.card_univ, Fintype.card_fin]
  have hps_prime : ∀ p ∈ ps, p.Prime := by
    intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact hpSeq_prime i
  have hps_gt : ∀ p ∈ ps, P < p := by
    intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact (hpSeq_bnds i).1
  have hps_le : ∀ p ∈ ps, p ≤ 2 ^ L * P := by
    intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact (hpSeq_bnds i).2
  -- Helper: if Q ⊆ ps all divide nonzero m : ℤ, then P^(Q.card) ≤ |m|
  have hprod_dvd_natAbs : ∀ (Q : Finset ℕ) (m : ℤ), Q ⊆ ps → m ≠ 0 →
      (∀ p ∈ Q, (p : ℤ) ∣ m) → P ^ Q.card ≤ m.natAbs := by
    intro Q m hQsub hm0 hdvd
    have hprod_dvd : (∏ p ∈ Q, p) ∣ m.natAbs := by
      clear hps_card hps_gt hps_le
      induction Q using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha_prime : a.Prime := hps_prime a (hQsub (mem_insert_self a s))
        have hs_sub : s ⊆ ps := fun x hx => hQsub (mem_insert_of_mem hx)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha_prime (hps_prime p (hs_sub hp))).mpr (fun heq => ha (heq ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd
          (Int.natCast_dvd.mp (hdvd a (mem_insert_self a s)))
          (ih hs_sub fun p hp => hdvd p (mem_insert_of_mem hp))
    have hle1 : ∏ p ∈ Q, p ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hprod_dvd
    have hle2 : P ^ Q.card ≤ ∏ p ∈ Q, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' fun p hp => le_of_lt (hps_gt p (hQsub hp))
    exact hle2.trans hle1
  -- Filter out primes dividing ℓ: at most k - 1 of them divide ℓ
  let badEll : Finset ℕ := ps.filter fun (p : ℕ) => (p : ℤ) ∣ ℓ
  have hℓ_ne0 : ℓ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hℓ1; linarith
  have hbadEll_lt : badEll.card < k := by
    by_contra hge
    have hle := hprod_dvd_natAbs badEll ℓ (Finset.filter_subset _ _) hℓ_ne0
      (fun p hp => (mem_filter.mp hp).2)
    have hPk_le : P ^ k ≤ P ^ badEll.card := Nat.pow_le_pow_right hP_pos (by omega)
    have hPk_le_ell : (P : ℤ) ^ k ≤ |ℓ| := by
      have h1 : P ^ k ≤ ℓ.natAbs := hPk_le.trans hle
      rw [← Int.natCast_natAbs ℓ]
      exact_mod_cast h1
    omega
  let goodPs : Finset ℕ := ps.filter fun (p : ℕ) => ¬ (p : ℤ) ∣ ℓ
  have hgoodPs_card : k ^ 2 < goodPs.card := by
    have hsum : badEll.card + goodPs.card = ps.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [badEll, goodPs, mem_union, mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro p h1 h2
        exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [hps_card] at hsum; dsimp only [L] at hsum; omega
  -- Every pt ∈ S avoids dividing ∂_s G(pt) for at least one p ∈ goodPs
  have hcover : S ⊆ goodPs.biUnion fun p =>
      S.filter fun pt => ¬ (p : ℤ) ∣ eval2D pt.1 pt.2 G.derivative := by
    intro pt hpt
    by_contra hnot
    simp only [mem_biUnion, mem_filter, not_exists, not_and, not_not] at hnot
    have hdvd_all : ∀ p ∈ goodPs, (p : ℤ) ∣ eval2D pt.1 pt.2 G.derivative :=
      fun p hp => hnot p hp hpt
    have hpt_info := hS pt hpt
    have hDne : eval2D pt.1 pt.2 G.derivative ≠ 0 := fun h0 => by
      have h1 := hpt_info.2.2.2.1; rw [h0, abs_zero] at h1; linarith
    have hle := hprod_dvd_natAbs goodPs (eval2D pt.1 pt.2 G.derivative)
      (Finset.filter_subset _ _) hDne hdvd_all
    have hPk2_le : P ^ (k ^ 2) ≤ P ^ goodPs.card := Nat.pow_le_pow_right hP_pos (by omega)
    have hPk2_le_D : (P : ℤ) ^ (k ^ 2) ≤ |eval2D pt.1 pt.2 G.derivative| := by
      have h1 : P ^ (k ^ 2) ≤ (eval2D pt.1 pt.2 G.derivative).natAbs := hPk2_le.trans hle
      rw [← Int.natCast_natAbs (eval2D pt.1 pt.2 G.derivative)]
      exact_mod_cast h1
    omega
  -- Bound each prime fiber S_p
  let monomEquiv : Fin M ≃ monoms := (Fintype.equivFinOfCardEq (by simp [M])).symm
  have hprime_fiber : ∀ p ∈ goodPs,
      (S.filter fun pt => ¬ (p : ℤ) ∣ eval2D pt.1 pt.2 G.derivative).card ≤
        d * (2 ^ L * P) * (d * (d * D + d * k)) := by
    intro p hp_mem
    have hp_ps : p ∈ ps := (mem_filter.mp hp_mem).1
    have hp_ndvd_ell : ¬ (p : ℤ) ∣ ℓ := (mem_filter.mp hp_mem).2
    have hp : p.Prime := hps_prime p hp_ps
    have hp_gt : P < p := hps_gt p hp_ps
    have hp_le : p ≤ 2 ^ L * P := hps_le p hp_ps
    have : Fact p.Prime := ⟨hp⟩
    set Sp := S.filter fun pt => ¬ (p : ℤ) ∣ eval2D pt.1 pt.2 G.derivative
    let resMod : ℤ × ℤ → ℕ × ℕ := fun pt => ((pt.1 % (p : ℤ)).toNat, (pt.2 % (p : ℤ)).toNat)
    have hresMod_mem : ∀ pt : ℤ × ℤ, resMod pt ∈ (range p) ×ˢ (range p) := by
      intro pt
      have hp0 : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
      have h1_nn := Int.emod_nonneg pt.1 hp0.ne'
      have h1_lt := Int.emod_lt_of_pos pt.1 hp0
      have h2_nn := Int.emod_nonneg pt.2 hp0.ne'
      have h2_lt := Int.emod_lt_of_pos pt.2 hp0
      have h1' : (pt.1 % (p : ℤ)).toNat < p := by
        have := Int.toNat_of_nonneg h1_nn; omega
      have h2' : (pt.2 % (p : ℤ)).toNat < p := by
        have := Int.toNat_of_nonneg h2_nn; omega
      exact mem_product.mpr ⟨mem_range.mpr h1', mem_range.mpr h2'⟩
    have hresMod_dvd : ∀ pt : ℤ × ℤ,
        (p : ℤ) ∣ pt.1 - ((resMod pt).1 : ℤ) ∧ (p : ℤ) ∣ pt.2 - ((resMod pt).2 : ℤ) := by
      intro pt
      have hp0 : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
      have h1 : (((pt.1 % (p : ℤ)).toNat : ℤ)) = pt.1 % (p : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg pt.1 hp0.ne')
      have h2 : (((pt.2 % (p : ℤ)).toNat : ℤ)) = pt.2 % (p : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg pt.2 hp0.ne')
      refine ⟨?_, ?_⟩
      · change (p : ℤ) ∣ pt.1 - ((pt.1 % (p : ℤ)).toNat : ℤ)
        rw [h1]
        exact ⟨pt.1 / (p : ℤ), by have := Int.mul_ediv_add_emod pt.1 (p : ℤ); linarith⟩
      · change (p : ℤ) ∣ pt.2 - ((pt.2 % (p : ℤ)).toNat : ℤ)
        rw [h2]
        exact ⟨pt.2 / (p : ℤ), by have := Int.mul_ediv_add_emod pt.2 (p : ℤ); linarith⟩
    -- Active residue classes: pairs (r0, s0) ∈ (range p)^2 with p ∣ G(r0, s0)
    let activeRes := ((range p) ×ˢ (range p)).filter fun rs => (p : ℤ) ∣ eval2D (rs.1 : ℤ) (rs.2 : ℤ) G
    have hmod_eval : ∀ (P : ℤ[X][X]) (r1 s1 r2 s2 : ℤ),
        (p : ℤ) ∣ r1 - r2 → (p : ℤ) ∣ s1 - s2 →
        ((eval2D r1 s1 P : ℤ) : ZMod p) = ((eval2D r2 s2 P : ℤ) : ZMod p) := by
      intro P r1 s1 r2 s2 hr hs
      have hr' : (r1 : ZMod p) = (r2 : ZMod p) :=
        sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr)
      have hs' : (s1 : ZMod p) = (s2 : ZMod p) :=
        sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs)
      induction P using Polynomial.induction_on' with
      | add P1 P2 h1 h2 => simp [map_add, h1, h2]
      | monomial b q =>
        simp only [eval2D, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
          Polynomial.map_monomial, eval_monomial, Int.cast_mul, Int.cast_pow, hs']
        congr 1
        induction q using Polynomial.induction_on' with
        | add q1 q2 hq1 hq2 => simp [eval_add, hq1, hq2]
        | monomial a c => simp [eval_monomial, hr']
    have hSp_sub : Sp ⊆ activeRes.biUnion fun rs => Sp.filter fun pt => resMod pt = rs := by
      intro pt hpt
      have hGpt : eval2D pt.1 pt.2 G = 0 := (hS pt (mem_filter.mp hpt).1).2.2.1
      have hdvd := hresMod_dvd pt
      have hGres : (p : ℤ) ∣ eval2D ((resMod pt).1 : ℤ) ((resMod pt).2 : ℤ) G := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hmod_eval G pt.1 pt.2 _ _ hdvd.1 hdvd.2,
          hGpt, Int.cast_zero]
      exact mem_biUnion.mpr ⟨resMod pt, mem_filter.mpr ⟨hresMod_mem pt, hGres⟩,
        mem_filter.mpr ⟨hpt, rfl⟩⟩
    -- At most d * p active residue classes
    have hactive_card : activeRes.card ≤ d * p := by
      have hpart : activeRes ⊆ (range p).biUnion fun r0 =>
          activeRes.filter fun rs => rs.1 = r0 := by
        intro rs hrs
        have hr0 : rs.1 ∈ range p := (mem_product.mp (mem_filter.mp hrs).1).1
        exact mem_biUnion.mpr ⟨rs.1, hr0, mem_filter.mpr ⟨hrs, rfl⟩⟩
      have hrow_le : ∀ r0 ∈ range p, (activeRes.filter fun rs => rs.1 = r0).card ≤ d := by
        intro r0 _
        let Gp : (ZMod p)[X] := (polyMapR (Int.castRingHom (ZMod p)) G).map
          (Polynomial.evalRingHom (r0 : ZMod p))
        have hGp_deg : Gp.natDegree ≤ d := by
          have h1 : (polyMapR (Int.castRingHom (ZMod p)) G).natDegree ≤ d :=
            hGdeg ▸ Polynomial.natDegree_map_le
          exact Polynomial.natDegree_map_le.trans h1
        have hGp_ne : Gp ≠ 0 := by
          intro h0
          have hc := congr_arg (fun q => q.coeff d) h0
          simp only [Gp, Polynomial.coeff_map, Polynomial.coe_evalRingHom, coeff_zero] at hc
          have hGcoeff : (polyMapR (Int.castRingHom (ZMod p)) G).coeff d = C ((ℓ : ℤ) : ZMod p) := by
            ext a
            rw [polyMapR_coeff_coeff]
            have hGla := congr_arg (fun q => q.coeff a) hGl
            rw [Polynomial.leadingCoeff, hGdeg] at hGla
            rw [hGla]
            by_cases ha : a = 0
            · subst ha; simp
            · rw [coeff_C, if_neg ha, coeff_C, if_neg ha, map_zero]
          rw [hGcoeff, eval_C] at hc
          exact hp_ndvd_ell ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
        have hGp_eval : ∀ s0 : ℕ, Gp.eval (s0 : ZMod p) = ((eval2D (r0 : ℤ) (s0 : ℤ) G : ℤ) : ZMod p) := by
          intro s0
          simpa [Gp, eval2D] using eval2D_polyMapR (Int.castRingHom (ZMod p)) G (r0 : ℤ) (s0 : ℤ)
        let f_z : ℕ × ℕ → ZMod p := fun rs => (rs.2 : ZMod p)
        have hinj : Set.InjOn f_z (activeRes.filter fun rs => rs.1 = r0) := by
          intro rs1 h1 rs2 h2 heq
          rw [mem_coe, mem_filter] at h1 h2
          have hs1 : rs1.2 < p := mem_range.mp (mem_product.mp (mem_filter.mp h1.1).1).2
          have hs2 : rs2.2 < p := mem_range.mp (mem_product.mp (mem_filter.mp h2.1).1).2
          have hval := congr_arg ZMod.val heq
          dsimp only [f_z] at hval
          rw [ZMod.val_natCast_of_lt hs1, ZMod.val_natCast_of_lt hs2] at hval
          exact Prod.ext (h1.2.trans h2.2.symm) hval
        have hsub : (activeRes.filter fun rs => rs.1 = r0).image f_z ⊆ Gp.roots.toFinset := by
          intro y hy
          obtain ⟨rs, hrs, rfl⟩ := mem_image.mp hy
          rw [mem_filter] at hrs
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hGp_ne, Polynomial.IsRoot.def]
          dsimp only [f_z]
          rw [hGp_eval, ← hrs.2]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (mem_filter.mp hrs.1).2
        calc (activeRes.filter fun rs => rs.1 = r0).card
            = ((activeRes.filter fun rs => rs.1 = r0).image f_z).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Gp.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ Gp.roots.card := Multiset.toFinset_card_le _
          _ ≤ Gp.natDegree := Polynomial.card_roots' _
          _ ≤ d := hGp_deg
      calc activeRes.card
          ≤ ((range p).biUnion fun r0 => activeRes.filter fun rs => rs.1 = r0).card :=
            Finset.card_le_card hpart
        _ ≤ ∑ r0 ∈ range p, (activeRes.filter fun rs => rs.1 = r0).card := Finset.card_biUnion_le
        _ ≤ ∑ _r0 ∈ range p, d := Finset.sum_le_sum hrow_le
        _ = p * d := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ = d * p := Nat.mul_comm _ _
    -- Each residue class fiber T_{rs} has card ≤ d * (d * D + d * k) via determinant + resultant
    have hclass_card : ∀ rs ∈ activeRes,
        (Sp.filter fun pt => resMod pt = rs).card ≤ d * (d * D + d * k) := by
      intro rs hrs
      set T := Sp.filter fun pt => resMod pt = rs
      by_cases hTempty : T = ∅
      · rw [hTempty, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨pt0, hpt0⟩ := Finset.nonempty_iff_ne_empty.mpr hTempty
      have hpt0_Sp : pt0 ∈ Sp := (mem_filter.mp hpt0).1
      have hpt0_rs : resMod pt0 = rs := (mem_filter.mp hpt0).2
      have hG0 : (p : ℤ) ∣ eval2D (rs.1 : ℤ) (rs.2 : ℤ) G := (mem_filter.mp hrs).2
      have hD0 : ¬ (p : ℤ) ∣ eval2D (rs.1 : ℤ) (rs.2 : ℤ) G.derivative := by
        intro hdiv
        apply (mem_filter.mp hpt0_Sp).2
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hdvd0 := hresMod_dvd pt0
        rw [hpt0_rs] at hdvd0
        rw [hmod_eval G.derivative pt0.1 pt0.2 _ _ hdvd0.1 hdvd0.2]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
      -- Every M × M evaluation minor on T vanishes
      let ev : ℤ × ℤ → Fin M → ℚ := fun pt j =>
        (pt.1 : ℚ) ^ (monomEquiv j).val.1 * (pt.2 : ℚ) ^ (monomEquiv j).val.2
      have hall_det0 : ∀ x : Fin M → T,
          (Matrix.of fun i j : Fin M => ev (x i).val j).det = 0 := by
        intro x
        let AZ : Matrix (Fin M) (Fin M) ℤ :=
          Matrix.of fun i j => (x i).val.1 ^ (monomEquiv j).val.1 * (x i).val.2 ^ (monomEquiv j).val.2
        have hAZ_map : (Matrix.of fun i j : Fin M => ev (x i).val j) =
            (Int.castRingHom ℚ).mapMatrix AZ := by
          ext i j; simp [ev, AZ]
        rw [hAZ_map, ← RingHom.map_det]
        suffices hZ0 : AZ.det = 0 by simp [hZ0]
        -- Extract u_i so (x i).1 = rs.1 + p * u_i
        have hxi_dvd : ∀ i : Fin M,
            (p : ℤ) ∣ (x i).val.1 - (rs.1 : ℤ) ∧ (p : ℤ) ∣ (x i).val.2 - (rs.2 : ℤ) := by
          intro i
          have h := hresMod_dvd (x i).val
          rwa [(mem_filter.mp (x i).property).2] at h
        let u : Fin M → ℤ := fun i => Classical.choose (hxi_dvd i).1
        have hu_eq : ∀ i : Fin M, (x i).val.1 = (rs.1 : ℤ) + (p : ℤ) * u i := by
          intro i
          have h := Classical.choose_spec (hxi_dvd i).1
          linarith
        have hAZ_eq : AZ = Matrix.of fun i j : Fin M =>
            ((rs.1 : ℤ) + (p : ℤ) * u i) ^ (monomEquiv j).val.1 *
              ((x i).val.2) ^ (monomEquiv j).val.2 := by
          ext i j; simp only [AZ, Matrix.of_apply, hu_eq i]
        have hdvd_pE : (p : ℤ) ^ E ∣ AZ.det := by
          rw [hAZ_eq]
          exact det_dvd_pow_choose_two hp M G (rs.1 : ℤ) (rs.2 : ℤ) hG0 hD0 u
            (fun i => (x i).val.2) (fun j => (monomEquiv j).val.1) (fun j => (monomEquiv j).val.2)
            (fun i => (hxi_dvd i).2)
            (fun i => by rw [← hu_eq i]; exact (hS _ (mem_filter.mp (mem_filter.mp (x i).property).1).1).2.2.1)
        have hsum_deg : ∑ j : Fin M, ((monomEquiv j).val.1 + (monomEquiv j).val.2) = Sdeg := by
          have := Equiv.sum_comp monomEquiv (fun ab : monoms => ab.val.1 + ab.val.2)
          rw [this]
          exact Finset.sum_attach monoms (fun ab => ab.1 + ab.2)
        have habs_le : |AZ.det| ≤ (M.factorial : ℤ) * (2 * (X : ℤ)) ^ Sdeg := by
          rw [← hsum_deg]
          exact det_abs_le_factorial_pow M (by positivity)
            (fun i => (x i).val.1) (fun i => (x i).val.2)
            (fun i => let h := hS _ (mem_filter.mp (mem_filter.mp (x i).property).1).1; ⟨h.1, h.2.1⟩)
            (fun j => (monomEquiv j).val.1) (fun j => (monomEquiv j).val.2)
        have hEne : E ≠ 0 := Nat.pos_iff_ne_zero.mp (by exact hE_pos)
        have hPE_lt : (P : ℤ) ^ E < (p : ℤ) ^ E := by
          have h1 : (P : ℤ) < (p : ℤ) := by exact_mod_cast hp_gt
          exact pow_lt_pow_left₀ h1 (by positivity) hEne
        have habs_lt : |AZ.det| < (p : ℤ) ^ E := lt_of_le_of_lt habs_le (hdet_lt_PE.trans hPE_lt)
        by_contra hne
        have hge : (p : ℤ) ^ E ≤ |AZ.det| := by
          rcases abs_cases AZ.det with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]; exact Int.le_of_dvd (by rw [← h1]; exact abs_pos.mpr hne) hdvd_pE
          · rw [h1]; exact Int.le_of_dvd (by rw [← h1]; exact abs_pos.mpr hne) (dvd_neg.mpr hdvd_pE)
        omega
      have hM_pos : 1 ≤ M := by
        have h2E : 2 * E = M * (M - 1) := h2E_eq
        have hE1 : 1 ≤ E := hE_pos
        by_contra h0
        have hM0 : M = 0 := by omega
        rw [hM0, zero_mul] at h2E
        omega
      obtain ⟨c, hc_ne, hc_van⟩ := exists_nonzero_kernel_of_all_det_zero T M hM_pos ev hall_det0
      let H : ℚ[X][X] := ∑ j : Fin M,
        monomial (monomEquiv j).val.2 (monomial (monomEquiv j).val.1 (c j))
      have hH_coeff : ∀ b a : ℕ, (H.coeff b).coeff a =
          ∑ j : Fin M, if (monomEquiv j).val = (a, b) then c j else 0 := by
        intro b a
        simp only [H, Polynomial.finsetSum_coeff, coeff_monomial]
        refine sum_congr rfl fun j _ => ?_
        by_cases hb : (monomEquiv j).val.2 = b
        · rw [if_pos hb, coeff_monomial]
          by_cases ha : (monomEquiv j).val.1 = a
          · have hpair : (monomEquiv j).val = (a, b) := Prod.ext ha hb
            rw [if_pos ha, if_pos hpair]
          · have hpair : (monomEquiv j).val ≠ (a, b) := fun h => ha (congr_arg Prod.fst h)
            rw [if_neg ha, if_neg hpair]
        · have hpair : (monomEquiv j).val ≠ (a, b) := fun h => hb (congr_arg Prod.snd h)
          rw [if_neg hb, coeff_zero, if_neg hpair]
      have hHne : H ≠ 0 := by
        have hex : ∃ j0 : Fin M, c j0 ≠ 0 := by
          by_contra h0; push Not at h0; exact hc_ne (funext h0)
        obtain ⟨j0, hj0⟩ := hex
        intro h0
        have hc0 := congr_arg (fun P => (P.coeff (monomEquiv j0).val.2).coeff (monomEquiv j0).val.1) h0
        rw [hH_coeff, coeff_zero, coeff_zero] at hc0
        rw [Finset.sum_eq_single j0] at hc0
        · simp at hc0; exact hj0 hc0
        · intro j _ hjne
          have hneq : (monomEquiv j).val ≠ (monomEquiv j0).val := fun h =>
            hjne (monomEquiv.injective (Subtype.ext h))
          simp [hneq]
        · intro h; exact absurd (mem_univ j0) h
      have hHdeg : H.natDegree < d := by
        have hle : H.natDegree ≤ d - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro b hb
          ext a
          rw [hH_coeff, coeff_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hjb : (monomEquiv j).val.2 < d :=
            mem_range.mp (mem_product.mp (mem_filter.mp (monomEquiv j).property).1).2
          have hneq : (monomEquiv j).val ≠ (a, b) := fun h => by
            have := congr_arg Prod.snd h; omega
          simp [hneq]
        omega
      have hHinner : ∀ b : ℕ, (H.coeff b).natDegree ≤ D := by
        intro b
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro a ha
        rw [hH_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hja : (monomEquiv j).val.1 ≤ D := by
          have := mem_range.mp (mem_product.mp (mem_filter.mp (monomEquiv j).property).1).1
          omega
        have hneq : (monomEquiv j).val ≠ (a, b) := fun h => by
          have := congr_arg Prod.fst h; omega
        simp [hneq]
      have hHeval : ∀ pt ∈ T, eval2D (pt.1 : ℚ) (pt.2 : ℚ) H = 0 := by
        intro pt hpt
        have hsum : eval2D (pt.1 : ℚ) (pt.2 : ℚ) H = ∑ j : Fin M, c j * ev pt j := by
          simp only [H, map_sum]
          refine sum_congr rfl fun j _ => ?_
          simp [eval2D, ev]; ring
        rw [hsum]
        exact hc_van pt hpt
      exact resultant_cut_bound G hd2 hGirr hGdeg hGinner hℓ_ne0 hGl H hHne hHdeg hHinner T
        fun pt hpt => ⟨(hS pt (mem_filter.mp (mem_filter.mp hpt).1).1).2.2.1, hHeval pt hpt⟩
    calc Sp.card
        ≤ (activeRes.biUnion fun rs => Sp.filter fun pt => resMod pt = rs).card :=
          Finset.card_le_card hSp_sub
      _ ≤ ∑ rs ∈ activeRes, (Sp.filter fun pt => resMod pt = rs).card := Finset.card_biUnion_le
      _ ≤ ∑ _rs ∈ activeRes, d * (d * D + d * k) := Finset.sum_le_sum hclass_card
      _ = activeRes.card * (d * (d * D + d * k)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (d * p) * (d * (d * D + d * k)) := Nat.mul_le_mul_right _ hactive_card
      _ ≤ (d * (2 ^ L * P)) * (d * (d * D + d * k)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hp_le)
  -- Sum over all p ∈ goodPs
  have hS_nat : S.card ≤ L * d * 2 ^ L * (d * (d * D + d * k)) * P := by
    have hgood_le : goodPs.card ≤ L := by
      rw [← hps_card]; exact Finset.card_filter_le _ _
    calc S.card
        ≤ (goodPs.biUnion fun p => S.filter fun pt => ¬ (p : ℤ) ∣ eval2D pt.1 pt.2 G.derivative).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ p ∈ goodPs, (S.filter fun pt => ¬ (p : ℤ) ∣ eval2D pt.1 pt.2 G.derivative).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ goodPs, d * (2 ^ L * P) * (d * (d * D + d * k)) :=
          Finset.sum_le_sum hprime_fiber
      _ = goodPs.card * (d * (2 ^ L * P) * (d * (d * D + d * k))) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * (d * (2 ^ L * P) * (d * (d * D + d * k))) := Nat.mul_le_mul_right _ hgood_le
      _ = L * d * 2 ^ L * (d * (d * D + d * k)) * P := by ring
  have hS_real : (S.card : ℝ) ≤ ((L * d * 2 ^ L * (d * (d * D + d * k)) : ℕ) : ℝ) * (P : ℝ) := by
    exact_mod_cast hS_nat
  calc (S.card : ℝ)
      ≤ ((L * d * 2 ^ L * (d * (d * D + d * k)) : ℕ) : ℝ) * (P : ℝ) := hS_real
    _ ≤ C_det * (X : ℝ) ^ α := by
        have hC_ge : ((L * d * 2 ^ L * (d * (d * D + d * k)) : ℕ) : ℝ) ≤ C_det := by
          dsimp only [C_det]; push_cast; linarith
        exact mul_le_mul hC_ge hP_le (by positivity) (by positivity)

/-
## Section 7: Final Assembly for k >= 4
-/

/-- Integer polynomial `q_v1(s) = ((s + v1)^k - (s - v1)^k) / 2` in `ℤ[s]`. -/
noncomputable def qPoly (k : ℕ) (v1 : ℤ) : ℤ[X] :=
  ∑ j ∈ (Icc 1 k).filter Odd, C ((Nat.choose k j : ℤ) * v1 ^ j) * X ^ (k - j)

lemma qPoly_two_mul (k : ℕ) (v1 : ℤ) :
    C 2 * qPoly k v1 = (X + C v1) ^ k - (X - C v1) ^ k := by
  have hpow_c : ∀ (c : ℤ) (i : ℕ), ((X + C c : ℤ[X]) ^ k).coeff i =
      if i ≤ k then (Nat.choose k i : ℤ) * c ^ (k - i) else 0 := by
    intro c i
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ j : ℕ, ((X ^ j * (C c) ^ (k - j) * (Nat.choose k j : ℤ[X])).coeff i) =
        if j = i then (Nat.choose k j : ℤ) * c ^ (k - j) else 0 := by
      intro j
      have hcast : X ^ j * (C c) ^ (k - j) * (Nat.choose k j : ℤ[X]) =
          C ((Nat.choose k j : ℤ) * c ^ (k - j)) * X ^ j := by
        rw [← C_pow, ← C_eq_natCast, C_mul]; ring
      rw [hcast, coeff_C_mul_X_pow]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    simp_rw [hterm]
    by_cases hi : i ≤ k
    · rw [if_pos hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (mem_range.mpr (by omega)) hi'
    · rw [if_neg hi, Finset.sum_eq_zero]
      intro j hj; rw [mem_range] at hj; simp [show j ≠ i by omega]
  ext i
  rw [coeff_C_mul, qPoly, Polynomial.finsetSum_coeff, coeff_sub, hpow_c v1 i]
  have hsub_pow : ((X - C v1 : ℤ[X]) ^ k).coeff i =
      if i ≤ k then (Nat.choose k i : ℤ) * (-v1) ^ (k - i) else 0 := by
    simpa [sub_eq_add_neg, C_neg] using hpow_c (-v1) i
  rw [hsub_pow]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hik : i < k
  · rw [if_pos (by omega), if_pos (by omega)]
    by_cases hodd : Odd (k - i)
    · rw [Finset.sum_eq_single (k - i)]
      · have hch : Nat.choose k (k - i) = Nat.choose k i := Nat.choose_symm (by omega)
        rw [if_pos (by omega), hch, hodd.neg_pow]; ring
      · intro j hj hne
        rw [mem_filter, mem_Icc] at hj
        rw [if_neg (by omega)]
      · intro hnot
        exact absurd (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hodd⟩) hnot
    · have heven : Even (k - i) := Nat.not_odd_iff_even.mp hodd
      rw [Finset.sum_eq_zero, mul_zero, heven.neg_pow, sub_self]
      intro j hj
      rw [mem_filter, mem_Icc] at hj
      have hne : i ≠ k - j := fun heq => by
        have : j = k - i := by omega
        exact hodd (this ▸ hj.2)
      rw [if_neg hne]
  · rw [Finset.sum_eq_zero, mul_zero]
    · by_cases heq : i = k
      · subst heq; simp
      · rw [if_neg (by omega), if_neg (by omega), sub_self]
    · intro j hj
      rw [mem_filter, mem_Icc] at hj
      rw [if_neg (by omega)]

lemma qPoly_two_mul_eval (k : ℕ) (v1 s : ℤ) :
    2 * (qPoly k v1).eval s = (s + v1) ^ k - (s - v1) ^ k := by
  have h := congr_arg (Polynomial.eval s) (qPoly_two_mul k v1)
  simpa [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X] using h

lemma qPoly_two_mul_deriv_eval {k : ℕ} (_hk : 1 ≤ k) (v1 s : ℤ) :
    2 * (qPoly k v1).derivative.eval s = (k : ℤ) * ((s + v1) ^ (k - 1) - (s - v1) ^ (k - 1)) := by
  have h := congr_arg (fun p => p.derivative.eval s) (qPoly_two_mul k v1)
  rw [derivative_C_mul, derivative_sub, derivative_pow, derivative_pow,
    derivative_add, derivative_sub, derivative_X, derivative_C, add_zero, sub_zero,
    mul_one, mul_one] at h
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X] at h
  linarith

lemma qPoly_natDegree_leadingCoeff {k : ℕ} (hk : 2 ≤ k) {v1 : ℤ} (hv1 : v1 ≠ 0) :
    (qPoly k v1).natDegree = k - 1 ∧ (qPoly k v1).leadingCoeff = (k : ℤ) * v1 := by
  have hle : (qPoly k v1).natDegree ≤ k - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    unfold qPoly
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [mem_filter, mem_Icc] at hj
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  have hc : (qPoly k v1).coeff (k - 1) = (k : ℤ) * v1 := by
    unfold qPoly
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 1]
    · rw [coeff_C_mul_X_pow, if_pos rfl, Nat.choose_one_right, pow_one]
    · intro j hj hj1
      rw [mem_filter, mem_Icc] at hj
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, odd_one⟩) hnot
  have hne : (qPoly k v1).coeff (k - 1) ≠ 0 := by
    rw [hc]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hv1
  have hdeg : (qPoly k v1).natDegree = k - 1 :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hc]⟩

lemma qPoly_map_rat (k : ℕ) {v1 : ℤ} (hv1 : v1 ≠ 0) :
    (qPoly k v1).map (Int.castRingHom ℚ) =
      C ((v1 : ℚ) ^ k / 2) * (polyPk (R := ℚ) k).comp (C ((v1 : ℚ)⁻¹) * X) := by
  have hv1Q : (v1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv1
  apply mul_left_cancel₀ (C_ne_zero.mpr (two_ne_zero : (2 : ℚ) ≠ 0))
  have hLHS : C (2 : ℚ) * (qPoly k v1).map (Int.castRingHom ℚ) =
      (X + C (v1 : ℚ)) ^ k - (X - C (v1 : ℚ)) ^ k := by
    have h := congr_arg (Polynomial.map (Int.castRingHom ℚ)) (qPoly_two_mul k v1)
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at h
    simpa only [Int.coe_castRingHom, Int.cast_ofNat] using h
  rw [hLHS, ← mul_assoc, ← C_mul, show (2 : ℚ) * ((v1 : ℚ) ^ k / 2) = (v1 : ℚ) ^ k by ring]
  simp only [polyPk, sub_comp, pow_comp, add_comp, X_comp, one_comp]
  rw [mul_sub, C_pow, ← mul_pow, ← mul_pow]
  have h1 : C (v1 : ℚ) * (C (v1 : ℚ)⁻¹ * X + 1) = X + C (v1 : ℚ) := by
    rw [mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hv1Q, C_1, one_mul, mul_one]
  have h2 : C (v1 : ℚ) * (C (v1 : ℚ)⁻¹ * X - 1) = X - C (v1 : ℚ) := by
    rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hv1Q, C_1, one_mul, mul_one]
  rw [h1, h2]

lemma qPoly_deriv_bounds {k X x z : ℕ} (hk : 2 ≤ k) (hx1 : 1 ≤ x) (hxz : x < z) (hzX : z ≤ X) :
    1 ≤ (qPoly k ((z : ℤ) - (x : ℤ))).derivative.eval ((z : ℤ) + (x : ℤ)) ∧
    (qPoly k ((z : ℤ) - (x : ℤ))).derivative.eval ((z : ℤ) + (x : ℤ)) ≤
      (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1) := by
  have h2 := qPoly_two_mul_deriv_eval (by omega : 1 ≤ k) ((z : ℤ) - (x : ℤ)) ((z : ℤ) + (x : ℤ))
  have hs1 : ((z : ℤ) + (x : ℤ)) + ((z : ℤ) - (x : ℤ)) = 2 * (z : ℤ) := by ring
  have hs2 : ((z : ℤ) + (x : ℤ)) - ((z : ℤ) - (x : ℤ)) = 2 * (x : ℤ) := by ring
  rw [hs1, hs2, mul_pow, mul_pow] at h2
  have hpow2 : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hval : (qPoly k ((z : ℤ) - (x : ℤ))).derivative.eval ((z : ℤ) + (x : ℤ)) =
      (k : ℤ) * 2 ^ (k - 2) * ((z : ℤ) ^ (k - 1) - (x : ℤ) ^ (k - 1)) := by
    rw [hpow2] at h2; linarith
  rw [hval]
  have hlt : (x : ℤ) ^ (k - 1) < (z : ℤ) ^ (k - 1) :=
    pow_lt_pow_left₀ (by exact_mod_cast hxz) (by positivity) (by omega)
  have hdiff_ge : 1 ≤ (z : ℤ) ^ (k - 1) - (x : ℤ) ^ (k - 1) := by omega
  have hdiff_le : (z : ℤ) ^ (k - 1) - (x : ℤ) ^ (k - 1) ≤ (X : ℤ) ^ (k - 1) := by
    have hzle : (z : ℤ) ^ (k - 1) ≤ (X : ℤ) ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hzX) (k - 1)
    have hxnn : (0 : ℤ) ≤ (x : ℤ) ^ (k - 1) := by positivity
    omega
  have hc_pos : (1 : ℤ) ≤ (k : ℤ) * 2 ^ (k - 2) := by
    have h1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast (show 1 ≤ k by omega)
    have h2' : (1 : ℤ) ≤ (2 : ℤ) ^ (k - 2) := one_le_pow₀ (by norm_num)
    nlinarith
  exact ⟨by nlinarith, mul_le_mul_of_nonneg_left hdiff_le (by positivity)⟩

/-- Integer polynomial `p(r) = 2^(k-1) * ((a1 r + c1 u2)^k - (a2 r + c2 u2)^k)` in `ℤ[r]`. -/
noncomputable def pPoly (k : ℕ) (a1 a2 c1 c2 u2 : ℤ) : ℤ[X] :=
  C (2 ^ (k - 1) : ℤ) * ((C a1 * X + C (c1 * u2)) ^ k - (C a2 * X + C (c2 * u2)) ^ k)

lemma pPoly_eval (k : ℕ) (a1 a2 c1 c2 u2 r : ℤ) :
    (pPoly k a1 a2 c1 c2 u2).eval r =
      2 ^ (k - 1) * ((a1 * r + c1 * u2) ^ k - (a2 * r + c2 * u2) ^ k) := by
  simp [pPoly]

lemma linear_pow_natDegree_le_and_coeff (a b : ℤ) :
    ∀ n : ℕ, ((C a * X + C b : ℤ[X]) ^ n).natDegree ≤ n ∧
      ((C a * X + C b : ℤ[X]) ^ n).coeff n = a ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hlin_deg : (C a * X + C b : ℤ[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    have hdeg : ((C a * X + C b : ℤ[X]) ^ (n + 1)).natDegree ≤ n + 1 := by
      rw [pow_succ]
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih.1 hlin_deg)
    have hcoeff : ((C a * X + C b : ℤ[X]) ^ (n + 1)).coeff (n + 1) = a ^ (n + 1) := by
      rw [pow_succ, mul_add, coeff_add, coeff_mul_C, ← mul_assoc, coeff_mul_X, coeff_mul_C,
        ih.2, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1),
        zero_mul, add_zero, pow_succ]
    exact ⟨hdeg, hcoeff⟩

lemma pPoly_natDegree_le (k : ℕ) (a1 a2 c1 c2 u2 : ℤ) :
    (pPoly k a1 a2 c1 c2 u2).natDegree ≤ k := by
  unfold pPoly
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [natDegree_C, zero_add]
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (linear_pow_natDegree_le_and_coeff a1 (c1 * u2) k).1
      (linear_pow_natDegree_le_and_coeff a2 (c2 * u2) k).1)

lemma pPoly_coeff_k (k : ℕ) (a1 a2 c1 c2 u2 : ℤ) :
    (pPoly k a1 a2 c1 c2 u2).coeff k = 2 ^ (k - 1) * (a1 ^ k - a2 ^ k) := by
  unfold pPoly
  rw [coeff_C_mul, coeff_sub,
    (linear_pow_natDegree_le_and_coeff a1 (c1 * u2) k).2,
    (linear_pow_natDegree_le_and_coeff a2 (c2 * u2) k).2]

lemma case1_F_irreducible {k : ℕ} (hk : 4 ≤ k) {v1 a1 a2 c1 c2 u2 : ℤ}
    (hv1 : v1 ≠ 0) (hne : a1 ^ k ≠ a2 ^ k) :
    Irreducible (polyMapR (Int.castRingHom ℚ)
      (C (pPoly k a1 a2 c1 c2 u2) - (qPoly k v1).map C)) := by
  let pQ : ℚ[X] := (pPoly k a1 a2 c1 c2 u2).map (Int.castRingHom ℚ)
  let qQ : ℚ[X] := (qPoly k v1).map (Int.castRingHom ℚ)
  have hmap : polyMapR (Int.castRingHom ℚ) (C (pPoly k a1 a2 c1 c2 u2) - (qPoly k v1).map C) =
      C pQ - qQ.map C := by
    change (C (pPoly k a1 a2 c1 c2 u2) - (qPoly k v1).map C).map
      (Polynomial.mapRingHom (Int.castRingHom ℚ)) = C pQ - qQ.map C
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    congr 1
    rw [Polynomial.map_map]
    congr 1; ext x; simp
  rw [hmap]
  have hp_deg : pQ.natDegree = k := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    refine le_antisymm (pPoly_natDegree_le k a1 a2 c1 c2 u2) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [pPoly_coeff_k]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (sub_ne_zero.mpr hne)
  have hq_deg : qQ.natDegree = k - 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact (qPoly_natDegree_leadingCoeff (by omega) hv1).1
  have hcop : Nat.Coprime k (k - 1) := by
    have h1 : k = (k - 1) + 1 := by omega
    rw [h1]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact ehrenfeucht_irreducible pQ qQ (by omega) (by omega) hcop hp_deg hq_deg

lemma case2_F_eq_affine {k : ℕ} (hk : 4 ≤ k) {v1 a1 c1 c2 u2 ε0 : ℤ}
    (hv1 : v1 ≠ 0) (ha1 : a1 ≠ 0) (hε2 : ε0 ^ 2 = 1) (hεk : ε0 ^ k = 1)
    (hc : u2 * (c1 - ε0 * c2) ≠ 0) :
    let c : ℤ := u2 * (c1 - ε0 * c2)
    let α : ℚ := 2 * (a1 : ℚ) / (c : ℚ)
    let β : ℚ := ((c1 + ε0 * c2) * u2 : ℚ) / (c : ℚ)
    let γ : ℚ := ((v1 : ℚ))⁻¹
    let lamQ : ℚ := ((v1 : ℚ) / (c : ℚ)) ^ k
    polyMapR (Int.castRingHom ℚ) (C (pPoly k a1 (ε0 * a1) c1 c2 u2) - (qPoly k v1).map C) =
      C (C ((c : ℚ) ^ k / 2)) *
        affineEquivBiv α β γ
          (div_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr ha1)) (Int.cast_ne_zero.mpr hc))
          (inv_ne_zero (Int.cast_ne_zero.mpr hv1))
          (C (polyPk (R := ℚ) k) - C (C lamQ) * (polyPk (R := ℚ) k).map C) := by
  intro c α β γ lamQ
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hv1Q : (v1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv1
  have hα : α ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr ha1)) hcQ
  have hγ : γ ≠ 0 := inv_ne_zero hv1Q
  have hmap : polyMapR (Int.castRingHom ℚ)
      (C (pPoly k a1 (ε0 * a1) c1 c2 u2) - (qPoly k v1).map C) =
      C ((pPoly k a1 (ε0 * a1) c1 c2 u2).map (Int.castRingHom ℚ)) -
        ((qPoly k v1).map (Int.castRingHom ℚ)).map C := by
    change (C (pPoly k a1 (ε0 * a1) c1 c2 u2) - (qPoly k v1).map C).map
      (Polynomial.mapRingHom (Int.castRingHom ℚ)) = _
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    congr 1
    rw [Polynomial.map_map]
    congr 1; ext x; simp
  have haff : affineEquivBiv α β γ hα hγ
      (C (polyPk (R := ℚ) k) - C (C lamQ) * (polyPk (R := ℚ) k).map C) =
      C ((polyPk (R := ℚ) k).comp (C α * X + C β)) -
        C (C lamQ) * ((polyPk (R := ℚ) k).comp (C γ * X)).map C := by
    change affineHomBiv α β γ _ = _
    rw [map_sub, map_mul, affineHomBiv_C, affineHomBiv_C, Polynomial.C_comp, affineHomBiv_map_C]
  rw [hmap, haff, mul_sub]
  congr 1
  · rw [← C_mul]
    congr 1
    apply mul_left_cancel₀ (C_ne_zero.mpr (two_ne_zero : (2 : ℚ) ≠ 0))
    rw [← mul_assoc, ← C_mul, show (2 : ℚ) * ((c : ℚ) ^ k / 2) = (c : ℚ) ^ k by ring]
    have hLHS : C (2 : ℚ) * (pPoly k a1 (ε0 * a1) c1 c2 u2).map (Int.castRingHom ℚ) =
        C ((2 : ℚ) ^ k) * ((C (a1 : ℚ) * X + C ((c1 * u2 : ℤ) : ℚ)) ^ k -
          (C ((ε0 * a1 : ℤ) : ℚ) * X + C ((c2 * u2 : ℤ) : ℚ)) ^ k) := by
      simp only [pPoly, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
        Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Int.coe_castRingHom]
      rw [← mul_assoc, ← C_mul]
      have h2k : (2 : ℚ) * ((2 ^ (k - 1) : ℤ) : ℚ) = (2 : ℚ) ^ k := by
        push_cast; conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [h2k]
    rw [hLHS]
    simp only [polyPk, sub_comp, pow_comp, add_comp, X_comp, one_comp]
    rw [mul_sub, mul_sub, C_pow, C_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
    have h1 : C (c : ℚ) * (C α * X + C β + 1) =
        C (2 : ℚ) * (C (a1 : ℚ) * X + C ((c1 * u2 : ℤ) : ℚ)) := by
      have hcα : (c : ℚ) * α = 2 * (a1 : ℚ) := by dsimp only [α]; field_simp [hcQ]
      have hcβ1 : (c : ℚ) * (β + 1) = 2 * ((c1 * u2 : ℤ) : ℚ) := by
        dsimp only [β]
        rw [mul_add, mul_one, mul_div_cancel₀ _ hcQ]
        dsimp only [c]; push_cast; ring
      rw [show C α * X + C β + 1 = C α * X + C (β + 1) by rw [C_add, C_1, add_assoc],
        mul_add, mul_add, ← mul_assoc, ← C_mul, ← C_mul, ← mul_assoc, ← C_mul, ← C_mul, hcα, hcβ1]
    have h2 : C (c : ℚ) * (C α * X + C β - 1) =
        C (2 * (ε0 : ℚ)) * (C ((ε0 * a1 : ℤ) : ℚ) * X + C ((c2 * u2 : ℤ) : ℚ)) := by
      have hε2Q : (ε0 : ℚ) ^ 2 = 1 := by exact_mod_cast hε2
      have hcα : (c : ℚ) * α = (2 * (ε0 : ℚ)) * ((ε0 * a1 : ℤ) : ℚ) := by
        dsimp only [α]; rw [mul_div_cancel₀ _ hcQ]; push_cast
        linear_combination -2 * (a1 : ℚ) * hε2Q
      have hcβ2 : (c : ℚ) * (β - 1) = (2 * (ε0 : ℚ)) * ((c2 * u2 : ℤ) : ℚ) := by
        dsimp only [β]
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hcQ]
        dsimp only [c]; push_cast; ring
      rw [show C α * X + C β - 1 = C α * X + C (β - 1) by rw [C_sub, C_1, add_sub_assoc],
        mul_add, mul_add, ← mul_assoc, ← C_mul, ← C_mul, ← mul_assoc, ← C_mul, ← C_mul, hcα, hcβ2]
    rw [h1, h2]
    congr 1
    rw [mul_pow, mul_pow, ← C_pow, ← C_pow]
    have hεkQ : (2 * (ε0 : ℚ)) ^ k = (2 : ℚ) ^ k := by
      rw [mul_pow, show (ε0 : ℚ) ^ k = 1 by exact_mod_cast hεk, mul_one]
    rw [hεkQ]
  · rw [qPoly_map_rat k hv1, Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    dsimp only [lamQ]
    rw [div_pow]; field_simp [hcQ]

/-- Uniform determinant-method bound across all `d ∈ [2, k - 1]`. -/
lemma square_box_det_uniform (k : ℕ) (hk : 4 ≤ k) :
    ∃ C_det : ℝ, 0 < C_det ∧ ∃ X0 : ℕ, 1 ≤ X0 ∧
      ∀ d : ℕ, 2 ≤ d → d ≤ k - 1 →
        ∀ X : ℕ, X0 ≤ X →
          ∀ G : ℤ[X][X],
            Irreducible (polyMapR (Int.castRingHom ℚ) G) →
            G.natDegree = d →
            (∀ b : ℕ, (G.coeff b).natDegree ≤ k) →
            (∃ ℓ : ℤ, 1 ≤ |ℓ| ∧ |ℓ| ≤ (k : ℤ) * (X : ℤ) ∧ G.leadingCoeff = C ℓ) →
            ∀ S : Finset (ℤ × ℤ),
              (∀ pt ∈ S, |pt.1| ≤ 2 * (X : ℤ) ∧ |pt.2| ≤ 2 * (X : ℤ) ∧
                eval2D pt.1 pt.2 G = 0 ∧
                1 ≤ |eval2D pt.1 pt.2 G.derivative| ∧
                |eval2D pt.1 pt.2 G.derivative| ≤ (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1)) →
              (S.card : ℝ) ≤ C_det * (X : ℝ) ^ ((1 : ℝ) / (d : ℝ) + 1 / 20) := by
  let C_of : ℕ → ℝ := fun d =>
    if h : 2 ≤ d ∧ d ≤ k - 1 then Classical.choose (square_box_det_method k d hk h.1 h.2) else 0
  let X0_of : ℕ → ℕ := fun d =>
    if h : 2 ≤ d ∧ d ≤ k - 1 then
      Classical.choose (Classical.choose_spec (square_box_det_method k d hk h.1 h.2)).2
    else 1
  have hC_pos : ∀ d : ℕ, 2 ≤ d → d ≤ k - 1 → 0 < C_of d := fun d h1 h2 => by
    dsimp only [C_of]; rw [dif_pos ⟨h1, h2⟩]
    exact (Classical.choose_spec (square_box_det_method k d hk h1 h2)).1
  have hC_nn : ∀ d ∈ Icc 2 (k - 1), 0 ≤ C_of d := fun d hd => by
    rw [mem_Icc] at hd; exact (hC_pos d hd.1 hd.2).le
  let C_det : ℝ := 1 + ∑ d ∈ Icc 2 (k - 1), C_of d
  let X0 : ℕ := max 1 ((Icc 2 (k - 1)).sup X0_of)
  have hC_det_pos : 0 < C_det := by
    have : 0 ≤ ∑ d ∈ Icc 2 (k - 1), C_of d := Finset.sum_nonneg hC_nn
    dsimp only [C_det]; linarith
  refine ⟨C_det, hC_det_pos, X0, le_max_left _ _, fun d hd2 hdk X hX G hGirr hGdeg hGinner hGl S hS => ?_⟩
  have hspec := Classical.choose_spec
    (Classical.choose_spec (square_box_det_method k d hk hd2 hdk)).2
  have hX_ge : X0_of d ≤ X := by
    have hmem : d ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨hd2, hdk⟩
    exact le_trans (le_trans (Finset.le_sup (f := X0_of) hmem) (le_max_right 1 _)) hX
  have hX_ge' : Classical.choose (Classical.choose_spec (square_box_det_method k d hk hd2 hdk)).2 ≤ X := by
    dsimp only [X0_of] at hX_ge; rwa [dif_pos ⟨hd2, hdk⟩] at hX_ge
  have hbd := hspec.2 X hX_ge' G hGirr hGdeg hGinner hGl S hS
  have hC_le : Classical.choose (square_box_det_method k d hk hd2 hdk) ≤ C_det := by
    have hmem : d ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨hd2, hdk⟩
    have hle1 : C_of d ≤ ∑ d' ∈ Icc 2 (k - 1), C_of d' := Finset.single_le_sum hC_nn hmem
    dsimp only [C_of] at hle1; rw [dif_pos ⟨hd2, hdk⟩] at hle1
    dsimp only [C_det]; linarith
  exact hbd.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))

/-- Case 2 fiber bound: handles both Subcase 2a (non-critical `λ`, irreducible of degree `k - 1`)
and Subcase 2b (critical `λ`, factored into irreducible components of degree `2 ≤ d_i ≤ k - 1`). -/
lemma case2_fiber_bound {k X : ℕ} (hk : 4 ≤ k) (hX1 : 1 ≤ X)
    {C_det : ℝ} (hC_det : 0 < C_det)
    (hdet : ∀ d : ℕ, 2 ≤ d → d ≤ k - 1 →
      ∀ G : ℤ[X][X],
        Irreducible (polyMapR (Int.castRingHom ℚ) G) →
        G.natDegree = d →
        (∀ b : ℕ, (G.coeff b).natDegree ≤ k) →
        (∃ ℓ : ℤ, 1 ≤ |ℓ| ∧ |ℓ| ≤ (k : ℤ) * (X : ℤ) ∧ G.leadingCoeff = C ℓ) →
        ∀ S : Finset (ℤ × ℤ),
          (∀ pt ∈ S, |pt.1| ≤ 2 * (X : ℤ) ∧ |pt.2| ≤ 2 * (X : ℤ) ∧
            eval2D pt.1 pt.2 G = 0 ∧
            1 ≤ |eval2D pt.1 pt.2 G.derivative| ∧
            |eval2D pt.1 pt.2 G.derivative| ≤ (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1)) →
          (S.card : ℝ) ≤ C_det * (X : ℝ) ^ ((1 : ℝ) / (d : ℝ) + 1 / 20))
    {v1 a1 c1 c2 u2 ε0 : ℤ}
    (hv1_pos : 1 ≤ v1) (hv1_le : v1 ≤ (X : ℤ)) (ha1 : a1 ≠ 0)
    (hε2 : ε0 ^ 2 = 1) (hεk : ε0 ^ k = 1)
    (hc_pos : 1 ≤ u2 * (c1 - ε0 * c2)) (hc_ne : u2 * (c1 - ε0 * c2) ≠ v1)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ pt ∈ S, |pt.1| ≤ 2 * (X : ℤ) ∧ |pt.2| ≤ 2 * (X : ℤ) ∧
      eval2D pt.1 pt.2 (C (pPoly k a1 (ε0 * a1) c1 c2 u2) - (qPoly k v1).map C) = 0 ∧
      1 ≤ |eval2D pt.1 pt.2 (C (pPoly k a1 (ε0 * a1) c1 c2 u2) - (qPoly k v1).map C).derivative| ∧
      |eval2D pt.1 pt.2 (C (pPoly k a1 (ε0 * a1) c1 c2 u2) - (qPoly k v1).map C).derivative| ≤
        (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1)) :
    (S.card : ℝ) ≤
      if ((((v1 : ℚ) / ((u2 * (c1 - ε0 * c2) : ℤ) : ℚ)) ^ k : ℚ) : ℂ) ∉ critRatios k
      then C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20)
      else (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / (2 : ℝ) + 1 / 20) := by
  set c : ℤ := u2 * (c1 - ε0 * c2)
  set F : ℤ[X][X] := C (pPoly k a1 (ε0 * a1) c1 c2 u2) - (qPoly k v1).map C
  have hv1_ne : v1 ≠ 0 := by omega
  have hc_ne0 : c ≠ 0 := by omega
  have hq_info := qPoly_natDegree_leadingCoeff (by omega : 2 ≤ k) hv1_ne
  have hp_deg_le : (pPoly k a1 (ε0 * a1) c1 c2 u2).natDegree ≤ k - 1 := by
    have hle := pPoly_natDegree_le k a1 (ε0 * a1) c1 c2 u2
    have hck : (pPoly k a1 (ε0 * a1) c1 c2 u2).coeff k = 0 := by
      rw [pPoly_coeff_k, mul_pow, hεk, one_mul, sub_self, mul_zero]
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hck
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hF_tdeg_le : tdeg F ≤ k - 1 := by
    rw [tdeg_le_iff]; intro b a hne
    simp only [F, coeff_sub, coeff_C, coeff_map] at hne
    by_cases hb0 : b = 0
    · subst hb0; simp only [↓reduceIte] at hne
      by_cases ha0 : a = 0; · omega
      rw [if_neg ha0, sub_zero] at hne
      have := Polynomial.le_natDegree_of_ne_zero hne; omega
    · rw [if_neg hb0, coeff_zero, zero_sub, neg_ne_zero] at hne
      by_cases ha0 : a = 0
      · subst ha0; rw [if_pos rfl] at hne
        have := Polynomial.le_natDegree_of_ne_zero hne; omega
      · simp [ha0] at hne
  have hF_lc_val : F.coeff (k - 1) = C (-(k : ℤ) * v1) := by
    ext a
    simp only [F, coeff_sub, coeff_C, show k - 1 ≠ 0 by omega, ↓reduceIte, zero_sub, coeff_map,
      coeff_neg]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte]
      rw [← hq_info.1, ← Polynomial.leadingCoeff, hq_info.2]; ring
    · simp [ha0]
  have hF_lc_ne : (-(k : ℤ) * v1) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hv1_ne
  have hF_deg : F.natDegree = k - 1 :=
    le_antisymm ((natDegree_le_tdeg F).trans hF_tdeg_le)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hF_lc_val]; exact C_ne_zero.mpr hF_lc_ne))
  have hF_tdeg : tdeg F = k - 1 := le_antisymm hF_tdeg_le (hF_deg ▸ natDegree_le_tdeg F)
  have hF_lc : F.leadingCoeff = C (-(k : ℤ) * v1) := by
    rw [Polynomial.leadingCoeff, hF_deg, hF_lc_val]
  have hF_ell_bnds : 1 ≤ |-(k : ℤ) * v1| ∧ |-(k : ℤ) * v1| ≤ (k : ℤ) * (X : ℤ) := by
    have habs : |-(k : ℤ) * v1| = (k : ℤ) * v1 := by
      rw [neg_mul, abs_neg, abs_of_pos (by nlinarith)]
    rw [habs]
    exact ⟨by nlinarith, mul_le_mul_of_nonneg_left hv1_le (by positivity)⟩
  set lamQ : ℚ := ((v1 : ℚ) / (c : ℚ)) ^ k
  have hlamQ_pos : 0 < lamQ := pow_pos (div_pos (by exact_mod_cast (by omega : 0 < v1))
    (by exact_mod_cast (by omega : 0 < c))) k
  have hlamQ_ne1 : lamQ ≠ 1 := by
    intro h1
    have hv_pos : (0 : ℚ) < (v1 : ℚ) := by exact_mod_cast (by omega : 0 < v1)
    have hc_posQ : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : 0 < c)
    have hdiv_pos : 0 < (v1 : ℚ) / (c : ℚ) := div_pos hv_pos hc_posQ
    have hne_div : (v1 : ℚ) / (c : ℚ) ≠ 1 := by
      intro h; apply hc_ne
      have : (v1 : ℚ) = (c : ℚ) := (div_eq_one_iff_eq hc_posQ.ne').mp h
      exact (Int.cast_injective (α := ℚ) this).symm
    rcases lt_or_gt_of_ne hne_div with hlt | hgt
    · have : ((v1 : ℚ) / (c : ℚ)) ^ k < 1 ^ k := pow_lt_pow_left₀ hlt hdiv_pos.le (by omega)
      rw [one_pow] at this; exact this.ne h1
    · have : (1 : ℚ) ^ k < ((v1 : ℚ) / (c : ℚ)) ^ k := pow_lt_pow_left₀ hgt zero_le_one (by omega)
      rw [one_pow] at this; exact this.ne' h1
  let α : ℚ := 2 * (a1 : ℚ) / (c : ℚ)
  let β : ℚ := ((c1 + ε0 * c2) * u2 : ℚ) / (c : ℚ)
  let γ : ℚ := ((v1 : ℚ))⁻¹
  have hα : α ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr ha1))
    (Int.cast_ne_zero.mpr hc_ne0)
  have hγ : γ ≠ 0 := inv_ne_zero (Int.cast_ne_zero.mpr hv1_ne)
  have hF_aff := case2_F_eq_affine hk hv1_ne ha1 hε2 hεk hc_ne0
  set e := affineEquivBiv α β γ hα hγ
  set Hlam : ℚ[X][X] := C (polyPk (R := ℚ) k) - C (C lamQ) * (polyPk (R := ℚ) k).map C
  have hunit_c : IsUnit (C (C ((c : ℚ) ^ k / 2)) : ℚ[X][X]) :=
    isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit (div_ne_zero (pow_ne_zero k (Int.cast_ne_zero.mpr hc_ne0)) two_ne_zero)))
  by_cases hnot_crit : ((lamQ : ℚ) : ℂ) ∉ critRatios k
  · rw [if_pos hnot_crit]
    -- Subcase 2a: F is irreducible over ℚ of s-degree k - 1
    have hHirr : Irreducible Hlam := Hlam_irreducible_rat hk hlamQ_pos.ne' hnot_crit
    have hFirr : Irreducible (polyMapR (Int.castRingHom ℚ) F) := by
      rw [hF_aff]
      exact (associated_unit_mul_left (e Hlam) _ hunit_c).symm.irreducible
        ((affineEquivBiv_irreducible_iff α β γ hα hγ Hlam).mpr hHirr)
    have hFinner : ∀ b : ℕ, (F.coeff b).natDegree ≤ k := fun b => by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro a ha
      by_contra hne; have := coeff_ne_zero_add_le_tdeg hne; omega
    exact hdet (k - 1) (by omega) le_rfl F hFirr hF_deg hFinner
      ⟨-(k : ℤ) * v1, hF_ell_bnds.1, hF_ell_bnds.2, hF_lc⟩ S hS
  · rw [if_neg hnot_crit]
    -- Subcase 2b: factor F = C (C c0) * L.prod and apply determinant method to each G ∈ L
    obtain ⟨c0, L, hc0, hFL, hLprop⟩ := factor_int_biv_of_const_lc F (by omega) hF_lc_ne hF_lc
    have hcover : S ⊆ L.toFinset.biUnion fun G => S.filter fun pt => eval2D pt.1 pt.2 G = 0 := by
      intro pt hpt
      have hF0 : eval2D pt.1 pt.2 F = 0 := (hS pt hpt).2.2.1
      rw [hFL, map_mul, map_list_prod] at hF0
      have hc0_ev : eval2D pt.1 pt.2 (C (C c0)) = c0 := by simp [eval2D]
      rw [hc0_ev] at hF0
      have hprod0 : (L.map (eval2D pt.1 pt.2)).prod = 0 := (mul_eq_zero.mp hF0).resolve_left hc0
      obtain ⟨G, hGL, hG0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hprod0)
      exact mem_biUnion.mpr ⟨G, List.mem_toFinset.mpr hGL, mem_filter.mpr ⟨hpt, hG0⟩⟩
    have hL_len : L.length ≤ k - 1 := by
      have hdeg_sum : ∀ (M : List (ℤ[X][X])), (∀ G ∈ M, 1 ≤ G.natDegree) →
          M.length ≤ M.prod.natDegree := by
        intro M
        induction M with
        | nil => intro _; simp
        | cons G M ih =>
          intro hM
          have hG1 : 1 ≤ G.natDegree := hM G (List.mem_cons_self)
          have hGne : G ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hG1; omega
          have hMne : M.prod ≠ 0 := by
            intro h0
            have h0mem : (0 : ℤ[X][X]) ∈ M := List.prod_eq_zero_iff.mp h0
            have := hM 0 (List.mem_cons_of_mem G h0mem)
            rw [natDegree_zero] at this; omega
          rw [List.length_cons, List.prod_cons, Polynomial.natDegree_mul hGne hMne]
          have := ih (fun G' hG' => hM G' (List.mem_cons_of_mem G hG'))
          omega
      have hFprod_deg : L.prod.natDegree = k - 1 := by
        have h1 : F.natDegree = (C (C c0) * L.prod).natDegree := congr_arg Polynomial.natDegree hFL
        have hc0ne : (C (C c0) : ℤ[X][X]) ≠ 0 := C_ne_zero.mpr (C_ne_zero.mpr hc0)
        have hLne : L.prod ≠ 0 := fun h0 => by rw [h0, mul_zero, natDegree_zero] at h1; omega
        rw [hF_deg, Polynomial.natDegree_mul hc0ne hLne, natDegree_C, zero_add] at h1
        exact h1.symm
      rw [← hFprod_deg]
      exact hdeg_sum L fun G hG => (hLprop G hG).2.1
    have hG_bound : ∀ G ∈ L.toFinset,
        ((S.filter fun pt => eval2D pt.1 pt.2 G = 0).card : ℝ) ≤
          C_det * (X : ℝ) ^ ((1 : ℝ) / (2 : ℝ) + 1 / 20) := by
      intro G hGmem
      have hGL : G ∈ L := List.mem_toFinset.mp hGmem
      obtain ⟨hGirr, hGdeg1, ℓG, hℓG_ne, hGlc⟩ := hLprop G hGL
      have hdvdF : G ∣ F := by
        rw [hFL]; exact dvd_mul_of_dvd_right (List.dvd_prod hGL) _
      obtain ⟨R, hGR⟩ := hdvdF
      have hFne : F ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hF_deg; omega
      have hGne : G ≠ 0 := fun h0 => hFne (by rw [hGR, h0, zero_mul])
      have hRne : R ≠ 0 := fun h0 => hFne (by rw [hGR, h0, mul_zero])
      have hdeg_sum : G.natDegree + R.natDegree = k - 1 := by
        rw [← Polynomial.natDegree_mul hGne hRne, ← hGR, hF_deg]
      have htdeg_sum : tdeg G + tdeg R = k - 1 := by
        rw [← tdeg_mul hGne hRne, ← hGR, hF_tdeg]
      have hGdeg_eq_tdeg : G.natDegree = tdeg G := by
        have := natDegree_le_tdeg G; have := natDegree_le_tdeg R; omega
      -- Show tdeg G ≠ 1 via Hlam_no_linear_factor
      have htdeg_ne1 : tdeg G ≠ 1 := by
        intro ht1
        let GQ : ℚ[X][X] := polyMapR (Int.castRingHom ℚ) G
        have htGQ : tdeg GQ = 1 := by
          refine le_antisymm ?_ ?_
          · rw [tdeg_le_iff]; intro b a hne
            rw [polyMapR_coeff_coeff] at hne
            have hneZ : (G.coeff b).coeff a ≠ 0 := fun h0 => hne (by simp [h0])
            have := coeff_ne_zero_add_le_tdeg hneZ; omega
          · rw [← ht1, tdeg_le_iff]; intro b a hne
            apply coeff_ne_zero_add_le_tdeg (F := GQ)
            rw [polyMapR_coeff_coeff]; exact Int.cast_ne_zero.mpr hne
        have hGQ_dvd_FQ : GQ ∣ polyMapR (Int.castRingHom ℚ) F := ⟨polyMapR (Int.castRingHom ℚ) R, by
          rw [hGR, map_mul]⟩
        rw [hF_aff] at hGQ_dvd_FQ
        have hGQ_dvd_eH : GQ ∣ e Hlam := by
          obtain ⟨u, hu⟩ := hunit_c.exists_left_inv
          obtain ⟨Q, hQ⟩ := hGQ_dvd_FQ
          have heq : e Hlam = GQ * (u * Q) := by
            calc e Hlam = u * (C (C ((c : ℚ) ^ k / 2)) * e Hlam) := by
                  rw [← mul_assoc, hu, one_mul]
              _ = u * (GQ * Q) := by rw [hQ]
              _ = GQ * (u * Q) := by ring
          exact ⟨u * Q, heq⟩
        have hesymm_dvd : e.symm GQ ∣ Hlam := by
          obtain ⟨Q, hQ⟩ := hGQ_dvd_eH
          refine ⟨e.symm Q, ?_⟩
          have h := congr_arg e.symm hQ
          rw [e.symm_apply_apply, map_mul] at h; exact h
        have hne1 := Hlam_no_linear_factor hk hlamQ_pos hlamQ_ne1 hesymm_dvd
        have ht_eq : tdeg (e.symm GQ) = tdeg GQ := by
          have h := affineEquivBiv_tdeg α β γ hα hγ (e.symm GQ)
          rw [e.apply_symm_apply] at h
          exact h.symm
        omega
      have hGdeg2 : 2 ≤ G.natDegree := by omega
      have hGdeg_le : G.natDegree ≤ k - 1 := by omega
      have hGinner : ∀ b : ℕ, (G.coeff b).natDegree ≤ k := fun b => by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro a ha
        by_contra hne; have := coeff_ne_zero_add_le_tdeg hne; omega
      have hℓG_bnds : 1 ≤ |ℓG| ∧ |ℓG| ≤ (k : ℤ) * (X : ℤ) := by
        have hlc_eq : C (-(k : ℤ) * v1) = C ℓG * R.leadingCoeff := by
          rw [← hF_lc, hGR, Polynomial.leadingCoeff_mul, hGlc]
        have hc0_eq := congr_arg (fun p => p.coeff 0) hlc_eq
        rw [coeff_C_zero, coeff_C_mul] at hc0_eq
        have hdvd_ell : ℓG ∣ -(k : ℤ) * v1 := ⟨R.leadingCoeff.coeff 0, hc0_eq⟩
        have hle_abs : |ℓG| ≤ |-(k : ℤ) * v1| := by
          rcases abs_cases (-(k : ℤ) * v1) with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]
            rcases abs_cases ℓG with ⟨h2, _⟩ | ⟨h2, _⟩
            · rw [h2]; exact Int.le_of_dvd (by rw [← h1]; exact abs_pos.mpr hF_lc_ne) hdvd_ell
            · rw [h2]; exact Int.le_of_dvd (by rw [← h1]; exact abs_pos.mpr hF_lc_ne) (neg_dvd.mpr hdvd_ell)
          · rw [h1]
            rcases abs_cases ℓG with ⟨h2, _⟩ | ⟨h2, _⟩
            · rw [h2]; exact Int.le_of_dvd (by rw [← h1]; exact abs_pos.mpr hF_lc_ne) (dvd_neg.mpr hdvd_ell)
            · rw [h2]; exact Int.le_of_dvd (by rw [← h1]; exact abs_pos.mpr hF_lc_ne) (neg_dvd.mpr (dvd_neg.mpr hdvd_ell))
        exact ⟨by have : 0 < |ℓG| := abs_pos.mpr hℓG_ne; omega, hle_abs.trans hF_ell_bnds.2⟩
      have hSG : ∀ pt ∈ S.filter (fun pt => eval2D pt.1 pt.2 G = 0),
          |pt.1| ≤ 2 * (X : ℤ) ∧ |pt.2| ≤ 2 * (X : ℤ) ∧
          eval2D pt.1 pt.2 G = 0 ∧
          1 ≤ |eval2D pt.1 pt.2 G.derivative| ∧
          |eval2D pt.1 pt.2 G.derivative| ≤ (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1) := by
        intro pt hpt
        rw [mem_filter] at hpt
        have hptS := hS pt hpt.1
        have hder_eq : eval2D pt.1 pt.2 F.derivative =
            eval2D pt.1 pt.2 G.derivative * eval2D pt.1 pt.2 R := by
          have h := congr_arg (fun P => eval2D pt.1 pt.2 P.derivative) hGR
          rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, hpt.2, zero_mul, add_zero] at h
          exact h
        have hFder_ne : eval2D pt.1 pt.2 F.derivative ≠ 0 := fun h0 => by
          have := hptS.2.2.2.1; rw [h0, abs_zero] at this; linarith
        have hGder_ne : eval2D pt.1 pt.2 G.derivative ≠ 0 := fun h0 =>
          hFder_ne (by rw [hder_eq, h0, zero_mul])
        have hdvd_der : eval2D pt.1 pt.2 G.derivative ∣ eval2D pt.1 pt.2 F.derivative :=
          ⟨eval2D pt.1 pt.2 R, hder_eq⟩
        have hGder_le : |eval2D pt.1 pt.2 G.derivative| ≤ |eval2D pt.1 pt.2 F.derivative| := by
          rcases abs_cases (eval2D pt.1 pt.2 F.derivative) with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]
            rcases abs_cases (eval2D pt.1 pt.2 G.derivative) with ⟨h2, _⟩ | ⟨h2, _⟩
            · rw [h2]; exact Int.le_of_dvd (by rw [← h1]; exact abs_pos.mpr hFder_ne) hdvd_der
            · rw [h2]; exact Int.le_of_dvd (by rw [← h1]; exact abs_pos.mpr hFder_ne) (neg_dvd.mpr hdvd_der)
          · rw [h1]
            rcases abs_cases (eval2D pt.1 pt.2 G.derivative) with ⟨h2, _⟩ | ⟨h2, _⟩
            · rw [h2]; exact Int.le_of_dvd (by rw [← h1]; exact abs_pos.mpr hFder_ne) (dvd_neg.mpr hdvd_der)
            · rw [h2]; exact Int.le_of_dvd (by rw [← h1]; exact abs_pos.mpr hFder_ne)
                (neg_dvd.mpr (dvd_neg.mpr hdvd_der))
        exact ⟨hptS.1, hptS.2.1, hpt.2, by have := abs_pos.mpr hGder_ne; omega,
          hGder_le.trans hptS.2.2.2.2⟩
      have hbd := hdet G.natDegree hGdeg2 hGdeg_le G hGirr rfl hGinner
        ⟨ℓG, hℓG_bnds.1, hℓG_bnds.2, hGlc⟩ (S.filter fun pt => eval2D pt.1 pt.2 G = 0) hSG
      have hexp_le : (1 : ℝ) / (G.natDegree : ℝ) + 1 / 20 ≤ (1 : ℝ) / (2 : ℝ) + 1 / 20 := by
        have h2le : (2 : ℝ) ≤ (G.natDegree : ℝ) := by exact_mod_cast hGdeg2
        have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2le
        linarith
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
      exact hbd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_le) hC_det.le)
    have hcard_le : (S.card : ℝ) ≤
        ∑ G ∈ L.toFinset, ((S.filter fun pt => eval2D pt.1 pt.2 G = 0).card : ℝ) := by
      have hnat : S.card ≤ ∑ G ∈ L.toFinset, (S.filter fun pt => eval2D pt.1 pt.2 G = 0).card :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    calc (S.card : ℝ)
        ≤ ∑ G ∈ L.toFinset, ((S.filter fun pt => eval2D pt.1 pt.2 G = 0).card : ℝ) := hcard_le
      _ ≤ ∑ _G ∈ L.toFinset, C_det * (X : ℝ) ^ ((1 : ℝ) / (2 : ℝ) + 1 / 20) :=
          Finset.sum_le_sum hG_bound
      _ = (L.toFinset.card : ℝ) * (C_det * (X : ℝ) ^ ((1 : ℝ) / (2 : ℝ) + 1 / 20)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (C_det * (X : ℝ) ^ ((1 : ℝ) / (2 : ℝ) + 1 / 20)) := by
          have hcard : (L.toFinset.card : ℝ) ≤ (k : ℝ) := by
            have : L.toFinset.card ≤ k := (List.toFinset_card_le L).trans (by omega)
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / (2 : ℝ) + 1 / 20) := (mul_assoc _ _ _).symm

/-- Map a fixed `u2`-fiber injectively into integer roots `(r, z + x)` of
`F(r, s) = pPoly(r) - qPoly(s)` with controlled box and `s`-derivative bounds. -/
lemma lam_fiber_map_to_pts {k X v1 : ℕ} (hk : 4 ≤ k)
    (a1 a2 c1 c2 u2 : ℤ) (Q : Finset (ℕ × ℕ × ℕ × ℕ))
    (hQ : ∀ q ∈ Q, (q ∈ Nontriv k X ∧ q.2.2.1 - q.1 = v1) ∧
      ∃ r : ℤ, |r| ≤ 2 * (X : ℤ) ∧
        (q.2.2.2 : ℤ) = r * a1 + u2 * c1 ∧ (q.2.1 : ℤ) = r * a2 + u2 * c2) :
    ∃ S_pts : Finset (ℤ × ℤ), Q.card ≤ S_pts.card ∧
      ∀ pt ∈ S_pts, |pt.1| ≤ 2 * (X : ℤ) ∧ |pt.2| ≤ 2 * (X : ℤ) ∧
        eval2D pt.1 pt.2 (C (pPoly k a1 a2 c1 c2 u2) - (qPoly k (v1 : ℤ)).map C) = 0 ∧
        1 ≤ |eval2D pt.1 pt.2 (C (pPoly k a1 a2 c1 c2 u2) - (qPoly k (v1 : ℤ)).map C).derivative| ∧
        |eval2D pt.1 pt.2 (C (pPoly k a1 a2 c1 c2 u2) - (qPoly k (v1 : ℤ)).map C).derivative| ≤
          (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1) := by
  classical
  let rOf : ℕ × ℕ × ℕ × ℕ → ℤ := fun q =>
    if h : ∃ r : ℤ, |r| ≤ 2 * (X : ℤ) ∧ (q.2.2.2 : ℤ) = r * a1 + u2 * c1 ∧
        (q.2.1 : ℤ) = r * a2 + u2 * c2
    then Classical.choose h else 0
  let φ : ℕ × ℕ × ℕ × ℕ → ℤ × ℤ := fun q => (rOf q, (q.2.2.1 : ℤ) + (q.1 : ℤ))
  refine ⟨Q.image φ, ?_, ?_⟩
  · have hinj : Set.InjOn φ Q := by
      intro q1 hq1 q2 hq2 heq
      have h1 := hQ q1 hq1; have h2 := hQ q2 hq2
      have hr1 := Classical.choose_spec h1.2
      have hr2 := Classical.choose_spec h2.2
      have hrf1 : rOf q1 = Classical.choose h1.2 := dif_pos h1.2
      have hrf2 : rOf q2 = Classical.choose h2.2 := dif_pos h2.2
      have heq1 : Classical.choose h1.2 = Classical.choose h2.2 := by
        have hfst := congr_arg Prod.fst heq
        dsimp only [φ] at hfst
        rwa [hrf1, hrf2] at hfst
      have heq2 : (q1.2.2.1 : ℤ) + (q1.1 : ℤ) = (q2.2.2.1 : ℤ) + (q2.1 : ℤ) :=
        congr_arg Prod.snd heq
      have hzx1 : q1.2.2.1 - q1.1 = v1 := h1.1.2
      have hzx2 : q2.2.2.1 - q2.1 = v1 := h2.1.2
      rcases q1 with ⟨x1, y1, z1, w1⟩; rcases q2 with ⟨x2, y2, z2, w2⟩
      have hnt1 := mem_nontriv.mp h1.1.1
      have hnt2 := mem_nontriv.mp h2.1.1
      dsimp only at hr1 hr2 heq2 hzx1 hzx2
      have hw : w1 = w2 := by
        have : (w1 : ℤ) = (w2 : ℤ) := by rw [hr1.2.1, hr2.2.1, heq1]
        exact_mod_cast this
      have hy : y1 = y2 := by
        have : (y1 : ℤ) = (y2 : ℤ) := by rw [hr1.2.2, hr2.2.2, heq1]
        exact_mod_cast this
      have hx : x1 = x2 := by omega
      have hz : z1 = z2 := by omega
      simp [hx, hy, hz, hw]
    exact (Finset.card_image_of_injOn hinj).symm.le
  · intro pt hpt
    obtain ⟨q, hqQ, rfl⟩ := mem_image.mp hpt
    have hq := hQ q hqQ
    have hr := Classical.choose_spec hq.2
    have hrf : rOf q = Classical.choose hq.2 := dif_pos hq.2
    set r := Classical.choose hq.2
    have hzx : q.2.2.1 - q.1 = v1 := hq.1.2
    rcases q with ⟨x, y, z, w⟩
    have hnt := mem_nontriv.mp hq.1.1
    dsimp only at hr hrf hzx
    have hs_b : |(z : ℤ) + (x : ℤ)| ≤ 2 * (X : ℤ) := by
      rw [abs_of_nonneg (by positivity)]; omega
    have hv1_eq : (v1 : ℤ) = (z : ℤ) - (x : ℤ) := by omega
    have hcomp_id : (Polynomial.evalRingHom r).comp C = RingHom.id ℤ := by ext a; simp
    have hFeval : eval2D r ((z : ℤ) + (x : ℤ))
        (C (pPoly k a1 a2 c1 c2 u2) - (qPoly k (v1 : ℤ)).map C) = 0 := by
      have h1 : eval2D r ((z : ℤ) + (x : ℤ)) (C (pPoly k a1 a2 c1 c2 u2)) =
          (pPoly k a1 a2 c1 c2 u2).eval r := by simp [eval2D]
      have h2 : eval2D r ((z : ℤ) + (x : ℤ)) ((qPoly k (v1 : ℤ)).map C) =
          (qPoly k (v1 : ℤ)).eval ((z : ℤ) + (x : ℤ)) := by
        simp only [eval2D, RingHom.comp_apply, Polynomial.coe_mapRingHom,
          Polynomial.coe_evalRingHom, Polynomial.map_map, hcomp_id, Polynomial.map_id]
      rw [map_sub, h1, h2, pPoly_eval]
      have h2q := qPoly_two_mul_eval k (v1 : ℤ) ((z : ℤ) + (x : ℤ))
      rw [hv1_eq] at h2q
      have hs1 : ((z : ℤ) + (x : ℤ)) + ((z : ℤ) - (x : ℤ)) = 2 * (z : ℤ) := by ring
      have hs2 : ((z : ℤ) + (x : ℤ)) - ((z : ℤ) - (x : ℤ)) = 2 * (x : ℤ) := by ring
      rw [hs1, hs2, mul_pow, mul_pow] at h2q
      have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hqval : (qPoly k (v1 : ℤ)).eval ((z : ℤ) + (x : ℤ)) =
          2 ^ (k - 1) * ((z : ℤ) ^ k - (x : ℤ) ^ k) := by
        rw [hv1_eq]; rw [h2k] at h2q; linarith
      rw [hqval, ← mul_sub]
      have hwy : a1 * r + c1 * u2 = (w : ℤ) ∧ a2 * r + c2 * u2 = (y : ℤ) := by
        constructor <;> linarith [hr.2.1, hr.2.2]
      rw [hwy.1, hwy.2]
      have heq_pow : (w : ℤ) ^ k - (y : ℤ) ^ k = (z : ℤ) ^ k - (x : ℤ) ^ k := by
        have : (w : ℤ) ^ k + (x : ℤ) ^ k = (y : ℤ) ^ k + (z : ℤ) ^ k := by
          exact_mod_cast hnt.2.2.2.2.2.2.2.2.2.2.2
        linarith
      rw [heq_pow, sub_self, mul_zero]
    have hFder : eval2D r ((z : ℤ) + (x : ℤ))
        (C (pPoly k a1 a2 c1 c2 u2) - (qPoly k (v1 : ℤ)).map C).derivative =
        -((qPoly k (v1 : ℤ)).derivative.eval ((z : ℤ) + (x : ℤ))) := by
      rw [derivative_sub, derivative_C, zero_sub, Polynomial.derivative_map, map_neg]
      simp only [eval2D, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.map_map, hcomp_id, Polynomial.map_id]
    have hdb := qPoly_deriv_bounds (by omega : 2 ≤ k) hnt.1 (by omega : x < z) hnt.2.2.2.2.2.1
    rw [← hv1_eq] at hdb
    have hder_abs : |eval2D r ((z : ℤ) + (x : ℤ))
        (C (pPoly k a1 a2 c1 c2 u2) - (qPoly k (v1 : ℤ)).map C).derivative| =
        (qPoly k (v1 : ℤ)).derivative.eval ((z : ℤ) + (x : ℤ)) := by
      rw [hFder, abs_neg, abs_of_pos (by omega)]
    dsimp only [φ]; rw [hrf]
    exact ⟨hr.1, hs_b, hFeval, by rw [hder_abs]; exact hdb.1, by rw [hder_abs]; exact hdb.2⟩

/-- Case 1 (`a1 ^ k ≠ a2 ^ k`) of the lattice fiber bound via Ehrenfeucht irreducibility. -/
lemma lam_fiber_case1 {k X v1 ξ U : ℕ} (hk : 4 ≤ k) (hX1 : 1 ≤ X)
    (hv1_pos : 1 ≤ v1) (hv1_le : v1 ≤ X)
    {C_det : ℝ} (hC_det_pos : 0 < C_det)
    (hdet : ∀ d : ℕ, 2 ≤ d → d ≤ k - 1 →
      ∀ G : ℤ[X][X],
        Irreducible (polyMapR (Int.castRingHom ℚ) G) →
        G.natDegree = d →
        (∀ b : ℕ, (G.coeff b).natDegree ≤ k) →
        (∃ ℓ : ℤ, 1 ≤ |ℓ| ∧ |ℓ| ≤ (k : ℤ) * (X : ℤ) ∧ G.leadingCoeff = C ℓ) →
        ∀ S : Finset (ℤ × ℤ),
          (∀ pt ∈ S, |pt.1| ≤ 2 * (X : ℤ) ∧ |pt.2| ≤ 2 * (X : ℤ) ∧
            eval2D pt.1 pt.2 G = 0 ∧
            1 ≤ |eval2D pt.1 pt.2 G.derivative| ∧
            |eval2D pt.1 pt.2 G.derivative| ≤ (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1)) →
          (S.card : ℝ) ≤ C_det * (X : ℝ) ^ ((1 : ℝ) / (d : ℝ) + 1 / 20))
    {a1 a2 c1 c2 : ℤ} (hcase1 : a1 ^ k ≠ a2 ^ k)
    (hU_card : ((Icc (-(U : ℤ)) (U : ℤ)).card : ℝ) ≤ 5 * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) * (X : ℝ))
    (S_lam : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS_sub : ∀ q ∈ S_lam, q ∈ Nontriv k X ∧ q.2.2.1 - q.1 = v1)
    (hcoord : ∀ q ∈ S_lam, ∃ r u2 : ℤ,
      u2 ∈ Icc (-(U : ℤ)) (U : ℤ) ∧ |r| ≤ 2 * (X : ℤ) ∧
      (q.2.2.2 : ℤ) = r * a1 + u2 * c1 ∧ (q.2.1 : ℤ) = r * a2 + u2 * c2) :
    (S_lam.card : ℝ) ≤
      5 * C_det * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) +
      ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20) := by
  classical
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  let fiber : ℤ → Finset (ℕ × ℕ × ℕ × ℕ) := fun u2 =>
    S_lam.filter fun q => ∃ r : ℤ, |r| ≤ 2 * (X : ℤ) ∧
      (q.2.2.2 : ℤ) = r * a1 + u2 * c1 ∧ (q.2.1 : ℤ) = r * a2 + u2 * c2
  have hu2_cover : S_lam ⊆ (Icc (-(U : ℤ)) (U : ℤ)).biUnion fiber := by
    intro q hq
    obtain ⟨r, u2, hu2, hr, hw, hy⟩ := hcoord q hq
    exact mem_biUnion.mpr ⟨u2, hu2, mem_filter.mpr ⟨hq, ⟨r, hr, hw, hy⟩⟩⟩
  have hu2_bd : ∀ u2 ∈ Icc (-(U : ℤ)) (U : ℤ),
      ((fiber u2).card : ℝ) ≤ C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20) := by
    intro u2 _
    obtain ⟨S_pts, hcard, hS_pts⟩ := lam_fiber_map_to_pts hk a1 a2 c1 c2 u2 (fiber u2)
      (fun q hq => by
        have hq' := mem_filter.mp hq
        exact ⟨hS_sub q hq'.1, hq'.2⟩)
    set F : ℤ[X][X] := C (pPoly k a1 a2 c1 c2 u2) - (qPoly k (v1 : ℤ)).map C
    have hv1_ne : (v1 : ℤ) ≠ 0 := by omega
    have hq_info := qPoly_natDegree_leadingCoeff (by omega : 2 ≤ k) hv1_ne
    have hF_deg : F.natDegree = k - 1 := by
      have hle : F.natDegree ≤ k - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro b hb
        rw [coeff_sub, coeff_C, if_neg (by omega), zero_sub, coeff_map,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), C_0, neg_zero]
      have hne : F.coeff (k - 1) ≠ 0 := by
        rw [coeff_sub, coeff_C, if_neg (by omega), zero_sub, coeff_map, neg_ne_zero,
          ← hq_info.1, ← Polynomial.leadingCoeff, hq_info.2]
        exact C_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hv1_ne)
      exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)
    have hF_lc : F.leadingCoeff = C (-(k : ℤ) * (v1 : ℤ)) := by
      rw [Polynomial.leadingCoeff, hF_deg, coeff_sub, coeff_C, if_neg (by omega), zero_sub,
        coeff_map, ← hq_info.1, ← Polynomial.leadingCoeff, hq_info.2, ← C_neg, neg_mul]
    have hF_inner : ∀ b : ℕ, (F.coeff b).natDegree ≤ k := fun b => by
      simp only [F, coeff_sub, coeff_C, coeff_map]
      by_cases hb0 : b = 0
      · subst hb0; simp only [↓reduceIte]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (pPoly_natDegree_le k a1 a2 c1 c2 u2) (by simp))
      · rw [if_neg hb0, zero_sub, Polynomial.natDegree_neg, natDegree_C]; omega
    have hF_ell : 1 ≤ |-(k : ℤ) * (v1 : ℤ)| ∧ |-(k : ℤ) * (v1 : ℤ)| ≤ (k : ℤ) * (X : ℤ) := by
      rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
      exact ⟨by nlinarith, mul_le_mul_of_nonneg_left (by exact_mod_cast hv1_le) (by positivity)⟩
    have hbd := hdet (k - 1) (by omega) le_rfl F
      (case1_F_irreducible hk hv1_ne hcase1) hF_deg hF_inner
      ⟨-(k : ℤ) * (v1 : ℤ), hF_ell.1, hF_ell.2, hF_lc⟩ S_pts hS_pts
    exact le_trans (by exact_mod_cast hcard) hbd
  have hsum_nat : S_lam.card ≤ ∑ u2 ∈ Icc (-(U : ℤ)) (U : ℤ), (fiber u2).card :=
    (Finset.card_le_card hu2_cover).trans Finset.card_biUnion_le
  have hsum_R : (S_lam.card : ℝ) ≤
      ((Icc (-(U : ℤ)) (U : ℤ)).card : ℝ) *
        (C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20)) := by
    calc (S_lam.card : ℝ)
        ≤ ∑ u2 ∈ Icc (-(U : ℤ)) (U : ℤ), ((fiber u2).card : ℝ) := by
          rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hsum_nat
      _ ≤ ∑ _u2 ∈ Icc (-(U : ℤ)) (U : ℤ),
            C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20) :=
          Finset.sum_le_sum hu2_bd
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hexp_mul : (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20) =
      (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) := by
    conv_rhs => rw [add_assoc, Real.rpow_add hX_pos, Real.rpow_one]
  have hterm1 : ((Icc (-(U : ℤ)) (U : ℤ)).card : ℝ) *
      (C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20)) ≤
      5 * C_det * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) := by
    calc ((Icc (-(U : ℤ)) (U : ℤ)).card : ℝ) *
          (C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20))
        ≤ (5 * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) * (X : ℝ)) *
            (C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20)) :=
          mul_le_mul_of_nonneg_right hU_card (by positivity)
      _ = 5 * C_det * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) *
            ((X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20)) := by ring
      _ = 5 * C_det * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) *
            (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) := by rw [hexp_mul]
  have hterm2_nn : 0 ≤ ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20) := by
    positivity
  linarith

/-- Case 2 (`a1 ^ k = a2 ^ k`) of the lattice fiber bound, splitting `u2` into non-critical
and at most `(k - 2) ^ 2` critical values. -/
lemma lam_fiber_case2 {k X v1 ξ U : ℕ} (hk : 4 ≤ k) (hX1 : 1 ≤ X)
    (hv1_pos : 1 ≤ v1) (hv1_le : v1 ≤ X) (hξ1 : 1 ≤ ξ)
    {C_det : ℝ} (hC_det_pos : 0 < C_det)
    (hdet : ∀ d : ℕ, 2 ≤ d → d ≤ k - 1 →
      ∀ G : ℤ[X][X],
        Irreducible (polyMapR (Int.castRingHom ℚ) G) →
        G.natDegree = d →
        (∀ b : ℕ, (G.coeff b).natDegree ≤ k) →
        (∃ ℓ : ℤ, 1 ≤ |ℓ| ∧ |ℓ| ≤ (k : ℤ) * (X : ℤ) ∧ G.leadingCoeff = C ℓ) →
        ∀ S : Finset (ℤ × ℤ),
          (∀ pt ∈ S, |pt.1| ≤ 2 * (X : ℤ) ∧ |pt.2| ≤ 2 * (X : ℤ) ∧
            eval2D pt.1 pt.2 G = 0 ∧
            1 ≤ |eval2D pt.1 pt.2 G.derivative| ∧
            |eval2D pt.1 pt.2 G.derivative| ≤ (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1)) →
          (S.card : ℝ) ≤ C_det * (X : ℝ) ^ ((1 : ℝ) / (d : ℝ) + 1 / 20))
    {a1 a2 c1 c2 : ℤ} (hdet_xi : |a1 * c2 - a2 * c1| = (ξ : ℤ))
    (hcase2 : a1 ^ k = a2 ^ k)
    (hU_card : ((Icc (-(U : ℤ)) (U : ℤ)).card : ℝ) ≤ 5 * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) * (X : ℝ))
    (S_lam : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS_sub : ∀ q ∈ S_lam, q ∈ Nontriv k X ∧ q.2.2.1 - q.1 = v1)
    (hcoord : ∀ q ∈ S_lam, ∃ r u2 : ℤ,
      u2 ∈ Icc (-(U : ℤ)) (U : ℤ) ∧ |r| ≤ 2 * (X : ℤ) ∧
      (q.2.2.2 : ℤ) = r * a1 + u2 * c1 ∧ (q.2.1 : ℤ) = r * a2 + u2 * c2) :
    (S_lam.card : ℝ) ≤
      5 * C_det * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) +
      ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20) := by
  classical
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  let fiber : ℤ → Finset (ℕ × ℕ × ℕ × ℕ) := fun u2 =>
    S_lam.filter fun q => ∃ r : ℤ, |r| ≤ 2 * (X : ℤ) ∧
      (q.2.2.2 : ℤ) = r * a1 + u2 * c1 ∧ (q.2.1 : ℤ) = r * a2 + u2 * c2
  have hu2_cover : S_lam ⊆ (Icc (-(U : ℤ)) (U : ℤ)).biUnion fiber := by
    intro q hq
    obtain ⟨r, u2, hu2, hr, hw, hy⟩ := hcoord q hq
    exact mem_biUnion.mpr ⟨u2, hu2, mem_filter.mpr ⟨hq, ⟨r, hr, hw, hy⟩⟩⟩
  have ha1_ne : a1 ≠ 0 := by
    intro h0
    have ha20 : a2 = 0 := by
      rw [h0, zero_pow (by omega : k ≠ 0)] at hcase2
      exact pow_eq_zero_iff (by omega : k ≠ 0) |>.mp hcase2.symm
    rw [h0, ha20] at hdet_xi
    simp at hdet_xi; omega
  have habs_eq : |a1| = |a2| := by
    have h1 : |a1| ^ k = |a2| ^ k := by rw [← abs_pow, ← abs_pow, hcase2]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_left₀ hlt (abs_nonneg _) (by omega)).ne h1
    · exact (pow_lt_pow_left₀ hgt (abs_nonneg _) (by omega)).ne' h1
  obtain ⟨ε0, hε_cases, hε2, hεk, ha2_eq⟩ :
      ∃ ε0 : ℤ, (ε0 = 1 ∨ ε0 = -1) ∧ ε0 ^ 2 = 1 ∧ ε0 ^ k = 1 ∧ a2 = ε0 * a1 := by
    rcases abs_eq_abs.mp habs_eq with h | h
    · exact ⟨1, Or.inl rfl, by norm_num, one_pow k, by linarith⟩
    · have heven_k : Even k := by
        by_contra hnot
        have hodd : Odd k := Nat.not_even_iff_odd.mp hnot
        have hneg : a2 ^ k = -(a1 ^ k) := by rw [show a2 = -a1 by linarith, hodd.neg_pow]
        have h0 : a1 ^ k = 0 := by linarith
        exact ha1_ne (pow_eq_zero_iff (by omega : k ≠ 0) |>.mp h0)
      exact ⟨-1, Or.inr rfl, by norm_num, heven_k.neg_one_pow, by linarith⟩
  have hc_coeff_ne : c1 - ε0 * c2 ≠ 0 := by
    intro h0
    have hdet0 : a1 * c2 - a2 * c1 = 0 := by
      rw [ha2_eq]
      have hc1 : c1 = ε0 * c2 := sub_eq_zero.mp h0
      rw [hc1]
      calc a1 * c2 - ε0 * a1 * (ε0 * c2) = a1 * c2 * (1 - ε0 ^ 2) := by ring
        _ = 0 := by rw [hε2, sub_self, mul_zero]
    rw [hdet0, abs_zero] at hdet_xi; omega
  have hu2_c_props : ∀ u2 : ℤ, (fiber u2).Nonempty →
      1 ≤ u2 * (c1 - ε0 * c2) ∧ u2 * (c1 - ε0 * c2) ≠ (v1 : ℤ) := by
    intro u2 hne
    obtain ⟨⟨x, y, z, w⟩, hmem⟩ := hne
    rw [mem_filter] at hmem
    obtain ⟨r, _, hw, hy⟩ := hmem.2
    have hsub := hS_sub (x, y, z, w) hmem.1
    have hnt := mem_nontriv.mp hsub.1
    have hzx : z - x = v1 := hsub.2
    have hcomb : (w : ℤ) - ε0 * (y : ℤ) = u2 * (c1 - ε0 * c2) := by
      dsimp only at hw hy
      rw [hw, hy, ha2_eq]
      calc r * a1 + u2 * c1 - ε0 * (r * (ε0 * a1) + u2 * c2)
          = r * a1 * (1 - ε0 ^ 2) + u2 * (c1 - ε0 * c2) := by ring
        _ = u2 * (c1 - ε0 * c2) := by rw [hε2, sub_self, mul_zero, zero_add]
    rw [← hcomb]
    rcases hε_cases with rfl | rfl
    · rw [one_mul]
      refine ⟨by omega, fun heq => ?_⟩
      have hw_eq : w = y + v1 := by omega
      have hz_eq : z = x + v1 := by omega
      have hlt : (x + v1) ^ k - x ^ k < (y + v1) ^ k - y ^ k := by
        have hdiff : ∀ t : ℕ, (t + v1) ^ k - t ^ k =
            ∑ j ∈ range k, t ^ j * v1 ^ (k - j) * Nat.choose k j := by
          intro t
          rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
            Nat.choose_self, Nat.cast_one, mul_one, Nat.add_sub_cancel]
          simp only [Nat.cast_id]
        rw [hdiff x, hdiff y]
        refine Finset.sum_lt_sum ?_ ?_
        · intro j _
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left hnt.2.2.2.2.2.2.2.2.1.le j))
        · refine ⟨1, mem_range.mpr (by omega), ?_⟩
          have hch : 0 < Nat.choose k 1 := Nat.choose_pos (by omega)
          have hvpow : 0 < v1 ^ (k - 1) := pow_pos (by omega) _
          have hxy : x ^ 1 < y ^ 1 := by simpa using hnt.2.2.2.2.2.2.2.2.1
          exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hxy hvpow) hch
      have heq_pow : w ^ k - y ^ k = z ^ k - x ^ k := by
        have h1 := hnt.2.2.2.2.2.2.2.2.2.2.2
        have hwy : y ^ k ≤ w ^ k := Nat.pow_le_pow_left (by omega) k
        have hzx' : x ^ k ≤ z ^ k := Nat.pow_le_pow_left (by omega) k
        omega
      rw [hw_eq, hz_eq] at heq_pow
      omega
    · rw [neg_one_mul, sub_neg_eq_add]
      exact ⟨by omega, by omega⟩
  let isCrit : ℤ → Prop := fun u2 =>
    1 ≤ u2 * (c1 - ε0 * c2) ∧
    ((((v1 : ℚ) / ((u2 * (c1 - ε0 * c2) : ℤ) : ℚ)) ^ k : ℚ) : ℂ) ∈ critRatios k
  let U_all := Icc (-(U : ℤ)) (U : ℤ)
  let U_crit := U_all.filter isCrit
  let U_noncrit := U_all.filter (fun u2 => ¬ isCrit u2)
  have hU_crit_card : U_crit.card ≤ (k - 2) ^ 2 := by
    let f_crit : ℤ → ℂ := fun u2 =>
      ((((v1 : ℚ) / ((u2 * (c1 - ε0 * c2) : ℤ) : ℚ)) ^ k : ℚ) : ℂ)
    have hinj : Set.InjOn f_crit U_crit := by
      intro u1 hu1 u2 hu2 heq
      rw [mem_coe, mem_filter] at hu1 hu2
      have heqQ : ((v1 : ℚ) / ((u1 * (c1 - ε0 * c2) : ℤ) : ℚ)) ^ k =
          ((v1 : ℚ) / ((u2 * (c1 - ε0 * c2) : ℤ) : ℚ)) ^ k :=
        Rat.cast_injective heq
      have h1_pos : (0 : ℚ) < ((u1 * (c1 - ε0 * c2) : ℤ) : ℚ) := by
        exact_mod_cast (by omega : 0 < u1 * (c1 - ε0 * c2))
      have h2_pos : (0 : ℚ) < ((u2 * (c1 - ε0 * c2) : ℤ) : ℚ) := by
        exact_mod_cast (by omega : 0 < u2 * (c1 - ε0 * c2))
      have hv_pos : (0 : ℚ) < (v1 : ℚ) := by exact_mod_cast (by omega : 0 < v1)
      have hdiv_eq : (v1 : ℚ) / ((u1 * (c1 - ε0 * c2) : ℤ) : ℚ) =
          (v1 : ℚ) / ((u2 * (c1 - ε0 * c2) : ℤ) : ℚ) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_pow_left₀ hlt (div_pos hv_pos h1_pos).le (by omega)).ne heqQ
        · exact (pow_lt_pow_left₀ hgt (div_pos hv_pos h2_pos).le (by omega)).ne' heqQ
      have hc_eqQ : ((u1 * (c1 - ε0 * c2) : ℤ) : ℚ) = ((u2 * (c1 - ε0 * c2) : ℤ) : ℚ) := by
        have hinv : ((u1 * (c1 - ε0 * c2) : ℤ) : ℚ)⁻¹ = ((u2 * (c1 - ε0 * c2) : ℤ) : ℚ)⁻¹ :=
          mul_left_cancel₀ hv_pos.ne' (by simpa [div_eq_mul_inv] using hdiv_eq)
        exact inv_injective hinv
      have hc_eqZ : u1 * (c1 - ε0 * c2) = u2 * (c1 - ε0 * c2) := Int.cast_injective hc_eqQ
      exact mul_right_cancel₀ hc_coeff_ne hc_eqZ
    have hsub : U_crit.image f_crit ⊆ critRatios k := by
      intro μ hμ
      obtain ⟨u2, hu2, rfl⟩ := mem_image.mp hμ
      exact (mem_filter.mp hu2).2.2
    calc U_crit.card
        = (U_crit.image f_crit).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (critRatios k).card := Finset.card_le_card hsub
      _ ≤ (k - 2) ^ 2 := critRatios_card_le (by omega)
  have hfiber_u2 : ∀ u2 : ℤ,
      ((fiber u2).card : ℝ) ≤
      if isCrit u2 then (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20)
      else C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20) := by
    intro u2
    by_cases hQe : fiber u2 = ∅
    · rw [hQe, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
    have hQne : (fiber u2).Nonempty := Finset.nonempty_iff_ne_empty.mpr hQe
    obtain ⟨hc1, hc_ne⟩ := hu2_c_props u2 hQne
    obtain ⟨S_pts, hcard, hS_pts⟩ := lam_fiber_map_to_pts hk a1 a2 c1 c2 u2 (fiber u2)
      (fun q hq => by
        have hq' := mem_filter.mp hq
        exact ⟨hS_sub q hq'.1, hq'.2⟩)
    have hS_pts' : ∀ pt ∈ S_pts, |pt.1| ≤ 2 * (X : ℤ) ∧ |pt.2| ≤ 2 * (X : ℤ) ∧
        eval2D pt.1 pt.2 (C (pPoly k a1 (ε0 * a1) c1 c2 u2) - (qPoly k (v1 : ℤ)).map C) = 0 ∧
        1 ≤ |eval2D pt.1 pt.2 (C (pPoly k a1 (ε0 * a1) c1 c2 u2) - (qPoly k (v1 : ℤ)).map C).derivative| ∧
        |eval2D pt.1 pt.2 (C (pPoly k a1 (ε0 * a1) c1 c2 u2) - (qPoly k (v1 : ℤ)).map C).derivative| ≤
          (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1) := by
      rw [← ha2_eq]; exact hS_pts
    have hbd := case2_fiber_bound hk hX1 hC_det_pos hdet
      (by exact_mod_cast hv1_pos) (by exact_mod_cast hv1_le) ha1_ne hε2 hεk
      hc1 hc_ne S_pts hS_pts'
    simp only [Int.cast_natCast] at hbd
    have hcardR : ((fiber u2).card : ℝ) ≤ (S_pts.card : ℝ) := by exact_mod_cast hcard
    by_cases hcr : isCrit u2
    · rw [if_pos hcr]
      rw [if_neg (not_not.mpr hcr.2)] at hbd
      exact hcardR.trans hbd
    · rw [if_neg hcr]
      have hnot : ((((v1 : ℚ) / ((u2 * (c1 - ε0 * c2) : ℤ) : ℚ)) ^ k : ℚ) : ℂ) ∉ critRatios k :=
        fun hm => hcr ⟨hc1, hm⟩
      rw [if_pos hnot] at hbd
      exact hcardR.trans hbd
  have hpart_U : U_all = U_noncrit ∪ U_crit := by
    ext u2; simp only [U_noncrit, U_crit, mem_union, mem_filter]; tauto
  have hdisj_U : Disjoint U_noncrit U_crit := by
    rw [Finset.disjoint_left]; intro u2 h1 h2; exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hsum_nat : S_lam.card ≤ ∑ u2 ∈ U_all, (fiber u2).card :=
    (Finset.card_le_card hu2_cover).trans Finset.card_biUnion_le
  have hsum_R : (S_lam.card : ℝ) ≤
      (∑ _u2 ∈ U_noncrit, C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20)) +
      (∑ _u2 ∈ U_crit, (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20)) := by
    have h1 : (S_lam.card : ℝ) ≤ ∑ u2 ∈ U_all, ((fiber u2).card : ℝ) := by
      rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hsum_nat
    rw [hpart_U, Finset.sum_union hdisj_U] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · refine Finset.sum_le_sum fun u2 hu2 => ?_
      have h := hfiber_u2 u2; rwa [if_neg (mem_filter.mp hu2).2] at h
    · refine Finset.sum_le_sum fun u2 hu2 => ?_
      have h := hfiber_u2 u2; rwa [if_pos (mem_filter.mp hu2).2] at h
  have hexp_mul : (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20) =
      (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) := by
    conv_rhs => rw [add_assoc, Real.rpow_add hX_pos, Real.rpow_one]
  have hnc_le : (U_noncrit.card : ℝ) ≤ 5 * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) * (X : ℝ) :=
    le_trans (Nat.cast_le.mpr (Finset.card_filter_le U_all _)) hU_card
  have hcr_le : (U_crit.card : ℝ) ≤ ((k - 2) ^ 2 : ℕ) := Nat.cast_le.mpr hU_crit_card
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum_R
  calc (S_lam.card : ℝ)
      ≤ (U_noncrit.card : ℝ) * (C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20)) +
        (U_crit.card : ℝ) * ((k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20)) := hsum_R
    _ ≤ (5 * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) * (X : ℝ)) *
          (C_det * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20)) +
        ((k - 2) ^ 2 : ℕ) * ((k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20)) :=
        add_le_add (mul_le_mul_of_nonneg_right hnc_le (by positivity))
          (mul_le_mul_of_nonneg_right hcr_le (by positivity))
    _ = 5 * C_det * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ((X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / 20)) +
        ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20) := by ring
    _ = _ := by rw [hexp_mul]

/-- Fiber bound for a fixed `(v1, lam)` lattice class: splits into Case 1 (`a1^k ≠ a2^k`)
and Case 2 (`a1^k = a2^k`, with non-critical and critical `u2` subcases). -/
lemma lam_fiber_bound {k X v1 ξ : ℕ} (hk : 4 ≤ k) (hX1 : 1 ≤ X)
    (hv1_pos : 1 ≤ v1) (hv1_le : v1 ≤ X) (hξ1 : 1 ≤ ξ) (hξ_le : ξ ≤ X)
    {C_det : ℝ} (hC_det_pos : 0 < C_det)
    (hdet : ∀ d : ℕ, 2 ≤ d → d ≤ k - 1 →
      ∀ G : ℤ[X][X],
        Irreducible (polyMapR (Int.castRingHom ℚ) G) →
        G.natDegree = d →
        (∀ b : ℕ, (G.coeff b).natDegree ≤ k) →
        (∃ ℓ : ℤ, 1 ≤ |ℓ| ∧ |ℓ| ≤ (k : ℤ) * (X : ℤ) ∧ G.leadingCoeff = C ℓ) →
        ∀ S : Finset (ℤ × ℤ),
          (∀ pt ∈ S, |pt.1| ≤ 2 * (X : ℤ) ∧ |pt.2| ≤ 2 * (X : ℤ) ∧
            eval2D pt.1 pt.2 G = 0 ∧
            1 ≤ |eval2D pt.1 pt.2 G.derivative| ∧
            |eval2D pt.1 pt.2 G.derivative| ≤ (k : ℤ) * 2 ^ (k - 2) * (X : ℤ) ^ (k - 1)) →
          (S.card : ℝ) ≤ C_det * (X : ℝ) ^ ((1 : ℝ) / (d : ℝ) + 1 / 20))
    (lamVal : ℕ) :
    let S_v1 := (Nontriv k X).filter fun q => q.2.2.1 - q.1 = v1
    let S_lam := S_v1.filter fun q => (ξ : ℤ) ∣ (q.2.2.2 : ℤ) - (lamVal : ℤ) * (q.2.1 : ℤ)
    (S_lam.card : ℝ) ≤
      5 * C_det * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) +
      ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20) := by
  classical
  intro S_v1 S_lam
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hξ_posZ : (0 : ℤ) < (ξ : ℤ) := Nat.cast_pos.mpr (by omega)
  have hdet_pos : 0 < |(ξ : ℤ) * 1 - (0 : ℤ) * (lamVal : ℤ)| := by
    rw [mul_one, zero_mul, sub_zero, abs_of_pos hξ_posZ]; exact hξ_posZ
  obtain ⟨b1, b2, hdet_eq, hspan, hnorm, hred⟩ :=
    gauss_reduce_2d ((ξ : ℤ), 0) ((lamVal : ℤ), 1) hdet_pos
  have hdet_xi : |b1.1 * b2.2 - b1.2 * b2.1| = (ξ : ℤ) := by
    rw [hdet_eq]; simp only [mul_one, zero_mul, sub_zero]; exact abs_of_pos hξ_posZ
  set a1 : ℤ := b1.1; set a2 : ℤ := b1.2; set c1 : ℤ := b2.1; set c2 : ℤ := b2.2
  set U : ℕ := Nat.floor (2 * (X : ℝ) / Real.sqrt (ξ : ℝ))
  have hU_card : ((Icc (-(U : ℤ)) (U : ℤ)).card : ℝ) ≤
      5 * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) * (X : ℝ) := by
    have hcardZ : (Icc (-(U : ℤ)) (U : ℤ)).card = 2 * U + 1 := by
      rw [Int.card_Icc]; omega
    rw [hcardZ]; push_cast
    have hU_le : (U : ℝ) ≤ 2 * (X : ℝ) / Real.sqrt (ξ : ℝ) := Nat.floor_le (by positivity)
    have hsqrt_pos : 0 < Real.sqrt (ξ : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_le : Real.sqrt (ξ : ℝ) ≤ (X : ℝ) := by
      have h1 : (ξ : ℝ) ≤ (X : ℝ) ^ 2 := by
        have : ξ ≤ X * X := hξ_le.trans (Nat.le_mul_of_pos_right X (by omega))
        rw [sq]; exact_mod_cast this
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hX_pos.le] at h2
    have h1_le : (1 : ℝ) ≤ (X : ℝ) / Real.sqrt (ξ : ℝ) := (one_le_div hsqrt_pos).mpr hsqrt_le
    have hinv_sqrt : ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (ξ : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    rw [hinv_sqrt]
    have hdiv : (X : ℝ) / Real.sqrt (ξ : ℝ) = (Real.sqrt (ξ : ℝ))⁻¹ * (X : ℝ) := by
      rw [div_eq_mul_inv, mul_comm]
    have h2div : 2 * (X : ℝ) / Real.sqrt (ξ : ℝ) = 2 * ((X : ℝ) / Real.sqrt (ξ : ℝ)) :=
      mul_div_assoc 2 (X : ℝ) (Real.sqrt (ξ : ℝ))
    linarith
  have hS_sub : ∀ q ∈ S_lam, q ∈ Nontriv k X ∧ q.2.2.1 - q.1 = v1 := fun q hq =>
    mem_filter.mp (mem_filter.mp hq).1
  have hcoord : ∀ q ∈ S_lam, ∃ r u2 : ℤ,
      u2 ∈ Icc (-(U : ℤ)) (U : ℤ) ∧ |r| ≤ 2 * (X : ℤ) ∧
      (q.2.2.2 : ℤ) = r * a1 + u2 * c1 ∧ (q.2.1 : ℤ) = r * a2 + u2 * c2 := by
    intro q hq
    rcases q with ⟨x, y, z, w⟩
    have hq1 := mem_filter.mp hq
    have hnt := mem_nontriv.mp (mem_filter.mp hq1.1).1
    obtain ⟨t, ht⟩ := hq1.2
    have hin_lat : ∃ r' u' : ℤ, (w : ℤ) = r' * (ξ : ℤ) + u' * (lamVal : ℤ) ∧
        (y : ℤ) = r' * 0 + u' * 1 :=
      ⟨t, (y : ℤ), by linarith, by ring⟩
    obtain ⟨r, u2, hw, hy⟩ := (hspan (w : ℤ) (y : ℤ)).mp hin_lat
    have hwX : |(w : ℤ)| ≤ (X : ℤ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg w)]; exact_mod_cast hnt.2.2.2.2.2.2.2.1
    have hyX : |(y : ℤ)| ≤ (X : ℤ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg y)]; exact_mod_cast hnt.2.2.2.1
    have hbnds := gauss_coord_bounds (X := X) hξ1 hdet_xi hnorm hred hw hy hwX hyX
    have hu2_abs : |u2| ≤ (U : ℤ) := by
      have habsR : (|u2| : ℝ) ≤ 2 * (X : ℝ) / Real.sqrt (ξ : ℝ) := by
        have hsq : (|u2| : ℝ) ^ 2 ≤ (2 * (X : ℝ) / Real.sqrt (ξ : ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
          have h1 : (|u2| : ℝ) ^ 2 = (u2 : ℝ) ^ 2 := by
            rw [show (|u2| : ℝ) = |(u2 : ℝ)| by exact_mod_cast rfl, sq_abs]
          rw [h1]; exact hbnds.2
        exact le_of_sq_le_sq hsq (by positivity)
      have hnat : u2.natAbs ≤ U := Nat.le_floor (by simpa [Int.cast_abs] using habsR)
      rw [← Int.natCast_natAbs u2]
      exact_mod_cast hnat
    exact ⟨r, u2, mem_Icc.mpr (abs_le.mp hu2_abs), hbnds.1, hw, hy⟩
  by_cases hcase1 : a1 ^ k ≠ a2 ^ k
  · exact lam_fiber_case1 hk hX1 hv1_pos hv1_le hC_det_pos hdet hcase1 hU_card S_lam hS_sub hcoord
  · push Not at hcase1
    exact lam_fiber_case2 hk hX1 hv1_pos hv1_le hξ1 hC_det_pos hdet hdet_xi hcase1
      hU_card S_lam hS_sub hcoord

/-- Main `k ≥ 4` energy bound: `(Nontriv k B).card ≪_k B^2`. -/
lemma nontriv_ge_four_bound (k : ℕ) (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ, 1 ≤ B → ((Nontriv k B).card : ℝ) ≤ C * (B : ℝ) ^ 2 := by
  obtain ⟨C_det, hC_det_pos, X0, hX0_pos, hdet_all⟩ := square_box_det_uniform k hk
  obtain ⟨C_om, hC_om_pos, hC_om⟩ := pow_omega_bound k (by omega) (1 / 60 : ℝ) (by positivity)
  obtain ⟨C_xi, hC_xi_pos, hC_xi⟩ := sum_oddSqfreeKernel_inv_sqrt_le
  let C_big : ℝ := 5 * C_det * C_om * C_xi + ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * C_om
  let C_final : ℝ := max ((X0 : ℝ) ^ 2) C_big
  refine ⟨C_final, le_trans (by positivity) (le_max_left _ _), fun X hX1 => ?_⟩
  by_cases hX_lt : X < X0
  · have htriv : (Nontriv k X).card ≤ X ^ 4 := by
      have hsub : Nontriv k X ⊆ (((Icc 1 X ×ˢ Icc 1 X) ×ˢ Icc 1 X) ×ˢ Icc 1 X).image
          (fun t => (t.1.1.1, t.1.1.2, t.1.2, t.2)) := Finset.filter_subset _ _
      calc (Nontriv k X).card
          ≤ ((((Icc 1 X ×ˢ Icc 1 X) ×ˢ Icc 1 X) ×ˢ Icc 1 X).image _).card :=
            Finset.card_le_card hsub
        _ ≤ (((Icc 1 X ×ˢ Icc 1 X) ×ˢ Icc 1 X) ×ˢ Icc 1 X).card := Finset.card_image_le
        _ = X ^ 4 := by simp [Finset.card_product, Nat.card_Icc]; ring
    have hX4 : ((Nontriv k X).card : ℝ) ≤ (X : ℝ) ^ 4 := by exact_mod_cast htriv
    have hX2_le : (X : ℝ) ^ 2 ≤ (X0 : ℝ) ^ 2 := by
      have : (X : ℝ) ≤ (X0 : ℝ) := by exact_mod_cast hX_lt.le
      nlinarith
    calc ((Nontriv k X).card : ℝ)
        ≤ (X : ℝ) ^ 4 := hX4
      _ = (X : ℝ) ^ 2 * (X : ℝ) ^ 2 := by ring
      _ ≤ (X0 : ℝ) ^ 2 * (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hX2_le (by positivity)
      _ ≤ C_final * (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hX_ge : X0 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  -- Partition Nontriv k X by v1 = z - x ∈ Icc 1 X
  have hv1_cover : Nontriv k X ⊆ (Icc 1 X).biUnion fun v1 =>
      (Nontriv k X).filter fun q => q.2.2.1 - q.1 = v1 := by
    intro q hq
    rcases q with ⟨x, y, z, w⟩
    rw [mem_nontriv] at hq
    exact mem_biUnion.mpr ⟨z - x, mem_Icc.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨mem_nontriv.mpr hq, rfl⟩⟩
  -- Bound each v1-fiber
  have hv1_bound : ∀ v1 ∈ Icc 1 X,
      (((Nontriv k X).filter fun q => q.2.2.1 - q.1 = v1).card : ℝ) ≤
        C_om * (X : ℝ) ^ ((1 : ℝ) / 60) *
          (5 * C_det * ((oddSqfreeKernel v1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
            (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) +
           ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20)) := by
    intro v1 hv1_mem
    rw [mem_Icc] at hv1_mem
    set ξ : ℕ := oddSqfreeKernel v1
    have hξ1 : 1 ≤ ξ := oddSqfreeKernel_pos v1
    have hξ_dvd : ξ ∣ v1 := oddSqfreeKernel_dvd v1
    have hξ_sf : Squarefree ξ := oddSqfreeKernel_squarefree v1
    have hξ_le : ξ ≤ X := (Nat.le_of_dvd (by omega) hξ_dvd).trans hv1_mem.2
    have : NeZero ξ := ⟨by omega⟩
    set S_v1 := (Nontriv k X).filter fun q => q.2.2.1 - q.1 = v1
    let roots : Finset (ZMod ξ) := Finset.univ.filter fun lam : ZMod ξ => lam ^ k = 1
    have hlam_cover : S_v1 ⊆ roots.biUnion fun lam =>
        S_v1.filter fun q => (ξ : ℤ) ∣ (q.2.2.2 : ℤ) - (lam.val : ℤ) * (q.2.1 : ℤ) := by
      intro q hq
      rcases q with ⟨x, y, z, w⟩
      have hq' := mem_filter.mp hq
      have hnt := mem_nontriv.mp hq'.1
      have hzx : z - x = v1 := hq'.2
      have hdvd_zx : (ξ : ℤ) ∣ (z : ℤ) - (x : ℤ) := by
        have : (z : ℤ) - (x : ℤ) = (v1 : ℤ) := by omega
        rw [this]; exact_mod_cast hξ_dvd
      have hdvd_pow : (ξ : ℤ) ∣ (w : ℤ) ^ k - (y : ℤ) ^ k := by
        have heq : (w : ℤ) ^ k - (y : ℤ) ^ k = (z : ℤ) ^ k - (x : ℤ) ^ k := by
          have : (w : ℤ) ^ k + (x : ℤ) ^ k = (y : ℤ) ^ k + (z : ℤ) ^ k := by
            exact_mod_cast hnt.2.2.2.2.2.2.2.2.2.2.2
          linarith
        rw [heq]
        exact dvd_trans hdvd_zx (sub_dvd_pow_sub_pow (z : ℤ) (x : ℤ) k)
      obtain ⟨lam, hlam1, hlam_dvd⟩ := lattice_cover_pow_sub k (by omega) ξ hξ_sf (w : ℤ) (y : ℤ) hdvd_pow
      exact mem_biUnion.mpr ⟨lam, mem_filter.mpr ⟨mem_univ lam, hlam1⟩, mem_filter.mpr ⟨hq, hlam_dvd⟩⟩
    have hroots_card : (roots.card : ℝ) ≤ C_om * (X : ℝ) ^ ((1 : ℝ) / 60) := by
      have h1 : roots.card ≤ k ^ ξ.primeFactors.card := zmod_pow_eq_one_card k (by omega) ξ hξ_sf
      have h2 : (roots.card : ℝ) ≤ (k : ℝ) ^ ξ.primeFactors.card := by exact_mod_cast h1
      have h3 : (k : ℝ) ^ ξ.primeFactors.card ≤ C_om * (ξ : ℝ) ^ ((1 : ℝ) / 60) := hC_om ξ hξ1
      have h4 : (ξ : ℝ) ^ ((1 : ℝ) / 60) ≤ (X : ℝ) ^ ((1 : ℝ) / 60) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hξ_le) (by positivity)
      exact (h2.trans h3).trans (mul_le_mul_of_nonneg_left h4 hC_om_pos.le)
    have hsum_nat : S_v1.card ≤ ∑ lam ∈ roots,
        (S_v1.filter fun q => (ξ : ℤ) ∣ (q.2.2.2 : ℤ) - (lam.val : ℤ) * (q.2.1 : ℤ)).card :=
      (Finset.card_le_card hlam_cover).trans Finset.card_biUnion_le
    calc (S_v1.card : ℝ)
        ≤ ∑ lam ∈ roots,
            ((S_v1.filter fun q => (ξ : ℤ) ∣ (q.2.2.2 : ℤ) - (lam.val : ℤ) * (q.2.1 : ℤ)).card : ℝ) := by
          exact_mod_cast hsum_nat
      _ ≤ ∑ _lam ∈ roots,
            (5 * C_det * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) *
              (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) +
             ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20)) :=
          Finset.sum_le_sum fun lam _ =>
            lam_fiber_bound hk hX1 hv1_mem.1 hv1_mem.2 hξ1 hξ_le hC_det_pos
              (fun d hd2 hdk => hdet_all d hd2 hdk X hX_ge) lam.val
      _ = (roots.card : ℝ) *
            (5 * C_det * ((ξ : ℝ)) ^ (-(1 / 2 : ℝ)) *
              (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) +
             ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hroots_card (by positivity)
  -- Sum over v1 ∈ Icc 1 X
  have htotal_nat : (Nontriv k X).card ≤ ∑ v1 ∈ Icc 1 X,
      ((Nontriv k X).filter fun q => q.2.2.1 - q.1 = v1).card :=
    (Finset.card_le_card hv1_cover).trans Finset.card_biUnion_le
  have hsum_v1 : ((Nontriv k X).card : ℝ) ≤
      5 * C_det * C_om * (X : ℝ) ^ ((1 : ℝ) / 60) *
        (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) *
        (∑ v1 ∈ Icc 1 X, ((oddSqfreeKernel v1 : ℝ)) ^ (-(1 / 2 : ℝ))) +
      ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * C_om * (X : ℝ) ^ ((1 : ℝ) / 60) *
        (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20) * (X : ℝ) := by
    have h1 : ((Nontriv k X).card : ℝ) ≤ ∑ v1 ∈ Icc 1 X,
        (((Nontriv k X).filter fun q => q.2.2.1 - q.1 = v1).card : ℝ) := by
      exact_mod_cast htotal_nat
    refine h1.trans ((Finset.sum_le_sum hv1_bound).trans (le_of_eq ?_))
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine sum_congr rfl fun v1 _ => by ring
    · rw [Finset.sum_const, Nat.card_Icc, show X + 1 - 1 = X by omega, nsmul_eq_mul]; ring
  have hterm1 : 5 * C_det * C_om * (X : ℝ) ^ ((1 : ℝ) / 60) *
      (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) *
      (∑ v1 ∈ Icc 1 X, ((oddSqfreeKernel v1 : ℝ)) ^ (-(1 / 2 : ℝ))) ≤
      5 * C_det * C_om * C_xi * (X : ℝ) ^ 2 := by
    have hxi := hC_xi X hX1
    have hexp : (1 : ℝ) / 60 + ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) + (1 / 2 + 1 / 60) ≤ 2 := by
      have hk3 : (3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k - 1 by omega)
      have hdiv : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) hk3
      linarith
    calc 5 * C_det * C_om * (X : ℝ) ^ ((1 : ℝ) / 60) *
          (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) *
          (∑ v1 ∈ Icc 1 X, ((oddSqfreeKernel v1 : ℝ)) ^ (-(1 / 2 : ℝ)))
        ≤ 5 * C_det * C_om * (X : ℝ) ^ ((1 : ℝ) / 60) *
            (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) *
            (C_xi * (X : ℝ) ^ ((1 / 2 : ℝ) + 1 / 60)) :=
          mul_le_mul_of_nonneg_left hxi (by positivity)
      _ = 5 * C_det * C_om * C_xi *
            ((X : ℝ) ^ ((1 : ℝ) / 60) * (X : ℝ) ^ ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) *
              (X : ℝ) ^ ((1 / 2 : ℝ) + 1 / 60)) := by ring
      _ = 5 * C_det * C_om * C_xi *
            (X : ℝ) ^ ((1 : ℝ) / 60 + ((1 : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) + 1 / 20) + (1 / 2 + 1 / 60)) := by
          rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      _ ≤ 5 * C_det * C_om * C_xi * (X : ℝ) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp) (by positivity)
      _ = 5 * C_det * C_om * C_xi * (X : ℝ) ^ 2 := by rw [Real.rpow_two]
  have hterm2 : ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * C_om * (X : ℝ) ^ ((1 : ℝ) / 60) *
      (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20) * (X : ℝ) ≤
      ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * C_om * (X : ℝ) ^ 2 := by
    have hpow : (X : ℝ) ^ ((1 : ℝ) / 60) * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20) * (X : ℝ) =
        (X : ℝ) ^ ((1 : ℝ) / 60 + (1 / 2 + 1 / 20) + 1) := by
      conv_lhs => rw [← Real.rpow_add hX_pos]
      conv_rhs => rw [Real.rpow_add hX_pos, Real.rpow_one]
    have hexp : (1 : ℝ) / 60 + (1 / 2 + 1 / 20) + 1 ≤ 2 := by norm_num
    calc ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * C_om * (X : ℝ) ^ ((1 : ℝ) / 60) *
          (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20) * (X : ℝ)
        = ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * C_om *
            ((X : ℝ) ^ ((1 : ℝ) / 60) * (X : ℝ) ^ ((1 : ℝ) / 2 + 1 / 20) * (X : ℝ)) := by ring
      _ = ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * C_om *
            (X : ℝ) ^ ((1 : ℝ) / 60 + (1 / 2 + 1 / 20) + 1) := by rw [hpow]
      _ ≤ ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * C_om * (X : ℝ) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp) (by positivity)
      _ = ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * C_om * (X : ℝ) ^ 2 := by rw [Real.rpow_two]
  calc ((Nontriv k X).card : ℝ)
      ≤ 5 * C_det * C_om * C_xi * (X : ℝ) ^ 2 +
        ((k - 2) ^ 2 : ℕ) * (k : ℝ) * C_det * C_om * (X : ℝ) ^ 2 :=
        hsum_v1.trans (add_le_add hterm1 hterm2)
    _ = C_big * (X : ℝ) ^ 2 := by dsimp only [C_big]; ring
    _ ≤ C_final * (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Erdos323Binary

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R1.H1 := by
  intro k hk
  refine Erdos323Binary.reduction_to_nontriv k hk ?_
  by_cases hk3 : k = 3
  · subst hk3
    exact Erdos323Binary.nontriv_three_bound
  · exact Erdos323Binary.nontriv_ge_four_bound k (by omega)
