import OMAStatements.S_mo_454946

/-!
Finite packing bounds for Arsenii Sagdeev's MathOverflow question 454946.
For centers in a cube of radius n and a shape of radius R, periodic repetition
gives a lower bound with side length 2(n+R)+1. Averaging translated windows
gives an upper bound with side length 2n+1.

The application concerns the gap below density one in dimension three.
Demaine and Langerman, arXiv:2610.12392, Theorem 1.1 and Section 3,
prove undecidability of tiling the whole lattice by a single polycube.
This motivates the finite obstruction in H1. H2 asks for effective separation
only for rational subunit optima. The missing-difference interpretation of
packings appears in Candela, Chamizo and Córdoba, arXiv:2408.09301, Section 3.1.
-/

namespace OMA.R_mo_454946_R1

open Finset Filter OMA.S_mo_454946
open scoped Topology Classical

theorem mem_cube {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ Icc (-(n : Fin d → ℤ)) n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  rw [mem_Icc]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem card_cube (d n : ℕ) : (Icc (-(n : Fin d → ℤ)) n).card = (2 * n + 1) ^ d := by
  rw [Pi.Icc_eq]
  change (Fintype.piFinset fun _ : Fin d => Icc (-(n : ℤ)) n).card = _
  simp [Fintype.card_piFinset, Int.card_Icc, two_mul]
  congr 1
  omega

theorem add_mem_cube {d n r : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ Icc (-(n : Fin d → ℤ)) n) (hy : y ∈ Icc (-(r : Fin d → ℤ)) r) :
    x + y ∈ Icc (-((n + r : ℕ) : Fin d → ℤ)) ((n + r : ℕ) : Fin d → ℤ) := by
  apply mem_cube.mpr
  intro i
  have h := mem_cube.mp hx i
  have h' := mem_cube.mp hy i
  simp only [Pi.add_apply, Nat.cast_add]
  omega

theorem sub_mem_cube {d n r : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ Icc (-(n : Fin d → ℤ)) n) (hy : y ∈ Icc (-(r : Fin d → ℤ)) r) :
    x - y ∈ Icc (-((n + r : ℕ) : Fin d → ℤ)) ((n + r : ℕ) : Fin d → ℤ) := by
  apply mem_cube.mpr
  intro i
  have h := mem_cube.mp hx i
  have h' := mem_cube.mp hy i
  simp only [Pi.sub_apply, Nat.cast_add]
  omega

theorem lowerDensity_eq_count {d : ℕ} (U : Set (Fin d → ℤ)) :
    lowerDensity U = liminf (fun n : ℕ =>
      (((Icc (-(n : Fin d → ℤ)) n).filter (· ∈ U)).card : ℝ) / (2 * n + 1 : ℝ) ^ d) atTop := by
  unfold lowerDensity
  congr 1
  funext n
  have he : U ∩ {x : Fin d → ℤ | ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n} =
      (((Icc (-(n : Fin d → ℤ)) n).filter (· ∈ U)) : Set (Fin d → ℤ)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, mem_filter, mem_cube, and_comm]
  rw [he, Set.ncard_coe_finset]

theorem window_fraction_le_one {d : ℕ} (U : Set (Fin d → ℤ)) (n : ℕ) :
    (((Icc (-(n : Fin d → ℤ)) n).filter (· ∈ U)).card : ℝ) / (2 * n + 1 : ℝ) ^ d ≤ 1 := by
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_cube d n)

theorem lowerDensity_le_one {d : ℕ} (U : Set (Fin d → ℤ)) : lowerDensity U ≤ 1 := by
  rw [lowerDensity_eq_count]
  apply liminf_le_of_frequently_le
  · exact (Eventually.of_forall (window_fraction_le_one U)).frequently
  · apply isBoundedUnder_of_eventually_ge (a := 0)
    exact Eventually.of_forall fun n => by change 0 ≤ (_ : ℝ) / _; positivity

/-- Double count pairs consisting of a center and a position in a small window. -/
theorem sliding_window {d m n K : ℕ} {S C : Finset (Fin d → ℤ)}
    (hC : C ⊆ Icc (-(m : Fin d → ℤ)) m)
    (hp : ∀ a ∈ C, ∀ b ∈ C, ∀ s ∈ S, ∀ u ∈ S, a + s = b + u → a = b)
    (cap : ∀ B ⊆ Icc (-(n : Fin d → ℤ)) n,
      (∀ a ∈ B, ∀ b ∈ B, ∀ s ∈ S, ∀ u ∈ S, a + s = b + u → a = b) → B.card * S.card ≤ K) :
    (C.card * (2 * n + 1) ^ d) * S.card ≤ (2 * (m + n) + 1) ^ d * K := by
  let Q (k : ℕ) := Icc (-(k : Fin d → ℤ)) k
  let window (t : Fin d → ℤ) := (Q n).filter (fun v => t + v ∈ C)
  have hwin (t) : (window t).card * S.card ≤ K := by
    apply cap _ (filter_subset _ _)
    intro a ha b hb s hs u hu he
    apply add_left_cancel (a := t)
    exact hp _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 s hs u hu
      (by simpa only [add_assoc] using congrArg (t + ·) he)
  let cells := (Q (m + n)).sigma window
  have hcount : (C ×ˢ Q n).card ≤ cells.card := by
    apply card_le_card_of_injOn (fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
      (⟨p.1 - p.2, p.2⟩ : Σ _ : Fin d → ℤ, Fin d → ℤ))
    · rintro ⟨a, v⟩ h
      obtain ⟨ha, hv⟩ := mem_product.mp h
      exact mem_sigma.mpr ⟨sub_mem_cube (hC ha) hv, mem_filter.mpr ⟨hv, by simpa using ha⟩⟩
    · rintro ⟨a, v⟩ _ ⟨b, w⟩ _ he
      have hv : v = w := congrArg (fun p : Σ _ : Fin d → ℤ, Fin d → ℤ => p.2) he
      have hab : a - v = b - w := congrArg Sigma.fst he
      subst w
      exact Prod.ext (sub_left_inj.mp hab) rfl
  rw [card_product, show (Q n).card = _ from card_cube d n] at hcount
  calc
    _ ≤ cells.card * S.card := Nat.mul_le_mul_right _ hcount
    _ = ∑ t ∈ Q (m + n), (window t).card * S.card := by rw [← Finset.sum_mul, Finset.card_sigma]
    _ ≤ ∑ _t ∈ Q (m + n), K := Finset.sum_le_sum fun t _ => hwin t
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, show (Q (m + n)).card = _ from card_cube d (m + n)]; simp

/-- A cap on all finite packings in one window bounds the global density. -/
theorem packing_upper {d n R K : ℕ} {S : Finset (Fin d → ℤ)}
    (hS : S ⊆ Icc (-(R : Fin d → ℤ)) R)
    (cap : ∀ B ⊆ Icc (-(n : Fin d → ℤ)) n,
      (∀ a ∈ B, ∀ b ∈ B, ∀ s ∈ S, ∀ u ∈ S, a + s = b + u → a = b) → B.card * S.card ≤ K) :
    packingDensity S ≤ (K : ℝ) / (2 * n + 1 : ℝ) ^ d := by
  let Q (k : ℕ) := Icc (-(k : Fin d → ℤ)) k
  let D : ℝ := K / (2 * n + 1 : ℝ) ^ d
  let ratio (m : ℕ) : ℝ := (2 * ((m : ℝ) + R + n) + 1) / (2 * m + 1)
  have hratio : Tendsto ratio atTop (𝓝 1) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds (1 + 2 * ((R : ℝ) + n)) 1 2
      (d :=  (2 : ℝ)) (by norm_num) using 1
    · funext m
      dsimp [ratio]
      ring
    · norm_num
  have hlim : Tendsto (fun m => ratio m ^ d * D) atTop (𝓝 D) := by
    simpa using (hratio.pow d).mul_const D
  apply csSup_le
  · exact ⟨_, ∅, by simp, rfl⟩
  rintro _ ⟨A, hA, rfl⟩
  let U := {x | ∃ a ∈ A, x ∈ translate a S}
  change lowerDensity U ≤ D
  rw [lowerDensity_eq_count, ← hlim.liminf_eq]
  apply liminf_le_liminf _ _ hlim.isCoboundedUnder_ge
  · apply Eventually.of_forall
    intro m
    let C := (Q (m + R)).filter (· ∈ A)
    have hp : ∀ a ∈ C, ∀ b ∈ C, ∀ s ∈ S, ∀ u ∈ S, a + s = b + u → a = b := by
      intro a ha b hb s hs u hu he
      by_contra hne
      exact Set.disjoint_left.mp (hA a (mem_filter.mp ha).2 b (mem_filter.mp hb).2 hne)
        ⟨s, hs, rfl⟩ ⟨u, hu, he⟩
    have hsub : (Q m).filter (· ∈ U) ⊆ (C ×ˢ S).image (fun p => p.1 + p.2) := by
      intro x hx
      obtain ⟨hx, a, ha, s, hs, rfl⟩ := mem_filter.mp hx
      have hb : a ∈ Q (m + R) := by simpa only [add_sub_cancel_right] using sub_mem_cube hx (hS hs)
      exact mem_image.mpr ⟨(a, s), mem_product.mpr ⟨mem_filter.mpr ⟨hb, ha⟩, hs⟩, rfl⟩
    have hcard := (card_le_card hsub).trans card_image_le
    rw [card_product] at hcard
    have hcNat : ((Q m).filter (· ∈ U)).card * (2 * n + 1) ^ d ≤ (2 * (m + R + n) + 1) ^ d * K := by
      calc
        _ ≤ (C.card * (2 * n + 1) ^ d) * S.card := by
          simpa only [Nat.mul_right_comm] using Nat.mul_le_mul_right ((2 * n + 1) ^ d) hcard
        _ ≤ _ := sliding_window (filter_subset _ _) hp cap
    have hc : (((Q m).filter (· ∈ U)).card : ℝ) * (2 * (n : ℝ) + 1) ^ d ≤
        (2 * ((m : ℝ) + R + n) + 1) ^ d * K := by exact_mod_cast hcNat
    dsimp only [ratio, D]
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = ((((Q m).filter (· ∈ U)).card : ℝ) * (2 * n + 1 : ℝ) ^ d) * (2 * m + 1 : ℝ) ^ d := by ring
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc (show 0 ≤ (2 * m + 1 : ℝ) ^ d by positivity)
  · apply isBoundedUnder_of_eventually_ge (a := 0)
    exact Eventually.of_forall fun m => by change 0 ≤ (_ : ℝ) / _; positivity

/-- The side length of the enclosing cube separates different period cells. -/
theorem period_unique {d r : ℕ} {z w u v : Fin d → ℤ}
    (hu : u ∈ Icc (-(r : Fin d → ℤ)) r) (hv : v ∈ Icc (-(r : Fin d → ℤ)) r)
    (he : ((2 * r + 1 : ℕ) : ℤ) • z + u = ((2 * r + 1 : ℕ) : ℤ) • w + v) :
    z = w ∧ u = v := by
  let L : ℤ := 2 * (r : ℤ) + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hz : z = w := by
    funext i
    have huu := mem_cube.mp hu i
    have hvv := mem_cube.mp hv i
    have h := congrFun he i
    change ((2 * r + 1 : ℕ) : ℤ) * z i + u i = ((2 * r + 1 : ℕ) : ℤ) * w i + v i at h
    push_cast at h
    change L * z i + u i = L * w i + v i at h
    rcases lt_trichotomy (z i) (w i) with hlt | heq | hgt
    · have hh := mul_le_mul_of_nonneg_left (show z i + 1 ≤ w i by omega) hL
      dsimp [L] at *
      nlinarith
    · exact heq
    · have hh := mul_le_mul_of_nonneg_left (show w i + 1 ≤ z i by omega) hL
      dsimp [L] at *
      nlinarith
  exact ⟨hz, add_left_cancel (hz ▸ he)⟩

theorem period_mem {d k r : ℕ} {z u : Fin d → ℤ}
    (hz : z ∈ Icc (-(k : Fin d → ℤ)) k) (hu : u ∈ Icc (-(r : Fin d → ℤ)) r) :
    ((2 * r + 1 : ℕ) : ℤ) • z + u ∈ Icc (-((k * (2 * r + 1) + r : ℕ) : Fin d → ℤ))
      ((k * (2 * r + 1) + r : ℕ) : Fin d → ℤ) := by
  apply mem_cube.mpr
  intro i
  have h := mem_cube.mp hz i
  have h' := mem_cube.mp hu i
  have hL : 0 ≤ (2 * (r : ℤ) + 1) := by positivity
  have hl := mul_le_mul_of_nonneg_left h.1 hL
  have hr := mul_le_mul_of_nonneg_left h.2 hL
  change -((k * (2 * r + 1) + r : ℕ) : ℤ) ≤ ((2 * r + 1 : ℕ) : ℤ) * z i + u i ∧
    ((2 * r + 1 : ℕ) : ℤ) * z i + u i ≤ ((k * (2 * r + 1) + r : ℕ) : ℤ)
  push_cast
  constructor <;> nlinarith

/-- Repeat a finite packing on the lattice of period 2(n+R)+1. -/
theorem packing_lower {d n R : ℕ} {S C : Finset (Fin d → ℤ)}
    (hS : S ⊆ Icc (-(R : Fin d → ℤ)) R) (hC : C ⊆ Icc (-(n : Fin d → ℤ)) n)
    (hp : ∀ a ∈ C, ∀ b ∈ C, ∀ s ∈ S, ∀ u ∈ S, a + s = b + u → a = b) :
    (C.card : ℝ) * S.card / (2 * ((n : ℝ) + R) + 1) ^ d ≤ packingDensity S := by
  let Q (k : ℕ) := Icc (-(k : Fin d → ℤ)) k
  let r := n + R
  let L := 2 * r + 1
  let A := {a : Fin d → ℤ | ∃ z : Fin d → ℤ, ∃ c ∈ C, a = (L : ℤ) • z + c}
  let U := {x | ∃ a ∈ A, x ∈ translate a S}
  have hpos : 0 < L := by dsimp [L]; omega
  have hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (translate a S) (translate b S) := by
    rintro _ ⟨z, c, hc, rfl⟩ _ ⟨w, e, he, rfl⟩ hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hx⟩
    simp only [add_assoc] at hx
    obtain ⟨rfl, hy⟩ := period_unique (add_mem_cube (hC hc) (hS hs)) (add_mem_cube (hC he) (hS ht)) hx
    exact hne (congrArg (_ + ·) (hp _ hc _ he _ hs _ ht hy))
  have hsup : lowerDensity U ≤ packingDensity S := by
    unfold packingDensity
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro _ ⟨T, _, rfl⟩
      exact lowerDensity_le_one _
    · exact ⟨A, hA, rfl⟩
  -- Count the fully contained grid cells and the distinct covered sites in each.
  have fullCells (k m : ℕ) (hm : k * L + r ≤ m) :
      (2 * k + 1) ^ d * (C.card * S.card) ≤ ((Q m).filter (· ∈ U)).card := by
    rw [← card_cube d k, ← card_product, ← card_product]
    apply card_le_card_of_injOn (fun p : (Fin d → ℤ) × ((Fin d → ℤ) × (Fin d → ℤ)) =>
      (L : ℤ) • p.1 + (p.2.1 + p.2.2))
    · rintro ⟨z, c, s⟩ h
      obtain ⟨hz, hcs⟩ := mem_product.mp h
      obtain ⟨hc, hs⟩ := mem_product.mp hcs
      apply mem_filter.mpr
      constructor
      · have hb := period_mem hz (add_mem_cube (hC hc) (hS hs))
        apply mem_cube.mpr
        intro i
        have hi := mem_cube.mp hb i
        exact ⟨le_trans (neg_le_neg (by exact_mod_cast hm)) hi.1,
          le_trans hi.2 (by exact_mod_cast hm)⟩
      · exact ⟨_, ⟨z, c, hc, rfl⟩, s, hs, (add_assoc _ _ _).symm⟩
    · rintro ⟨z, c, s⟩ h1 ⟨w, e, t⟩ h2 heq
      obtain ⟨_, hcs⟩ := mem_product.mp h1
      obtain ⟨hc, hs⟩ := mem_product.mp hcs
      obtain ⟨_, het⟩ := mem_product.mp h2
      obtain ⟨he, ht⟩ := mem_product.mp het
      obtain ⟨rfl, h⟩ := period_unique (add_mem_cube (hC hc) (hS hs)) (add_mem_cube (hC he) (hS ht)) heq
      obtain rfl := hp _ hc _ he _ hs _ ht h
      obtain rfl := add_left_cancel h
      rfl
  apply le_trans _ hsup
  rw [lowerDensity_eq_count]
  -- An arbitrary observation radius differs from a full-cell boundary by at most one period.
  let k (m : ℕ) := (m - r) / L
  have hk : Tendsto k atTop atTop := by
    apply (Nat.tendsto_div_const_atTop hpos.ne').comp
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨b + r, fun m hm => by change b ≤ m - r; omega⟩
  let ratio (j : ℕ) : ℝ := (2 * (j : ℝ) + 1) / (2 * j + 3)
  have hratio : Tendsto ratio atTop (𝓝 1) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 3 2 (d :=  (2 : ℝ)) (by norm_num) using 1
    · funext j
      dsimp [ratio]
      ring
    · norm_num
  let D := (C.card : ℝ) * S.card / (L : ℝ) ^ d
  have hlim : Tendsto (fun m => (ratio (k m)) ^ d * D) atTop (𝓝 D) := by
    simpa using ((hratio.comp hk).pow d).mul_const D
  have hD : D = (C.card : ℝ) * S.card / (2 * ((n : ℝ) + R) + 1) ^ d := by simp [D, L, r]
  rw [← hD, ← hlim.liminf_eq]
  apply liminf_le_liminf _ hlim.isBoundedUnder_ge _
  · filter_upwards [eventually_ge_atTop r] with m hm
    have hm1 : k m * L + r ≤ m := by
      have h := Nat.div_mul_le_self (m - r) L
      change (m - r) / L * L + r ≤ m
      omega
    have hm2 : m ≤ (k m + 1) * L + r := by
      have hd := Nat.div_add_mod (m - r) L
      have hr := Nat.mod_lt (m - r) hpos
      dsimp only [k]
      rw [Nat.add_mul, one_mul]
      rw [Nat.mul_comm L] at hd
      omega
    have hside : 2 * m + 1 ≤ L * (2 * k m + 3) := by
      calc
        _ ≤ 2 * ((k m + 1) * L + r) + 1 := by omega
        _ = _ := by dsimp only [L]; ring
    have hc : (2 * (k m : ℝ) + 1) ^ d * ((C.card : ℝ) * S.card) ≤ ((Q m).filter (· ∈ U)).card := by
      exact_mod_cast fullCells (k m) m hm1
    have hv : (2 * (m : ℝ) + 1) ^ d ≤ ((L : ℝ) * (2 * (k m : ℝ) + 3)) ^ d := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast hside
    have hL : 0 < (L : ℝ) := by exact_mod_cast hpos
    dsimp only [ratio, D]
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ((Q m).filter (· ∈ U)).card * ((L : ℝ) * (2 * (k m : ℝ) + 3)) ^ d :=
        mul_le_mul hc hv (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · apply IsBoundedUnder.isCoboundedUnder_ge
    exact isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall (window_fraction_le_one U))

/-- The three-dimensional margin loss is smaller than 1/(b+1) at this scale. -/
theorem cubic_margin {n R b : ℕ} (hn : 4 * (R + 1) * (b + 1) ≤ n) :
    (b : ℝ) / (b + 1) < (2 * (n : ℝ) + 1) ^ 3 / (2 * ((n : ℝ) + R) + 1) ^ 3 := by
  let L := 2 * (n : ℝ) + 1
  let U := 2 * ((n : ℝ) + R) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hLU : L ≤ U := by dsimp [L, U]; linarith [show 0 ≤ (R : ℝ) by positivity]
  have hs : L ^ 2 + L * U + U ^ 2 ≤ 3 * U ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hLU hU.le, pow_le_pow_left₀ hL.le hLU 2]
  have hc : U ^ 3 - L ^ 3 ≤ 6 * (R : ℝ) * U ^ 2 := by
    calc
      _ = (2 * (R : ℝ)) * (L ^ 2 + L * U + U ^ 2) := by dsimp [U, L]; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (R : ℝ) by positivity)]
  have hscale : 6 * (R : ℝ) * (b + 1) < U := by
    have h : (4 : ℝ) * (R + 1) * (b + 1) ≤ n := by exact_mod_cast hn
    dsimp [U]
    nlinarith [show 0 ≤ (R : ℝ) by positivity, show 0 ≤ (b : ℝ) by positivity,
      show 0 ≤ (R : ℝ) * (b : ℝ) by positivity]
  change (b : ℝ) / (b + 1) < L ^ 3 / U ^ 3
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right hscale (sq_pos_of_pos hU),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ (b : ℝ) + 1 by positivity)]

/-- No computable window cutoff detects every connected three-dimensional shape
whose finite packing score eventually drops strictly below the window volume.
The score counts all sites covered by centers in the cube, including those
covered beyond its boundary. -/
def H1 : Prop :=
  let Q (r : ℕ) := Finset.Icc (-(r : Fin 3 → ℤ)) r
  let connected (S : Finset (Fin 3 → ℤ)) := ∀ x ∈ S, ∀ y ∈ S,
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧
      (∑ i, (a i - b i).natAbs) = 1) x y
  let fits (S C : Finset (Fin 3 → ℤ)) := ∀ a ∈ C, ∀ b ∈ C,
    ∀ s ∈ S, ∀ u ∈ S, a + s = b + u → a = b
  ∀ cutoff : ℕ → ℕ, Computable cutoff →
    ∃ (R : ℕ) (S : Finset (Fin 3 → ℤ)), S ⊆ Q R ∧ connected S ∧
      ∃ n m : ℕ, cutoff R ≤ n ∧
        (∃ C ⊆ Q n, fits S C ∧ (2 * n + 1) ^ 3 ≤ C.card * S.card) ∧
        (∀ C ⊆ Q m, fits S C → C.card * S.card < (2 * m + 1) ^ 3)

/-- A computable bound in terms of the shape radius separates rational
subunit optima for connected three-dimensional shapes from one. -/
def H2 : Prop :=
  let connected (S : Finset (Fin 3 → ℤ)) := ∀ x ∈ S, ∀ y ∈ S,
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧
      (∑ i, (a i - b i).natAbs) = 1) x y
  ∃ B : ℕ → ℕ, Computable B ∧ ∀ (R : ℕ) (S : Finset (Fin 3 → ℤ)),
    S ⊆ Finset.Icc (-(R : Fin 3 → ℤ)) R → connected S →
    ∀ q : ℚ, (q : ℝ) = OMA.S_mo_454946.packingDensity S → q < 1 →
      q ≤ (B R : ℚ) / (B R + 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_454946.main := by
  intro h₁ h₂
  obtain ⟨B, hB, hgap⟩ := h₂
  have hcut : Computable (fun R : ℕ => 4 * (R + 1) * (B R + 1)) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 4)
        (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)))
      (Primrec.nat_add.to_comp.comp hB (Computable.const 1))
  obtain ⟨R, S, hS, hconn, n, m, hn, ⟨C, hC, hfit, hvol⟩, hcap⟩ := h₁ _ hcut
  have hsmall : packingDensity S < 1 := by
    let vol := (2 * m + 1) ^ 3
    have hv : 0 < vol := by dsimp [vol]; positivity
    have hu := packing_upper (n := m) (K := vol - 1) hS (fun T hT hp => by
      have h : T.card * S.card < vol := hcap T hT hp
      omega)
    apply hu.trans_lt
    apply (div_lt_one (by positivity)).mpr
    exact_mod_cast (show vol - 1 < vol by omega)
  have hlarge : (B R : ℝ) / (B R + 1) < packingDensity S := by
    apply (cubic_margin hn).trans_le
    apply le_trans _ (packing_lower hS hC hfit)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hvol
  refine ⟨3, by decide, S, ?_⟩
  rintro ⟨q, hq⟩
  have hq1 : q < 1 := by exact_mod_cast (show (q : ℝ) < 1 from hq ▸ hsmall)
  have hbound := hgap R S hS hconn q hq hq1
  have hreal := (Rat.cast_le (K := ℝ)).2 hbound
  push_cast at hreal
  exact hlarge.not_ge (hq ▸ hreal)

end OMA.R_mo_454946_R1
