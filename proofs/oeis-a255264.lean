import OMAStatements.S_oeis_a255264

/-!
Proof of OEIS A255264 (`OMA.S_oeis_a255264.main`):
`A147562(A048645(n)) = A032925(A209492(n - 1))` for all `n ≥ 1`.

Proof outline:
1. Symmetry & diagonal barrier: `gen g` has full `D_4` symmetry, so every diagonal cell `(x, y)`
   with `|x| = |y|` and `(x, y) ≠ (0, 0)` always has an even number of ON neighbors (`≠ 1`),
   separating the four open wedges.
2. Applegate–Pol–Sloane quadrant decomposition (`decomp_of`): by induction on `k`, the full
   diamond shell `{|x| + |y| = 2^k - 1}` is ON in `gen (2^k - 1)`, the ball `{|x| + |y| ≤ 2^k - 1}`
   freezes for all `g ≥ 2^k - 1`, and for all `s < 2^k`, `gen (2^k + s)` is the disjoint union
   of `gen (2^k - 1)` and four rotated shifted copies of `(gen s).filter nonWest`.
3. Counting gives `3 * uw (2^k) + 1 = 4^(k+1)` and `uw (2^k + 2^m) = uw (2^k) + 4^(m+1)` (`m < k`).
4. Bijective `Nat.nth` formulas evaluate `A048645 n` via the triangular index `(k, m)` of
   `A209492 (n - 1)` and `A032925 m` via the bijective base-2 to base-4 `{1, 2}` map `g4`,
   whose values at `2^k + 2^(m+1) - 1` match `uw` directly.
-/

namespace OMAOESA255264

open OMA.S_oeis_a255264

lemma nth_eq_of_strictMono_range {p : ℕ → Prop} [DecidablePred p] {f : ℕ → ℕ}
    (hf : StrictMono f) (hp : ∀ x, p x ↔ ∃ i, f i = x) (i : ℕ) :
    Nat.nth p i = f i := by
  have hpi : p (f i) := (hp (f i)).mpr ⟨i, rfl⟩
  have hcount : Nat.count p (f i) = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (f i)).filter p = (Finset.range i).image f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hx_lt, hpx⟩
        obtain ⟨j, rfl⟩ := (hp x).mp hpx
        exact ⟨j, hf.lt_iff_lt.mp hx_lt, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hf hj, (hp (f j)).mpr ⟨j, rfl⟩⟩
    rw [hset, Finset.card_image_of_injective _ hf.injective, Finset.card_range]
  conv_lhs => rw [← hcount]
  exact Nat.nth_count hpi

/-! ### Part 1: Ulam–Warburton D_4 symmetries, diagonal barrier, and `ℓ^1` bound -/

def l1 (c : ℤ × ℤ) : ℕ := c.1.natAbs + c.2.natAbs

def rot (c : ℤ × ℤ) : ℤ × ℤ := (-c.2, c.1)

def rotEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun c := (-c.2, c.1)
  invFun c := (c.2, -c.1)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

def swapEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

def antiSwapEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun c := (-c.2, -c.1)
  invFun c := (-c.2, -c.1)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

def negXEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun c := (-c.1, c.2)
  invFun c := (-c.1, c.2)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

lemma mem_nbrs_iff (c d : ℤ × ℤ) :
    d ∈ nbrs c ↔ d = c + (1, 0) ∨ d = c + (-1, 0) ∨ d = c + (0, 1) ∨ d = c + (0, -1) := by
  simp [nbrs, Finset.mem_insert, Finset.mem_singleton]

lemma mem_nbrs_mk_iff (x y u v : ℤ) :
    (u, v) ∈ nbrs (x, y) ↔
      (u = x + 1 ∧ v = y) ∨ (u = x - 1 ∧ v = y) ∨
      (u = x ∧ v = y + 1) ∨ (u = x ∧ v = y - 1) := by
  rw [mem_nbrs_iff]
  simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  omega

lemma nbrs_l1_le {c d : ℤ × ℤ} (h : d ∈ nbrs c) : l1 d ≤ l1 c + 1 ∧ l1 c ≤ l1 d + 1 := by
  rcases c with ⟨x, y⟩
  rcases d with ⟨u, v⟩
  rw [mem_nbrs_mk_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [l1] <;> omega

lemma image_nbrs_rot (c : ℤ × ℤ) : (nbrs c).image rotEquiv = nbrs (rotEquiv c) := by
  rcases c with ⟨x, y⟩
  ext ⟨u, v⟩
  simp only [Finset.mem_image, rotEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
    rw [mem_nbrs_mk_iff] at hab ⊢
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro huv
    rw [mem_nbrs_mk_iff] at huv
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine ⟨(x, y - 1), (mem_nbrs_mk_iff x y x (y - 1)).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
        by omega, by omega⟩
    · refine ⟨(x, y + 1), (mem_nbrs_mk_iff x y x (y + 1)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        by omega, by omega⟩
    · refine ⟨(x + 1, y), (mem_nbrs_mk_iff x y (x + 1) y).mpr (Or.inl ⟨rfl, rfl⟩),
        by omega, by omega⟩
    · refine ⟨(x - 1, y), (mem_nbrs_mk_iff x y (x - 1) y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        by omega, by omega⟩

lemma image_nbrs_swap (c : ℤ × ℤ) : (nbrs c).image swapEquiv = nbrs (swapEquiv c) := by
  rcases c with ⟨x, y⟩
  ext ⟨u, v⟩
  simp only [Finset.mem_image, swapEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
    rw [mem_nbrs_mk_iff] at hab ⊢
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro huv
    rw [mem_nbrs_mk_iff] at huv
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine ⟨(x, y + 1), (mem_nbrs_mk_iff x y x (y + 1)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        by omega, by omega⟩
    · refine ⟨(x, y - 1), (mem_nbrs_mk_iff x y x (y - 1)).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
        by omega, by omega⟩
    · refine ⟨(x + 1, y), (mem_nbrs_mk_iff x y (x + 1) y).mpr (Or.inl ⟨rfl, rfl⟩),
        by omega, by omega⟩
    · refine ⟨(x - 1, y), (mem_nbrs_mk_iff x y (x - 1) y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        by omega, by omega⟩

lemma image_nbrs_antiSwap (c : ℤ × ℤ) : (nbrs c).image antiSwapEquiv = nbrs (antiSwapEquiv c) := by
  rcases c with ⟨x, y⟩
  ext ⟨u, v⟩
  simp only [Finset.mem_image, antiSwapEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
    rw [mem_nbrs_mk_iff] at hab ⊢
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro huv
    rw [mem_nbrs_mk_iff] at huv
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine ⟨(x, y - 1), (mem_nbrs_mk_iff x y x (y - 1)).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
        by omega, by omega⟩
    · refine ⟨(x, y + 1), (mem_nbrs_mk_iff x y x (y + 1)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        by omega, by omega⟩
    · refine ⟨(x - 1, y), (mem_nbrs_mk_iff x y (x - 1) y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        by omega, by omega⟩
    · refine ⟨(x + 1, y), (mem_nbrs_mk_iff x y (x + 1) y).mpr (Or.inl ⟨rfl, rfl⟩),
        by omega, by omega⟩

lemma image_nbrs_negX (c : ℤ × ℤ) : (nbrs c).image negXEquiv = nbrs (negXEquiv c) := by
  rcases c with ⟨x, y⟩
  ext ⟨u, v⟩
  simp only [Finset.mem_image, negXEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
    rw [mem_nbrs_mk_iff] at hab ⊢
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro huv
    rw [mem_nbrs_mk_iff] at huv
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine ⟨(x - 1, y), (mem_nbrs_mk_iff x y (x - 1) y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        by omega, by omega⟩
    · refine ⟨(x + 1, y), (mem_nbrs_mk_iff x y (x + 1) y).mpr (Or.inl ⟨rfl, rfl⟩),
        by omega, by omega⟩
    · refine ⟨(x, y + 1), (mem_nbrs_mk_iff x y x (y + 1)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        by omega, by omega⟩
    · refine ⟨(x, y - 1), (mem_nbrs_mk_iff x y x (y - 1)).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
        by omega, by omega⟩

lemma mem_gen_equiv (σ : ℤ × ℤ ≃ ℤ × ℤ) (hσ0 : σ (0, 0) = (0, 0))
    (hσ_nbrs : ∀ c, (nbrs c).image σ = nbrs (σ c)) :
    ∀ g c, c ∈ gen g ↔ σ c ∈ gen g := by
  intro g
  induction g with
  | zero =>
    intro c
    simp only [gen, Finset.mem_singleton]
    constructor
    · rintro rfl; exact hσ0
    · intro h; exact σ.injective (h.trans hσ0.symm)
  | succ g ih =>
    intro c
    have hstep : ∀ u, u ∈ gen (g + 1) ↔
        u ∈ gen g ∨ (u ∉ gen g ∧ ((nbrs u).filter (· ∈ gen g)).card = 1) := by
      intro u
      simp only [gen, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro (hu | ⟨_, hu, hcard⟩)
        · exact Or.inl hu
        · exact Or.inr ⟨hu, hcard⟩
      · rintro (hu | ⟨hu, hcard⟩)
        · exact Or.inl hu
        · refine Or.inr ⟨?_, hu, hcard⟩
          have hpos : 0 < ((nbrs u).filter (· ∈ gen g)).card := by omega
          obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
          rw [Finset.mem_filter] at hd
          refine ⟨d, hd.2, ?_⟩
          have hu_in : u ∈ nbrs d := by
            rcases u with ⟨ux, uy⟩
            rcases d with ⟨dx, dy⟩
            rw [mem_nbrs_mk_iff] at hd ⊢
            rcases hd.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          exact hu_in
    have hcard_eq : ((nbrs c).filter (· ∈ gen g)).card =
        ((nbrs (σ c)).filter (· ∈ gen g)).card := by
      rw [← hσ_nbrs c]
      have hfilt : ((nbrs c).filter (· ∈ gen g)).image σ =
          ((nbrs c).image σ).filter (· ∈ gen g) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨hu, hug⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, (ih u).mp hug⟩
        · rintro ⟨⟨u, hu, rfl⟩, hvg⟩
          exact ⟨u, ⟨hu, (ih u).mpr hvg⟩, rfl⟩
      rw [← hfilt, Finset.card_image_of_injective _ σ.injective]
    rw [hstep c, hstep (σ c), ih c, hcard_eq]

lemma mem_gen_rot (g : ℕ) (c : ℤ × ℤ) : c ∈ gen g ↔ rotEquiv c ∈ gen g :=
  mem_gen_equiv rotEquiv rfl image_nbrs_rot g c

lemma mem_gen_swap (g : ℕ) (c : ℤ × ℤ) : c ∈ gen g ↔ swapEquiv c ∈ gen g :=
  mem_gen_equiv swapEquiv rfl image_nbrs_swap g c

lemma mem_gen_antiSwap (g : ℕ) (c : ℤ × ℤ) : c ∈ gen g ↔ antiSwapEquiv c ∈ gen g :=
  mem_gen_equiv antiSwapEquiv (by simp [antiSwapEquiv]) image_nbrs_antiSwap g c

lemma mem_gen_negX (g : ℕ) (c : ℤ × ℤ) : c ∈ gen g ↔ negXEquiv c ∈ gen g :=
  mem_gen_equiv negXEquiv (by simp [negXEquiv]) image_nbrs_negX g c

lemma gen_mono {g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : gen g₁ ⊆ gen g₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma mem_gen_l1_le {g : ℕ} {c : ℤ × ℤ} (hc : c ∈ gen g) : l1 c ≤ g := by
  induction g generalizing c with
  | zero =>
    simp only [gen, Finset.mem_singleton] at hc
    subst hc
    simp [l1]
  | succ g ih =>
    simp only [gen, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at hc
    rcases hc with hc | ⟨⟨d, hd, hcd⟩, _, _⟩
    · exact (ih hc).trans (Nat.le_succ g)
    · exact (nbrs_l1_le hcd).1.trans (Nat.succ_le_succ (ih hd))

lemma diag_nbr_card_ne_one {g : ℕ} {c : ℤ × ℤ} (hc0 : c ≠ (0, 0))
    (hdiag : c.1.natAbs = c.2.natAbs) : ((nbrs c).filter (· ∈ gen g)).card ≠ 1 := by
  intro hcard
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
  have hd_mem : d ∈ (nbrs c).filter (· ∈ gen g) := by
    rw [hd]
    exact Finset.mem_singleton_self d
  rw [Finset.mem_filter] at hd_mem
  rcases c with ⟨x, y⟩
  rcases d with ⟨u, v⟩
  have hnbr := hd_mem.1
  rw [mem_nbrs_mk_iff] at hnbr
  have hcases : x = y ∨ x = -y := by dsimp at hdiag; omega
  rcases hcases with rfl | hneg
  · have hfix : swapEquiv (x, x) = (x, x) := by ext <;> simp [swapEquiv]
    have hsd : swapEquiv (u, v) ∈ (nbrs (x, x)).filter (· ∈ gen g) := by
      rw [Finset.mem_filter]
      refine ⟨?_, (mem_gen_swap g (u, v)).mp hd_mem.2⟩
      rw [← hfix, ← image_nbrs_swap (x, x)]
      exact Finset.mem_image_of_mem _ hd_mem.1
    rw [hd, Finset.mem_singleton] at hsd
    simp only [swapEquiv, Equiv.coe_fn_mk, Prod.mk.injEq] at hsd
    omega
  · have hfix : antiSwapEquiv (x, y) = (x, y) := by ext <;> simp [antiSwapEquiv] <;> omega
    have hsd : antiSwapEquiv (u, v) ∈ (nbrs (x, y)).filter (· ∈ gen g) := by
      rw [Finset.mem_filter]
      refine ⟨?_, (mem_gen_antiSwap g (u, v)).mp hd_mem.2⟩
      rw [← hfix, ← image_nbrs_antiSwap (x, y)]
      exact Finset.mem_image_of_mem _ hd_mem.1
    rw [hd, Finset.mem_singleton] at hsd
    simp only [antiSwapEquiv, Equiv.coe_fn_mk, Prod.mk.injEq] at hsd
    omega

lemma diag_not_mem_gen {g : ℕ} {c : ℤ × ℤ} (hc : c ∈ gen g)
    (hdiag : c.1.natAbs = c.2.natAbs) : c = (0, 0) := by
  induction g generalizing c with
  | zero =>
    simpa [gen] using hc
  | succ g ih =>
    simp only [gen, Finset.mem_union, Finset.mem_filter] at hc
    rcases hc with hc | ⟨_, _, hcard⟩
    · exact ih hc hdiag
    · by_contra hc0
      exact diag_nbr_card_ne_one hc0 hdiag hcard

lemma mem_gen_succ_iff {g : ℕ} {c : ℤ × ℤ} :
    c ∈ gen (g + 1) ↔ c ∈ gen g ∨ (c ∉ gen g ∧ ((nbrs c).filter (· ∈ gen g)).card = 1) := by
  simp only [gen, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro (hc | ⟨_, hc, hcard⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨hc, hcard⟩
  · rintro (hc | ⟨hc, hcard⟩)
    · exact Or.inl hc
    · refine Or.inr ⟨?_, hc, hcard⟩
      have hpos : 0 < ((nbrs c).filter (· ∈ gen g)).card := by omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hd
      refine ⟨d, hd.2, ?_⟩
      rcases c with ⟨cx, cy⟩
      rcases d with ⟨dx, dy⟩
      rw [mem_nbrs_mk_iff] at hd ⊢
      rcases hd.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-! ### Part 2: Wedges, shifted branches `B0..B3`, and quadrant decomposition -/

def isEast (c : ℤ × ℤ) : Prop := 0 < c.1 ∧ c.2.natAbs < c.1.natAbs
def isNorth (c : ℤ × ℤ) : Prop := 0 < c.2 ∧ c.1.natAbs < c.2.natAbs
def isWest (c : ℤ × ℤ) : Prop := c.1 < 0 ∧ c.2.natAbs < c.1.natAbs
def isSouth (c : ℤ × ℤ) : Prop := c.2 < 0 ∧ c.1.natAbs < c.2.natAbs

instance (c : ℤ × ℤ) : Decidable (isEast c) := inferInstanceAs (Decidable (0 < c.1 ∧ _))
instance (c : ℤ × ℤ) : Decidable (isNorth c) := inferInstanceAs (Decidable (0 < c.2 ∧ _))
instance (c : ℤ × ℤ) : Decidable (isWest c) := inferInstanceAs (Decidable (c.1 < 0 ∧ _))
instance (c : ℤ × ℤ) : Decidable (isSouth c) := inferInstanceAs (Decidable (c.2 < 0 ∧ _))

def nonWest (c : ℤ × ℤ) : Prop := ¬ isWest c
instance (c : ℤ × ℤ) : Decidable (nonWest c) := inferInstanceAs (Decidable (¬ isWest c))

def B0 (k s : ℕ) : Finset (ℤ × ℤ) :=
  ((gen s).filter nonWest).image fun c => (c.1 + (2 ^ k : ℤ), c.2)

def B1 (k s : ℕ) : Finset (ℤ × ℤ) := (B0 k s).image rot
def B2 (k s : ℕ) : Finset (ℤ × ℤ) := (B1 k s).image rot
def B3 (k s : ℕ) : Finset (ℤ × ℤ) := (B2 k s).image rot

lemma cast_two_pow (k : ℕ) : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := by
  push_cast
  rfl

lemma cast_two_pow_sub_one (k : ℕ) : ((2 ^ k - 1 : ℕ) : ℤ) = (2 ^ k : ℤ) - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rfl

lemma rot_isEast {c : ℤ × ℤ} : isNorth (rot c) ↔ isEast c := by
  rcases c with ⟨x, y⟩; simp [rot, isNorth, isEast]

lemma rot_isNorth {c : ℤ × ℤ} : isWest (rot c) ↔ isNorth c := by
  rcases c with ⟨x, y⟩; simp [rot, isWest, isNorth]

lemma rot_isWest {c : ℤ × ℤ} : isSouth (rot c) ↔ isWest c := by
  rcases c with ⟨x, y⟩; simp [rot, isSouth, isWest]

lemma rot_isSouth {c : ℤ × ℤ} : isEast (rot c) ↔ isSouth c := by
  rcases c with ⟨x, y⟩; simp [rot, isEast, isSouth]

lemma mem_B0_subset_east {k s : ℕ} (hs : s < 2 ^ k) {c : ℤ × ℤ} (hc : c ∈ B0 k s) :
    isEast c ∧ 2 ^ k ≤ l1 c := by
  simp only [B0, Finset.mem_image, Finset.mem_filter] at hc
  obtain ⟨⟨x, y⟩, ⟨hgen, hnw⟩, rfl⟩ := hc
  have hl1 : x.natAbs + y.natAbs ≤ s := mem_gen_l1_le hgen
  have hnw' : ¬ (x < 0 ∧ y.natAbs < x.natAbs) := hnw
  have hl1_lt : x.natAbs + y.natAbs < 2 ^ k := Nat.lt_of_le_of_lt hl1 hs
  have hl1_z : (x.natAbs : ℤ) + y.natAbs < (2 ^ k : ℤ) := by
    rw [← cast_two_pow k, ← Nat.cast_add, Int.ofNat_lt]
    exact hl1_lt
  have hnw_z : ¬ (x < 0 ∧ (y.natAbs : ℤ) < (x.natAbs : ℤ)) :=
    fun ⟨h1, h2⟩ => hnw' ⟨h1, by exact_mod_cast h2⟩
  dsimp [isEast, l1]
  have hp : (2 ^ k : ℤ) > 0 := by positivity
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [← Int.ofNat_lt]; omega
  · rw [← cast_two_pow k, ← Int.ofNat_le, Nat.cast_add]; omega

lemma mem_B1_subset_north {k s : ℕ} (hs : s < 2 ^ k) {c : ℤ × ℤ} (hc : c ∈ B1 k s) :
    isNorth c ∧ 2 ^ k ≤ l1 c := by
  simp only [B1, Finset.mem_image] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  obtain ⟨hE, hl1⟩ := mem_B0_subset_east hs hd
  refine ⟨rot_isEast.mpr hE, ?_⟩
  rcases d with ⟨x, y⟩
  simpa [rot, l1, add_comm] using hl1

lemma mem_B2_subset_west {k s : ℕ} (hs : s < 2 ^ k) {c : ℤ × ℤ} (hc : c ∈ B2 k s) :
    isWest c ∧ 2 ^ k ≤ l1 c := by
  simp only [B2, Finset.mem_image] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  obtain ⟨hN, hl1⟩ := mem_B1_subset_north hs hd
  refine ⟨rot_isNorth.mpr hN, ?_⟩
  rcases d with ⟨x, y⟩
  simpa [rot, l1, add_comm] using hl1

lemma mem_B3_subset_south {k s : ℕ} (hs : s < 2 ^ k) {c : ℤ × ℤ} (hc : c ∈ B3 k s) :
    isSouth c ∧ 2 ^ k ≤ l1 c := by
  simp only [B3, Finset.mem_image] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  obtain ⟨hW, hl1⟩ := mem_B2_subset_west hs hd
  refine ⟨rot_isWest.mpr hW, ?_⟩
  rcases d with ⟨x, y⟩
  simpa [rot, l1, add_comm] using hl1

lemma rot_mem_gen_iff {g : ℕ} {c : ℤ × ℤ} : rot c ∈ gen g ↔ c ∈ gen g :=
  (mem_gen_rot g c).symm

lemma rot_mem_nbrs {c d : ℤ × ℤ} : rot d ∈ nbrs (rot c) ↔ d ∈ nbrs c := by
  change rotEquiv d ∈ nbrs (rotEquiv c) ↔ d ∈ nbrs c
  rw [← image_nbrs_rot c, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact (rotEquiv.injective heq) ▸ ha
  · intro hd
    exact ⟨d, hd, rfl⟩

lemma mem_B1_iff {k s : ℕ} {c : ℤ × ℤ} : c ∈ B1 k s ↔ rotEquiv.symm c ∈ B0 k s := by
  simp only [B1, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hinv : rotEquiv.symm (rot d) = d := by ext <;> simp [rot, rotEquiv]
    simpa [hinv] using hd
  · intro h
    refine ⟨rotEquiv.symm c, h, ?_⟩
    ext <;> simp [rot, rotEquiv]

lemma mem_B2_iff {k s : ℕ} {c : ℤ × ℤ} : c ∈ B2 k s ↔ rotEquiv.symm c ∈ B1 k s := by
  simp only [B2, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hinv : rotEquiv.symm (rot d) = d := by ext <;> simp [rot, rotEquiv]
    simpa [hinv] using hd
  · intro h
    refine ⟨rotEquiv.symm c, h, ?_⟩
    ext <;> simp [rot, rotEquiv]

lemma mem_B3_iff {k s : ℕ} {c : ℤ × ℤ} : c ∈ B3 k s ↔ rotEquiv.symm c ∈ B2 k s := by
  simp only [B3, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hinv : rotEquiv.symm (rot d) = d := by ext <;> simp [rot, rotEquiv]
    simpa [hinv] using hd
  · intro h
    refine ⟨rotEquiv.symm c, h, ?_⟩
    ext <;> simp [rot, rotEquiv]

lemma wedge_nbr_disjoint {c d : ℤ × ℤ} (hd : d ∈ nbrs c) :
    (isEast c → ¬ isNorth d ∧ ¬ isWest d ∧ ¬ isSouth d) ∧
    (isNorth c → ¬ isEast d ∧ ¬ isWest d ∧ ¬ isSouth d) ∧
    (isWest c → ¬ isEast d ∧ ¬ isNorth d ∧ ¬ isSouth d) ∧
    (isSouth c → ¬ isEast d ∧ ¬ isNorth d ∧ ¬ isWest d) := by
  rcases c with ⟨x, y⟩
  rcases d with ⟨u, v⟩
  rw [mem_nbrs_mk_iff] at hd
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [isEast, isNorth, isWest, isSouth] <;> omega

lemma east_nbrs_card {k s : ℕ} (hs : s < 2 ^ k)
    (h_decomp : gen (2 ^ k + s) = gen (2 ^ k - 1) ∪ B0 k s ∪ B1 k s ∪ B2 k s ∪ B3 k s)
    {c : ℤ × ℤ} (hE : isEast c) (hl1_ge : 2 ^ k + 1 ≤ l1 c) :
    ((nbrs c).filter (· ∈ gen (2 ^ k + s))).card =
    ((nbrs (c.1 - (2 ^ k : ℤ), c.2)).filter (· ∈ gen s)).card := by
  rcases c with ⟨x, y⟩
  have hl1_ge_z : (2 ^ k : ℤ) + 1 ≤ x.natAbs + y.natAbs := by
    rw [← cast_two_pow k]
    exact_mod_cast hl1_ge
  have hl1' : (x - (2 ^ k : ℤ)) + y.natAbs ≥ 1 := by
    dsimp [isEast] at hE
    omega
  let f : ℤ × ℤ → ℤ × ℤ := fun d => (d.1 - (2 ^ k : ℤ), d.2)
  have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
    simp only [f, Prod.mk.injEq] at h
    ext <;> omega
  rw [← Finset.card_image_of_injective _ hf_inj]
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab_nbr, hab_gen⟩, hab_eq⟩
    simp only [f, Prod.mk.injEq] at hab_eq
    rcases hab_eq with ⟨rfl, rfl⟩
    have hab_nbr' : (a - (2 ^ k : ℤ), b) ∈ nbrs (x - (2 ^ k : ℤ), y) := by
      rw [mem_nbrs_mk_iff] at hab_nbr ⊢
      rcases hab_nbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    refine ⟨hab_nbr', ?_⟩
    rw [h_decomp] at hab_gen
    simp only [Finset.mem_union] at hab_gen
    rcases hab_gen with (((hbase | hB0) | hB1) | hB2) | hB3
    · have hl1_ab := mem_gen_l1_le hbase
      have hl1_xy := (nbrs_l1_le hab_nbr).2
      omega
    · simp only [B0, Finset.mem_image, Finset.mem_filter] at hB0
      obtain ⟨⟨p, q⟩, ⟨hpq, _⟩, hpq_eq⟩ := hB0
      simp only [Prod.mk.injEq] at hpq_eq
      rcases hpq_eq with ⟨hp_eq, rfl⟩
      have : a - (2 ^ k : ℤ) = p := by omega
      simpa [this] using hpq
    · exfalso
      exact ((wedge_nbr_disjoint hab_nbr).1 hE).1 (mem_B1_subset_north hs hB1).1
    · exfalso
      exact ((wedge_nbr_disjoint hab_nbr).1 hE).2.1 (mem_B2_subset_west hs hB2).1
    · exfalso
      exact ((wedge_nbr_disjoint hab_nbr).1 hE).2.2 (mem_B3_subset_south hs hB3).1
  · rintro ⟨huv_nbr, huv_gen⟩
    refine ⟨(u + (2 ^ k : ℤ), v), ⟨?_, ?_⟩, by simp [f]⟩
    · rw [mem_nbrs_mk_iff] at huv_nbr ⊢
      rcases huv_nbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rw [h_decomp]
      simp only [Finset.mem_union]
      refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
      simp only [B0, Finset.mem_image, Finset.mem_filter]
      refine ⟨(u, v), ⟨huv_gen, ?_⟩, rfl⟩
      simp only [nonWest, isWest, not_and, not_lt]
      rw [mem_nbrs_mk_iff] at huv_nbr
      rcases huv_nbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

lemma rot_l1_symm (c : ℤ × ℤ) : l1 (rotEquiv.symm c) = l1 c := by
  rcases c with ⟨x, y⟩
  dsimp [l1, rotEquiv]
  omega

lemma rot_symm_mem_gen_iff (g : ℕ) (c : ℤ × ℤ) : rotEquiv.symm c ∈ gen g ↔ c ∈ gen g := by
  rw [mem_gen_rot, rotEquiv.apply_symm_apply]

lemma rot_apply_symm (c : ℤ × ℤ) : rot (rotEquiv.symm c) = c := by
  ext <;> simp [rot, rotEquiv]

lemma sphere_B0_iff {k t : ℕ} (ht : t < 2 ^ k) {c : ℤ × ℤ} (hl1 : l1 c = 2 ^ k) :
    c ∈ B0 k t ↔ c = ((2 ^ k : ℤ), 0) := by
  rcases c with ⟨x, y⟩
  simp only [B0, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hgen, _⟩, rfl, rfl⟩
    have hl1_uv : u.natAbs + v.natAbs ≤ t := mem_gen_l1_le hgen
    have hkt : (t : ℤ) < (2 ^ k : ℤ) := by
      rw [← cast_two_pow k]
      exact_mod_cast ht
    have hl1_z : (u + (2 ^ k : ℤ)).natAbs + v.natAbs = (2 ^ k : ℤ) := by
      rw [← cast_two_pow k]
      exact_mod_cast hl1
    have hdiag : u.natAbs = v.natAbs := by omega
    have h0 := diag_not_mem_gen hgen hdiag
    simp only [Prod.mk.injEq] at h0
    rcases h0 with ⟨rfl, rfl⟩
    exact ⟨by ring, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨(0, 0), ⟨gen_mono (Nat.zero_le t) (by simp [gen]), ?_⟩, ?_⟩
    · simp [nonWest, isWest]
    · simp

lemma sphere_B1_iff {k t : ℕ} (ht : t < 2 ^ k) {c : ℤ × ℤ} (hl1 : l1 c = 2 ^ k) :
    c ∈ B1 k t ↔ c = (0, (2 ^ k : ℤ)) := by
  rw [mem_B1_iff, sphere_B0_iff ht (by rw [rot_l1_symm, hl1])]
  constructor
  · intro h
    have := congrArg rot h
    rw [rot_apply_symm] at this
    simpa [rot] using this
  · rintro rfl
    ext <;> simp [rotEquiv]

lemma sphere_B2_iff {k t : ℕ} (ht : t < 2 ^ k) {c : ℤ × ℤ} (hl1 : l1 c = 2 ^ k) :
    c ∈ B2 k t ↔ c = (-(2 ^ k : ℤ), 0) := by
  rw [mem_B2_iff, sphere_B1_iff ht (by rw [rot_l1_symm, hl1])]
  constructor
  · intro h
    have := congrArg rot h
    rw [rot_apply_symm] at this
    simpa [rot] using this
  · rintro rfl
    ext <;> simp [rotEquiv]

lemma sphere_B3_iff {k t : ℕ} (ht : t < 2 ^ k) {c : ℤ × ℤ} (hl1 : l1 c = 2 ^ k) :
    c ∈ B3 k t ↔ c = (0, -(2 ^ k : ℤ)) := by
  rw [mem_B3_iff, sphere_B2_iff ht (by rw [rot_l1_symm, hl1])]
  constructor
  · intro h
    have := congrArg rot h
    rw [rot_apply_symm] at this
    simpa [rot] using this
  · rintro rfl
    ext <;> simp [rotEquiv]

lemma freeze_of_ring_dead {g₀ : ℕ}
    (h_ring : ∀ c, l1 c = g₀ → c ∈ gen g₀)
    (h_dead : ∀ c, c ∉ gen g₀ → l1 c ≤ g₀ → ((nbrs c).filter (· ∈ gen g₀)).card ≠ 1) :
    ∀ g, g₀ ≤ g → ∀ c, l1 c ≤ g₀ → (c ∈ gen g ↔ c ∈ gen g₀) := by
  intro g hg
  induction hg with
  | refl => intro c _; exact Iff.rfl
  | @step g hge ih =>
    intro c hl1
    constructor
    · intro hc
      rw [mem_gen_succ_iff] at hc
      rcases hc with hc | ⟨hcn, hcard⟩
      · exact (ih c hl1).mp hc
      · by_contra hc0
        have hl1_lt : l1 c < g₀ := by
          rcases lt_or_eq_of_le hl1 with hlt | heq
          · exact hlt
          · exact absurd (h_ring c heq) hc0
        have hfilt : (nbrs c).filter (· ∈ gen g) = (nbrs c).filter (· ∈ gen g₀) := by
          ext d
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hd
          have hl1_d : l1 d ≤ g₀ := (nbrs_l1_le hd).1.trans hl1_lt
          exact ih d hl1_d
        rw [hfilt] at hcard
        exact h_dead c hc0 hl1 hcard
    · intro hc
      exact gen_mono (Nat.le_succ_of_le hge) hc

lemma card_nbrs_equiv (e : ℤ × ℤ ≃ ℤ × ℤ)
    (he_gen : ∀ g d, d ∈ gen g ↔ e d ∈ gen g)
    (he_nbrs : ∀ c, (nbrs c).image e = nbrs (e c)) (g : ℕ) (c : ℤ × ℤ) :
    ((nbrs (e c)).filter (· ∈ gen g)).card = ((nbrs c).filter (· ∈ gen g)).card := by
  rw [← Finset.card_image_of_injective ((nbrs c).filter (· ∈ gen g)) e.injective]
  congr 1
  ext d
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hd_nbr, hd_gen⟩
    refine ⟨e.symm d, ⟨?_, ?_⟩, e.apply_symm_apply d⟩
    · have hmem : e (e.symm d) ∈ nbrs (e c) := by simpa using hd_nbr
      rw [← he_nbrs c, Finset.mem_image] at hmem
      rcases hmem with ⟨x, hx, hxe⟩
      exact (e.injective hxe) ▸ hx
    · exact (he_gen g (e.symm d)).mpr (by simpa using hd_gen)
  · rintro ⟨x, ⟨hx_nbr, hx_gen⟩, rfl⟩
    exact ⟨by rw [← he_nbrs c]; exact Finset.mem_image_of_mem _ hx_nbr, (he_gen g x).mp hx_gen⟩

lemma nontip_dead (k : ℕ) (h_ring : ∀ c, l1 c = 2 ^ k - 1 → c ∈ gen (2 ^ k - 1)) :
    ∀ c : ℤ × ℤ, l1 c = 2 ^ k →
      c ∉ ({((2 ^ k : ℤ), 0), (0, (2 ^ k : ℤ)), (-(2 ^ k : ℤ), 0), (0, -(2 ^ k : ℤ))} :
        Finset (ℤ × ℤ)) →
      2 ≤ ((nbrs c).filter (· ∈ gen (2 ^ k - 1))).card := by
  intro ⟨x, y⟩ hl1 hc
  have hk_z : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := cast_two_pow k
  have hkm_z : ((2 ^ k - 1 : ℕ) : ℤ) = (2 ^ k : ℤ) - 1 := cast_two_pow_sub_one k
  have hl1_z : (x.natAbs : ℤ) + y.natAbs = (2 ^ k : ℤ) := by
    rw [← hk_z]
    exact_mod_cast hl1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Prod.mk.injEq] at hc
  have hxy : x ≠ 0 ∧ y ≠ 0 := by
    rcases hc with ⟨h1, h2, h3, h4⟩
    constructor
    · intro hx0; subst hx0; simp only [Int.natAbs_zero] at hl1_z; omega
    · intro hy0; subst hy0; simp only [Int.natAbs_zero] at hl1_z; omega
  let d1 : ℤ × ℤ := (if 0 < x then x - 1 else x + 1, y)
  let d2 : ℤ × ℤ := (x, if 0 < y then y - 1 else y + 1)
  have hne : d1 ≠ d2 := by
    intro heq
    have := congrArg Prod.fst heq
    dsimp [d1, d2] at this
    omega
  have hd1 : d1 ∈ (nbrs (x, y)).filter (· ∈ gen (2 ^ k - 1)) := by
    rw [Finset.mem_filter]
    refine ⟨?_, h_ring _ ?_⟩
    · dsimp [d1]
      rw [mem_nbrs_mk_iff]
      split_ifs <;> omega
    · dsimp [d1, l1]
      omega
  have hd2 : d2 ∈ (nbrs (x, y)).filter (· ∈ gen (2 ^ k - 1)) := by
    rw [Finset.mem_filter]
    refine ⟨?_, h_ring _ ?_⟩
    · dsimp [d2]
      rw [mem_nbrs_mk_iff]
      split_ifs <;> omega
    · dsimp [d2, l1]
      omega
  have hsub : {d1, d2} ⊆ (nbrs (x, y)).filter (· ∈ gen (2 ^ k - 1)) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  calc
    2 = ({d1, d2} : Finset (ℤ × ℤ)).card := (Finset.card_pair hne).symm
    _ ≤ ((nbrs (x, y)).filter (· ∈ gen (2 ^ k - 1))).card := Finset.card_le_card hsub

lemma decomp_step (k : ℕ)
    (h_ring : ∀ c, l1 c = 2 ^ k - 1 → c ∈ gen (2 ^ k - 1))
    (h_dead : ∀ c, c ∉ gen (2 ^ k - 1) → l1 c ≤ 2 ^ k - 1 →
      ((nbrs c).filter (· ∈ gen (2 ^ k - 1))).card ≠ 1) :
    ∀ s, s < 2 ^ k →
      gen (2 ^ k + s) = gen (2 ^ k - 1) ∪ B0 k s ∪ B1 k s ∪ B2 k s ∪ B3 k s := by
  have hk_z : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := cast_two_pow k
  have hkm_z : ((2 ^ k - 1 : ℕ) : ℤ) = (2 ^ k : ℤ) - 1 := cast_two_pow_sub_one k
  have hk1 : (1 : ℤ) ≤ (2 ^ k : ℤ) := by
    rw [← hk_z]
    exact_mod_cast Nat.one_le_two_pow (n := k)
  have h_tip_on : ∀ tip ∈ ({((2 ^ k : ℤ), 0), (0, (2 ^ k : ℤ)), (-(2 ^ k : ℤ), 0), (0, -(2 ^ k : ℤ))} :
      Finset (ℤ × ℤ)), ((nbrs tip).filter (· ∈ gen (2 ^ k - 1))).card = 1 := by
    intro tip htip
    simp only [Finset.mem_insert, Finset.mem_singleton] at htip
    rcases htip with rfl | rfl | rfl | rfl
    · have hfilt : (nbrs ((2 ^ k : ℤ), (0 : ℤ))).filter (· ∈ gen (2 ^ k - 1)) =
          {((2 ^ k : ℤ) - 1, 0)} := by
        ext ⟨u, v⟩
        rw [Finset.mem_filter, mem_nbrs_mk_iff, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨h1 | h1 | h1 | h1, hgen⟩
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
          · exact h1
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
        · rintro ⟨rfl, rfl⟩
          exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), h_ring _ (by dsimp [l1]; omega)⟩
      rw [hfilt, Finset.card_singleton]
    · have hfilt : (nbrs ((0 : ℤ), (2 ^ k : ℤ))).filter (· ∈ gen (2 ^ k - 1)) =
          {(0, (2 ^ k : ℤ) - 1)} := by
        ext ⟨u, v⟩
        rw [Finset.mem_filter, mem_nbrs_mk_iff, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨h1 | h1 | h1 | h1, hgen⟩
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
          · exact h1
        · rintro ⟨rfl, rfl⟩
          exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), h_ring _ (by dsimp [l1]; omega)⟩
      rw [hfilt, Finset.card_singleton]
    · have hfilt : (nbrs (-(2 ^ k : ℤ), (0 : ℤ))).filter (· ∈ gen (2 ^ k - 1)) =
          {(-(2 ^ k : ℤ) + 1, 0)} := by
        ext ⟨u, v⟩
        rw [Finset.mem_filter, mem_nbrs_mk_iff, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨h1 | h1 | h1 | h1, hgen⟩
          · exact h1
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
        · rintro ⟨rfl, rfl⟩
          exact ⟨Or.inl ⟨rfl, rfl⟩, h_ring _ (by dsimp [l1]; omega)⟩
      rw [hfilt, Finset.card_singleton]
    · have hfilt : (nbrs ((0 : ℤ), -(2 ^ k : ℤ))).filter (· ∈ gen (2 ^ k - 1)) =
          {(0, -(2 ^ k : ℤ) + 1)} := by
        ext ⟨u, v⟩
        rw [Finset.mem_filter, mem_nbrs_mk_iff, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨h1 | h1 | h1 | h1, hgen⟩
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
          · exact h1
          · have hl1 := mem_gen_l1_le hgen
            zify at hl1; rw [hkm_z] at hl1; dsimp [l1] at hl1; omega
        · rintro ⟨rfl, rfl⟩
          exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h_ring _ (by dsimp [l1]; omega)⟩
      rw [hfilt, Finset.card_singleton]
  have h_freeze := freeze_of_ring_dead h_ring h_dead
  have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h_s0 : gen (2 ^ k) =
      gen (2 ^ k - 1) ∪ B0 k 0 ∪ B1 k 0 ∪ B2 k 0 ∪ B3 k 0 := by
    rw [show (2 ^ k : ℕ) = (2 ^ k - 1) + 1 from by omega]
    ext c
    have hB0 : B0 k 0 = {((2 ^ k : ℤ), 0)} := by
      ext ⟨a, b⟩
      simp [B0, gen, nonWest, isWest, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨by ring, rfl⟩
    have hB1 : B1 k 0 = {(0, (2 ^ k : ℤ))} := by
      ext ⟨a, b⟩; simp [B1, hB0, rot, Prod.mk.injEq]
    have hB2 : B2 k 0 = {(-(2 ^ k : ℤ), 0)} := by
      ext ⟨a, b⟩; simp [B2, hB1, rot, Prod.mk.injEq]
    have hB3 : B3 k 0 = {(0, -(2 ^ k : ℤ))} := by
      ext ⟨a, b⟩; simp [B3, hB2, rot, Prod.mk.injEq]
    rw [mem_gen_succ_iff]
    simp only [Finset.mem_union, hB0, hB1, hB2, hB3, Finset.mem_singleton]
    constructor
    · rintro (hc | ⟨hcn, hcard⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hc)))
      · have hex : ∃ d ∈ nbrs c, d ∈ gen (2 ^ k - 1) := by
          have hpos : 0 < ((nbrs c).filter (· ∈ gen (2 ^ k - 1))).card := by omega
          obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
          exact ⟨d, (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩
        obtain ⟨d, hdc, hdgen⟩ := hex
        have hl1_le : l1 c ≤ 2 ^ k := by
          have := (nbrs_l1_le hdc).2
          have := mem_gen_l1_le hdgen
          omega
        rcases lt_or_eq_of_le hl1_le with hlt | heq
        · exact absurd hcard (h_dead c (by omega) (by omega))
        · by_contra hnot
          have hnt : c ∉ ({((2 ^ k : ℤ), 0), (0, (2 ^ k : ℤ)), (-(2 ^ k : ℤ), 0), (0, -(2 ^ k : ℤ))} :
              Finset (ℤ × ℤ)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            tauto
          have := nontip_dead k h_ring c heq hnt
          omega
    · rintro ((((hc | hc) | hc) | hc) | hc)
      · exact Or.inl hc
      · refine Or.inr ⟨fun h => ?_, h_tip_on _ (by simp [hc])⟩
        have hl := mem_gen_l1_le h; subst hc; zify at hl; rw [hkm_z] at hl
        dsimp [l1] at hl; omega
      · refine Or.inr ⟨fun h => ?_, h_tip_on _ (by simp [hc])⟩
        have hl := mem_gen_l1_le h; subst hc; zify at hl; rw [hkm_z] at hl
        dsimp [l1] at hl; omega
      · refine Or.inr ⟨fun h => ?_, h_tip_on _ (by simp [hc])⟩
        have hl := mem_gen_l1_le h; subst hc; zify at hl; rw [hkm_z] at hl
        dsimp [l1] at hl; omega
      · refine Or.inr ⟨fun h => ?_, h_tip_on _ (by simp [hc])⟩
        have hl := mem_gen_l1_le h; subst hc; zify at hl; rw [hkm_z] at hl
        dsimp [l1] at hl; omega
  intro s hs
  induction s with
  | zero => simpa using h_s0
  | succ s ih =>
    have hs_lt : s < 2 ^ k := Nat.lt_of_succ_lt hs
    have ihs := ih hs_lt
    rw [show 2 ^ k + (s + 1) = (2 ^ k + s) + 1 from by omega]
    have h_base_ge : 2 ^ k - 1 ≤ 2 ^ k + s := by omega
    have h_east_nbrs : ∀ c : ℤ × ℤ, isEast c → 2 ^ k + 1 ≤ l1 c →
        ((nbrs c).filter (· ∈ gen (2 ^ k + s))).card =
        ((nbrs (c.1 - (2 ^ k : ℤ), c.2)).filter (· ∈ gen s)).card :=
      fun c hE hl1_ge => east_nbrs_card hs_lt ihs hE hl1_ge
    have h_east_mem : ∀ c : ℤ × ℤ, isEast c → 2 ^ k + 1 ≤ l1 c →
        (c ∈ gen (2 ^ k + s + 1) ↔ c ∈ B0 k (s + 1)) := by
      intro c hE hl1_ge
      have hc_not_base : c ∉ gen (2 ^ k - 1) := by
        intro h
        have := mem_gen_l1_le h
        omega
      have hc_not_B123 : c ∉ B1 k s ∧ c ∉ B2 k s ∧ c ∉ B3 k s := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have := (mem_B1_subset_north hs_lt h).1; dsimp [isEast, isNorth] at *; omega
        · have := (mem_B2_subset_west hs_lt h).1; dsimp [isEast, isWest] at *; omega
        · have := (mem_B3_subset_south hs_lt h).1; dsimp [isEast, isSouth] at *; omega
      have hc_B0_iff : ∀ t : ℕ, c ∈ B0 k t ↔ (c.1 - (2 ^ k : ℤ), c.2) ∈ gen t := by
        intro t
        simp only [B0, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨⟨p, q⟩, ⟨hpq, _⟩, hpq_eq⟩
          have hp : c.1 - (2 ^ k : ℤ) = p := by
            have := congrArg Prod.fst hpq_eq; dsimp at this; omega
          have hq : c.2 = q := (congrArg Prod.snd hpq_eq).symm
          simpa [hp, hq] using hpq
        · intro h
          refine ⟨(c.1 - (2 ^ k : ℤ), c.2), ⟨h, ?_⟩, by ext <;> simp⟩
          have hE' : 0 < c.1 ∧ (c.2.natAbs : ℤ) < (c.1.natAbs : ℤ) := ⟨hE.1, by exact_mod_cast hE.2⟩
          have hl1' : (2 ^ k : ℤ) + 1 ≤ (c.1.natAbs : ℤ) + c.2.natAbs := by
            have h1 : 2 ^ k + 1 ≤ c.1.natAbs + c.2.natAbs := hl1_ge
            rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_add, cast_two_pow, Nat.cast_one] at h1
            exact h1
          rintro ⟨hneg, hlt⟩
          have hlt_z : (c.2.natAbs : ℤ) < ((c.1 - (2 ^ k : ℤ)).natAbs : ℤ) := by exact_mod_cast hlt
          omega
      rw [mem_gen_succ_iff, hc_B0_iff (s + 1), mem_gen_succ_iff, h_east_nbrs c hE hl1_ge, ihs]
      simp only [Finset.mem_union, hc_not_base, hc_not_B123, false_or, or_false, hc_B0_iff s]
    have h_north_mem : ∀ c : ℤ × ℤ, isNorth c → 2 ^ k + 1 ≤ l1 c →
        (c ∈ gen (2 ^ k + s + 1) ↔ c ∈ B1 k (s + 1)) := by
      intro c hN hl1_ge
      rw [mem_B1_iff, ← rot_symm_mem_gen_iff]
      refine h_east_mem _ ?_ (by rw [rot_l1_symm]; exact hl1_ge)
      rwa [← rot_isEast, rot_apply_symm]
    have h_west_mem : ∀ c : ℤ × ℤ, isWest c → 2 ^ k + 1 ≤ l1 c →
        (c ∈ gen (2 ^ k + s + 1) ↔ c ∈ B2 k (s + 1)) := by
      intro c hW hl1_ge
      rw [mem_B2_iff, ← rot_symm_mem_gen_iff]
      refine h_north_mem _ ?_ (by rw [rot_l1_symm]; exact hl1_ge)
      rwa [← rot_isNorth, rot_apply_symm]
    have h_south_mem : ∀ c : ℤ × ℤ, isSouth c → 2 ^ k + 1 ≤ l1 c →
        (c ∈ gen (2 ^ k + s + 1) ↔ c ∈ B3 k (s + 1)) := by
      intro c hS hl1_ge
      rw [mem_B3_iff, ← rot_symm_mem_gen_iff]
      refine h_west_mem _ ?_ (by rw [rot_l1_symm]; exact hl1_ge)
      rwa [← rot_isWest, rot_apply_symm]
    ext c
    simp only [Finset.mem_union]
    rcases lt_trichotomy (l1 c) (2 ^ k) with hlt | heq | hgt
    · have hl1_le : l1 c ≤ 2 ^ k - 1 := by omega
      rw [h_freeze (2 ^ k + s + 1) (by omega) c hl1_le]
      have h0 : c ∉ B0 k (s + 1) := fun h => by have := (mem_B0_subset_east hs h).2; omega
      have h1 : c ∉ B1 k (s + 1) := fun h => by have := (mem_B1_subset_north hs h).2; omega
      have h2 : c ∉ B2 k (s + 1) := fun h => by have := (mem_B2_subset_west hs h).2; omega
      have h3 : c ∉ B3 k (s + 1) := fun h => by have := (mem_B3_subset_south hs h).2; omega
      simp [h0, h1, h2, h3]
    · have hc_not_base : c ∉ gen (2 ^ k - 1) := fun h => by
        have := mem_gen_l1_le h
        omega
      rw [sphere_B0_iff hs heq, sphere_B1_iff hs heq, sphere_B2_iff hs heq, sphere_B3_iff hs heq]
      simp only [hc_not_base, false_or]
      by_cases htip : c = ((2 ^ k : ℤ), 0) ∨ c = (0, (2 ^ k : ℤ)) ∨
          c = (-(2 ^ k : ℤ), 0) ∨ c = (0, -(2 ^ k : ℤ))
      · have h_in_s0 : c ∈ gen (2 ^ k) := by
          rw [h_s0]
          simp only [Finset.mem_union]
          rcases htip with h0 | h1 | h2 | h3
          · exact Or.inl (Or.inl (Or.inl (Or.inr (by simp [B0, gen, nonWest, isWest, h0]))))
          · exact Or.inl (Or.inl (Or.inr (by simp [B1, B0, gen, nonWest, isWest, rot, h1])))
          · exact Or.inl (Or.inr (by simp [B2, B1, B0, gen, nonWest, isWest, rot, h2]))
          · exact Or.inr (by simp [B3, B2, B1, B0, gen, nonWest, isWest, rot, h3])
        have h_in_succ : c ∈ gen (2 ^ k + s + 1) := gen_mono (by omega) h_in_s0
        tauto
      · have h_not_ihs : c ∉ gen (2 ^ k + s) := by
          rw [ihs]
          simp only [Finset.mem_union, hc_not_base, false_or]
          rw [sphere_B0_iff hs_lt heq, sphere_B1_iff hs_lt heq,
              sphere_B2_iff hs_lt heq, sphere_B3_iff hs_lt heq]
          tauto
        have hnt : c ∉ ({((2 ^ k : ℤ), 0), (0, (2 ^ k : ℤ)), (-(2 ^ k : ℤ), 0), (0, -(2 ^ k : ℤ))} :
            Finset (ℤ × ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          tauto
        have h2 : 2 ≤ ((nbrs c).filter (· ∈ gen (2 ^ k + s))).card := by
          refine (nontip_dead k h_ring c heq hnt).trans (Finset.card_le_card ?_)
          intro d hd
          rw [Finset.mem_filter] at hd ⊢
          exact ⟨hd.1, gen_mono h_base_ge hd.2⟩
        have h_not_succ : c ∉ gen (2 ^ k + s + 1) := by
          rw [mem_gen_succ_iff]
          rintro (h | ⟨_, hcard⟩)
          · exact h_not_ihs h
          · omega
        tauto
    · have hl1_ge : 2 ^ k + 1 ≤ l1 c := hgt
      have hc_not_base : c ∉ gen (2 ^ k - 1) := fun h => by
        have := mem_gen_l1_le h
        omega
      by_cases hdiag : c.1.natAbs = c.2.natAbs
      · have hc0 : c ≠ (0, 0) := by
          intro h0
          subst h0
          simp [l1] at hl1_ge
        have hc_not_gen : c ∉ gen (2 ^ k + s + 1) := fun h => hc0 (diag_not_mem_gen h hdiag)
        have h0 : c ∉ B0 k (s + 1) := fun h => by
          have := (mem_B0_subset_east hs h).1; dsimp [isEast] at this; omega
        have h1 : c ∉ B1 k (s + 1) := fun h => by
          have := (mem_B1_subset_north hs h).1; dsimp [isNorth] at this; omega
        have h2 : c ∉ B2 k (s + 1) := fun h => by
          have := (mem_B2_subset_west hs h).1; dsimp [isWest] at this; omega
        have h3 : c ∉ B3 k (s + 1) := fun h => by
          have := (mem_B3_subset_south hs h).1; dsimp [isSouth] at this; omega
        simp [hc_not_gen, hc_not_base, h0, h1, h2, h3]
      · have hwedge : isEast c ∨ isNorth c ∨ isWest c ∨ isSouth c := by
          rcases c with ⟨x, y⟩
          dsimp [isEast, isNorth, isWest, isSouth, l1] at *
          omega
        rcases hwedge with hE | hN | hW | hS
        · have h1 : c ∉ B1 k (s + 1) := fun h => by
            have := (mem_B1_subset_north hs h).1; dsimp [isEast, isNorth] at *; omega
          have h2 : c ∉ B2 k (s + 1) := fun h => by
            have := (mem_B2_subset_west hs h).1; dsimp [isEast, isWest] at *; omega
          have h3 : c ∉ B3 k (s + 1) := fun h => by
            have := (mem_B3_subset_south hs h).1; dsimp [isEast, isSouth] at *; omega
          simp only [hc_not_base, h1, h2, h3, false_or, or_false]
          exact h_east_mem c hE hl1_ge
        · have h0 : c ∉ B0 k (s + 1) := fun h => by
            have := (mem_B0_subset_east hs h).1; dsimp [isEast, isNorth] at *; omega
          have h2 : c ∉ B2 k (s + 1) := fun h => by
            have := (mem_B2_subset_west hs h).1; dsimp [isNorth, isWest] at *; omega
          have h3 : c ∉ B3 k (s + 1) := fun h => by
            have := (mem_B3_subset_south hs h).1; dsimp [isNorth, isSouth] at *; omega
          simp only [hc_not_base, h0, h2, h3, false_or, or_false]
          exact h_north_mem c hN hl1_ge
        · have h0 : c ∉ B0 k (s + 1) := fun h => by
            have := (mem_B0_subset_east hs h).1; dsimp [isEast, isWest] at *; omega
          have h1 : c ∉ B1 k (s + 1) := fun h => by
            have := (mem_B1_subset_north hs h).1; dsimp [isNorth, isWest] at *; omega
          have h3 : c ∉ B3 k (s + 1) := fun h => by
            have := (mem_B3_subset_south hs h).1; dsimp [isWest, isSouth] at *; omega
          simp only [hc_not_base, h0, h1, h3, false_or, or_false]
          exact h_west_mem c hW hl1_ge
        · have h0 : c ∉ B0 k (s + 1) := fun h => by
            have := (mem_B0_subset_east hs h).1; dsimp [isEast, isSouth] at *; omega
          have h1 : c ∉ B1 k (s + 1) := fun h => by
            have := (mem_B1_subset_north hs h).1; dsimp [isNorth, isSouth] at *; omega
          have h2 : c ∉ B2 k (s + 1) := fun h => by
            have := (mem_B2_subset_west hs h).1; dsimp [isWest, isSouth] at *; omega
          simp only [hc_not_base, h0, h1, h2, false_or, or_false]
          exact h_south_mem c hS hl1_ge

lemma uw_decomp_all_k (k : ℕ) :
    (∀ c, l1 c = 2 ^ k - 1 → c ∈ gen (2 ^ k - 1)) ∧
    (∀ c, c ∉ gen (2 ^ k - 1) → l1 c ≤ 2 ^ k - 1 →
      ((nbrs c).filter (· ∈ gen (2 ^ k - 1))).card ≠ 1) := by
  induction k with
  | zero =>
    constructor
    · intro ⟨x, y⟩ hl1
      have hxy : x = 0 ∧ y = 0 := by dsimp [l1] at hl1; omega
      rcases hxy with ⟨rfl, rfl⟩
      simp [gen]
    · intro ⟨x, y⟩ hc hl1
      exfalso
      apply hc
      have hxy : x = 0 ∧ y = 0 := by dsimp [l1] at hl1; omega
      rcases hxy with ⟨rfl, rfl⟩
      simp [gen]
  | succ k ih =>
    rcases ih with ⟨h_ring_k, h_dead_k⟩
    have h_decomp := decomp_step k h_ring_k h_dead_k
    have h_freeze := freeze_of_ring_dead h_ring_k h_dead_k
    have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hk_z : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := cast_two_pow k
    have hkm_z : ((2 ^ k - 1 : ℕ) : ℤ) = (2 ^ k : ℤ) - 1 := cast_two_pow_sub_one k
    have hk1m_z : ((2 ^ (k + 1) - 1 : ℕ) : ℤ) = 2 * (2 ^ k : ℤ) - 1 := by
      rw [cast_two_pow_sub_one (k + 1), pow_succ']
    have h_split : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by rw [Nat.pow_succ]; omega
    have h_decomp_end : gen (2 ^ (k + 1) - 1) =
        gen (2 ^ k - 1) ∪ B0 k (2 ^ k - 1) ∪ B1 k (2 ^ k - 1) ∪ B2 k (2 ^ k - 1) ∪
          B3 k (2 ^ k - 1) := by
      rw [h_split]
      exact h_decomp (2 ^ k - 1) (by omega)
    have h_ring_east : ∀ c : ℤ × ℤ, isEast c → l1 c = 2 ^ (k + 1) - 1 →
        c ∈ gen (2 ^ (k + 1) - 1) := by
      intro ⟨x, y⟩ hE hl1
      have hE' : 0 < x ∧ (y.natAbs : ℤ) < (x.natAbs : ℤ) := ⟨hE.1, by exact_mod_cast hE.2⟩
      have hl1_z : (x.natAbs : ℤ) + y.natAbs = 2 * (2 ^ k : ℤ) - 1 := by
        have h1 : x.natAbs + y.natAbs = 2 ^ (k + 1) - 1 := hl1
        rw [← Int.ofNat_inj, Nat.cast_add, hk1m_z] at h1
        exact h1
      have hc' : (x - (2 ^ k : ℤ), y) ∈ gen (2 ^ k - 1) := by
        apply h_ring_k
        dsimp [l1]
        rw [← Int.ofNat_inj, Nat.cast_add, cast_two_pow_sub_one k]
        omega
      rw [h_decomp_end]
      simp only [Finset.mem_union]
      refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
      simp only [B0, Finset.mem_image, Finset.mem_filter]
      refine ⟨(x - (2 ^ k : ℤ), y), ⟨hc', ?_⟩, by ext <;> simp⟩
      rintro ⟨hneg, _⟩
      omega
    have h_ring_next : ∀ c, l1 c = 2 ^ (k + 1) - 1 → c ∈ gen (2 ^ (k + 1) - 1) := by
      intro ⟨x, y⟩ hl1
      have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      dsimp [l1] at hl1
      have hne : x.natAbs ≠ y.natAbs := by omega
      have hwedge : isEast (x, y) ∨ isNorth (x, y) ∨ isWest (x, y) ∨ isSouth (x, y) := by
        dsimp [isEast, isNorth, isWest, isSouth]
        omega
      rcases hwedge with hE | hN | hW | hS
      · exact h_ring_east (x, y) hE hl1
      · rw [← rot_symm_mem_gen_iff]
        exact h_ring_east _ (by rwa [← rot_isEast, rot_apply_symm]) (by rw [rot_l1_symm]; exact hl1)
      · rw [mem_gen_negX]
        refine h_ring_east _ ?_ ?_
        · dsimp [isEast, isWest, negXEquiv] at hW ⊢; omega
        · dsimp [l1, negXEquiv] at *; omega
      · rw [mem_gen_rot]
        refine h_ring_east _ ?_ ?_
        · dsimp [rotEquiv]
          exact rot_isSouth.mpr hS
        · dsimp [l1, rotEquiv] at *; omega
    have h_dead_next : ∀ c, c ∉ gen (2 ^ (k + 1) - 1) → l1 c ≤ 2 ^ (k + 1) - 1 →
        ((nbrs c).filter (· ∈ gen (2 ^ (k + 1) - 1))).card ≠ 1 := by
      intro c hc hl1
      rcases lt_trichotomy (l1 c) (2 ^ k) with hlt | heq | hgt
      · have hl1_le : l1 c ≤ 2 ^ k - 1 := by omega
        have hc0 : c ∉ gen (2 ^ k - 1) := fun h => hc ((h_freeze _ (by omega) c hl1_le).mpr h)
        have hl1_lt : l1 c < 2 ^ k - 1 := by
          rcases lt_or_eq_of_le hl1_le with hlt' | heq'
          · exact hlt'
          · exact absurd (h_ring_k c heq') hc0
        have hfilt : (nbrs c).filter (· ∈ gen (2 ^ (k + 1) - 1)) =
            (nbrs c).filter (· ∈ gen (2 ^ k - 1)) := by
          ext d
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hd
          have hl1_d : l1 d ≤ 2 ^ k - 1 := (nbrs_l1_le hd).1.trans hl1_lt
          exact h_freeze _ (by omega) d hl1_d
        rw [hfilt]
        exact h_dead_k c hc0 hl1_le
      · have hnt : c ∉ ({((2 ^ k : ℤ), 0), (0, (2 ^ k : ℤ)), (-(2 ^ k : ℤ), 0), (0, -(2 ^ k : ℤ))} :
            Finset (ℤ × ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have hs_lt : 2 ^ k - 1 < 2 ^ k := by omega
          refine ⟨fun h => hc ?_, fun h => hc ?_, fun h => hc ?_, fun h => hc ?_⟩ <;>
            rw [h_decomp_end] <;> simp only [Finset.mem_union]
          · exact Or.inl (Or.inl (Or.inl (Or.inr ((sphere_B0_iff hs_lt heq).mpr h))))
          · exact Or.inl (Or.inl (Or.inr ((sphere_B1_iff hs_lt heq).mpr h)))
          · exact Or.inl (Or.inr ((sphere_B2_iff hs_lt heq).mpr h))
          · exact Or.inr ((sphere_B3_iff hs_lt heq).mpr h)
        have h2 : 2 ≤ ((nbrs c).filter (· ∈ gen (2 ^ (k + 1) - 1))).card := by
          refine (nontip_dead k h_ring_k c heq hnt).trans (Finset.card_le_card ?_)
          intro d hd
          rw [Finset.mem_filter] at hd ⊢
          exact ⟨hd.1, gen_mono (by omega) hd.2⟩
        omega
      · have hl1_ge : 2 ^ k + 1 ≤ l1 c := hgt
        have hl1_le : l1 c ≤ 2 ^ (k + 1) - 2 := by
          rcases lt_or_eq_of_le hl1 with hlt' | heq'
          · omega
          · exact absurd (h_ring_next c heq') hc
        by_cases hdiag : c.1.natAbs = c.2.natAbs
        · have hc0 : c ≠ (0, 0) := fun h0 => by subst h0; simp [l1] at hl1_ge
          exact diag_nbr_card_ne_one hc0 hdiag
        · have h_dead_east : ∀ d : ℤ × ℤ, isEast d → 2 ^ k + 1 ≤ l1 d → l1 d ≤ 2 ^ (k + 1) - 2 →
              d ∉ gen (2 ^ (k + 1) - 1) →
              ((nbrs d).filter (· ∈ gen (2 ^ (k + 1) - 1))).card ≠ 1 := by
            intro ⟨x, y⟩ hE hge hle hd
            have hE' : 0 < x ∧ (y.natAbs : ℤ) < (x.natAbs : ℤ) := ⟨hE.1, by exact_mod_cast hE.2⟩
            have hge_z : (2 ^ k : ℤ) + 1 ≤ (x.natAbs : ℤ) + y.natAbs := by
              have h1 : (2 ^ k + 1 : ℕ) ≤ x.natAbs + y.natAbs := hge
              rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_add, cast_two_pow, Nat.cast_one] at h1
              exact h1
            have hle_z : (x.natAbs : ℤ) + y.natAbs ≤ 2 * (2 ^ k : ℤ) - 2 := by
              have h1 : x.natAbs + y.natAbs ≤ 2 * 2 ^ k - 2 := by
                dsimp [l1] at hle; rw [← Nat.pow_succ']; exact hle
              rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul,
                  cast_two_pow] at h1
              omega
            rw [h_split]
            rw [east_nbrs_card (by omega) (h_decomp (2 ^ k - 1) (by omega)) hE hge]
            apply h_dead_k
            · intro hmem
              apply hd
              rw [h_decomp_end]
              simp only [Finset.mem_union]
              refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
              simp only [B0, Finset.mem_image, Finset.mem_filter]
              refine ⟨(x - (2 ^ k : ℤ), y), ⟨hmem, ?_⟩, by ext <;> simp⟩
              rintro ⟨hneg, hlt⟩
              have hlt_z : (y.natAbs : ℤ) < ((x - (2 ^ k : ℤ)).natAbs : ℤ) := by exact_mod_cast hlt
              omega
            · dsimp [l1]
              rw [← Int.ofNat_le, Nat.cast_add, cast_two_pow_sub_one k]
              omega
          have hwedge : isEast c ∨ isNorth c ∨ isWest c ∨ isSouth c := by
            rcases c with ⟨x, y⟩
            dsimp [isEast, isNorth, isWest, isSouth]
            omega
          rcases hwedge with hE | hN | hW | hS
          · exact h_dead_east c hE hl1_ge hl1_le hc
          · rw [← card_nbrs_equiv rotEquiv.symm
              (fun g d => (rot_symm_mem_gen_iff g d).symm)
              (fun x => by
                have hrot := image_nbrs_rot (rotEquiv.symm x)
                rw [rotEquiv.apply_symm_apply] at hrot
                ext d
                simp only [Finset.mem_image]
                constructor
                · rintro ⟨a, ha, rfl⟩
                  rw [← hrot, Finset.mem_image] at ha
                  rcases ha with ⟨b, hb, rfl⟩
                  simpa using hb
                · intro hd
                  refine ⟨rotEquiv d, ?_, rotEquiv.symm_apply_apply d⟩
                  rw [← hrot]
                  exact Finset.mem_image_of_mem _ hd) _ c]
            refine h_dead_east _ (by rwa [← rot_isEast, rot_apply_symm])
              (by rw [rot_l1_symm]; exact hl1_ge) (by rw [rot_l1_symm]; exact hl1_le) ?_
            rwa [rot_symm_mem_gen_iff]
          · rw [← card_nbrs_equiv negXEquiv mem_gen_negX image_nbrs_negX _ c]
            refine h_dead_east _ ?_ ?_ ?_ ?_
            · dsimp [isEast, isWest, negXEquiv] at hW ⊢; omega
            · dsimp [l1, negXEquiv] at *; omega
            · dsimp [l1, negXEquiv] at *; omega
            · rwa [← mem_gen_negX]
          · rw [← card_nbrs_equiv rotEquiv mem_gen_rot image_nbrs_rot _ c]
            refine h_dead_east _ ?_ ?_ ?_ ?_
            · dsimp [rotEquiv]; exact rot_isSouth.mpr hS
            · dsimp [l1, rotEquiv] at *; omega
            · dsimp [l1, rotEquiv] at *; omega
            · rwa [← mem_gen_rot]
    exact ⟨h_ring_next, h_dead_next⟩

lemma uw_decomp (k s : ℕ) (hs : s < 2 ^ k) :
    gen (2 ^ k + s) = gen (2 ^ k - 1) ∪ B0 k s ∪ B1 k s ∪ B2 k s ∪ B3 k s :=
  decomp_step k (uw_decomp_all_k k).1 (uw_decomp_all_k k).2 s hs

/-! ### Part 3: Cardinality recurrences and closed-form values of `uw` -/

lemma card_gen_nonWest (s : ℕ) :
    4 * ((gen s).filter nonWest).card = 3 * (gen s).card + 1 := by
  have hE_N : ((gen s).filter isEast).card = ((gen s).filter isNorth).card := by
    rw [← Finset.card_image_of_injective _ rotEquiv.injective]
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨d, ⟨hd, hE⟩, rfl⟩
      exact ⟨(mem_gen_rot s d).mp hd, rot_isEast.mpr hE⟩
    · rintro ⟨hc, hN⟩
      refine ⟨rotEquiv.symm c, ⟨(rot_symm_mem_gen_iff s c).mpr hc, ?_⟩, rotEquiv.apply_symm_apply c⟩
      rwa [← rot_isEast, rot_apply_symm]
  have hN_W : ((gen s).filter isNorth).card = ((gen s).filter isWest).card := by
    rw [← Finset.card_image_of_injective _ rotEquiv.injective]
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨d, ⟨hd, hN⟩, rfl⟩
      exact ⟨(mem_gen_rot s d).mp hd, rot_isNorth.mpr hN⟩
    · rintro ⟨hc, hW⟩
      refine ⟨rotEquiv.symm c, ⟨(rot_symm_mem_gen_iff s c).mpr hc, ?_⟩, rotEquiv.apply_symm_apply c⟩
      rwa [← rot_isNorth, rot_apply_symm]
  have hW_S : ((gen s).filter isWest).card = ((gen s).filter isSouth).card := by
    rw [← Finset.card_image_of_injective _ rotEquiv.injective]
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨d, ⟨hd, hW⟩, rfl⟩
      exact ⟨(mem_gen_rot s d).mp hd, rot_isWest.mpr hW⟩
    · rintro ⟨hc, hS⟩
      refine ⟨rotEquiv.symm c, ⟨(rot_symm_mem_gen_iff s c).mpr hc, ?_⟩, rotEquiv.apply_symm_apply c⟩
      rwa [← rot_isWest, rot_apply_symm]
  have h0_mem : ((0 : ℤ), (0 : ℤ)) ∈ gen s := gen_mono (Nat.zero_le s) (by simp [gen])
  have hpart : gen s = insert ((0 : ℤ), (0 : ℤ))
      ((gen s).filter isEast ∪ (gen s).filter isNorth ∪
       (gen s).filter isWest ∪ (gen s).filter isSouth) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · intro hc
      by_cases hx : x = 0 ∧ y = 0
      · exact Or.inl hx
      · refine Or.inr ?_
        have hne : x.natAbs ≠ y.natAbs := fun hdiag => by
          have := diag_not_mem_gen hc hdiag
          simp_all
        have hwedge : isEast (x, y) ∨ isNorth (x, y) ∨ isWest (x, y) ∨ isSouth (x, y) := by
          dsimp [isEast, isNorth, isWest, isSouth]
          omega
        tauto
    · rintro (⟨rfl, rfl⟩ | (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩)) <;> assumption
  have h0_not_wedges : ((0 : ℤ), (0 : ℤ)) ∉
      ((gen s).filter isEast ∪ (gen s).filter isNorth ∪
       (gen s).filter isWest ∪ (gen s).filter isSouth) := by
    simp [Finset.mem_union, Finset.mem_filter, isEast, isNorth, isWest, isSouth]
  have hd_EN : Disjoint ((gen s).filter isEast) ((gen s).filter isNorth) :=
    Finset.disjoint_filter.mpr fun ⟨x, y⟩ _ hE hN => by dsimp [isEast, isNorth] at *; omega
  have hd_EW : Disjoint ((gen s).filter isEast) ((gen s).filter isWest) :=
    Finset.disjoint_filter.mpr fun ⟨x, y⟩ _ hE hW => by dsimp [isEast, isWest] at *; omega
  have hd_ES : Disjoint ((gen s).filter isEast) ((gen s).filter isSouth) :=
    Finset.disjoint_filter.mpr fun ⟨x, y⟩ _ hE hS => by dsimp [isEast, isSouth] at *; omega
  have hd_NW : Disjoint ((gen s).filter isNorth) ((gen s).filter isWest) :=
    Finset.disjoint_filter.mpr fun ⟨x, y⟩ _ hN hW => by dsimp [isNorth, isWest] at *; omega
  have hd_NS : Disjoint ((gen s).filter isNorth) ((gen s).filter isSouth) :=
    Finset.disjoint_filter.mpr fun ⟨x, y⟩ _ hN hS => by dsimp [isNorth, isSouth] at *; omega
  have hd_WS : Disjoint ((gen s).filter isWest) ((gen s).filter isSouth) :=
    Finset.disjoint_filter.mpr fun ⟨x, y⟩ _ hW hS => by dsimp [isWest, isSouth] at *; omega
  have hcard_gen : (gen s).card = 1 + 4 * ((gen s).filter isWest).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_insert_of_notMem h0_not_wedges]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hd_ES, hd_NS⟩, hd_WS⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_EW, hd_NW⟩),
        Finset.card_union_of_disjoint hd_EN]
    omega
  have hnw_split : ((gen s).filter nonWest).card + ((gen s).filter isWest).card = (gen s).card := by
    have hdisj : Disjoint ((gen s).filter nonWest) ((gen s).filter isWest) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : (gen s).filter nonWest ∪ (gen s).filter isWest = gen s := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, nonWest]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

lemma uw_recurrence {k s : ℕ} (hs : s < 2 ^ k) :
    uw (2 ^ k + s + 1) = uw (2 ^ k) + 3 * uw (s + 1) + 1 := by
  have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  simp only [uw, show 2 ^ k + s + 1 - 1 = 2 ^ k + s from by omega,
    show s + 1 - 1 = s from by omega]
  rw [uw_decomp k s hs]
  have hd_base : Disjoint (gen (2 ^ k - 1)) (B0 k s ∪ B1 k s ∪ B2 k s ∪ B3 k s) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have hl1_le : l1 c ≤ 2 ^ k - 1 := mem_gen_l1_le hc1
    simp only [Finset.mem_union] at hc2
    rcases hc2 with ((h0 | h1) | h2) | h3
    · have := (mem_B0_subset_east hs h0).2; omega
    · have := (mem_B1_subset_north hs h1).2; omega
    · have := (mem_B2_subset_west hs h2).2; omega
    · have := (mem_B3_subset_south hs h3).2; omega
  have hd01 : Disjoint (B0 k s) (B1 k s) := Finset.disjoint_left.mpr fun c h0 h1 => by
    have := (mem_B0_subset_east hs h0).1; have := (mem_B1_subset_north hs h1).1
    dsimp [isEast, isNorth] at *; omega
  have hd02 : Disjoint (B0 k s) (B2 k s) := Finset.disjoint_left.mpr fun c h0 h2 => by
    have := (mem_B0_subset_east hs h0).1; have := (mem_B2_subset_west hs h2).1
    dsimp [isEast, isWest] at *; omega
  have hd03 : Disjoint (B0 k s) (B3 k s) := Finset.disjoint_left.mpr fun c h0 h3 => by
    have := (mem_B0_subset_east hs h0).1; have := (mem_B3_subset_south hs h3).1
    dsimp [isEast, isSouth] at *; omega
  have hd12 : Disjoint (B1 k s) (B2 k s) := Finset.disjoint_left.mpr fun c h1 h2 => by
    have := (mem_B1_subset_north hs h1).1; have := (mem_B2_subset_west hs h2).1
    dsimp [isNorth, isWest] at *; omega
  have hd13 : Disjoint (B1 k s) (B3 k s) := Finset.disjoint_left.mpr fun c h1 h3 => by
    have := (mem_B1_subset_north hs h1).1; have := (mem_B3_subset_south hs h3).1
    dsimp [isNorth, isSouth] at *; omega
  have hd23 : Disjoint (B2 k s) (B3 k s) := Finset.disjoint_left.mpr fun c h2 h3 => by
    have := (mem_B2_subset_west hs h2).1; have := (mem_B3_subset_south hs h3).1
    dsimp [isWest, isSouth] at *; omega
  have hB0_card : (B0 k s).card = ((gen s).filter nonWest).card := by
    apply Finset.card_image_of_injective
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have hB1_card : (B1 k s).card = (B0 k s).card :=
    Finset.card_image_of_injective _ rotEquiv.injective
  have hB2_card : (B2 k s).card = (B1 k s).card :=
    Finset.card_image_of_injective _ rotEquiv.injective
  have hB3_card : (B3 k s).card = (B2 k s).card :=
    Finset.card_image_of_injective _ rotEquiv.injective
  have h_reassoc : gen (2 ^ k - 1) ∪ B0 k s ∪ B1 k s ∪ B2 k s ∪ B3 k s =
      gen (2 ^ k - 1) ∪ (B0 k s ∪ B1 k s ∪ B2 k s ∪ B3 k s) := by
    simp only [Finset.union_assoc]
  rw [h_reassoc, Finset.card_union_of_disjoint hd_base]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01]
  have h_nw := card_gen_nonWest s
  omega

lemma uw_pow_two (k : ℕ) : 3 * uw (2 ^ k) + 1 = 4 ^ (k + 1) := by
  induction k with
  | zero =>
    simp [uw, gen]
  | succ k ih =>
    have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hrec := uw_recurrence (k := k) (s := 2 ^ k - 1) (by omega)
    rw [show 2 ^ k + (2 ^ k - 1) + 1 = 2 ^ (k + 1) from by rw [Nat.pow_succ]; omega,
        show 2 ^ k - 1 + 1 = 2 ^ k from by omega] at hrec
    rw [Nat.pow_succ (4 : ℕ) (k + 1)]
    omega

lemma uw_pow_two_add {k m : ℕ} (hm : m < k) : uw (2 ^ k + 2 ^ m) = uw (2 ^ k) + 4 ^ (m + 1) := by
  have hm_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hm_lt : 2 ^ m < 2 ^ k := Nat.pow_lt_pow_right (by omega) hm
  have hrec := uw_recurrence (k := k) (s := 2 ^ m - 1) (by omega)
  rw [show 2 ^ k + (2 ^ m - 1) + 1 = 2 ^ k + 2 ^ m from by omega,
      show 2 ^ m - 1 + 1 = 2 ^ m from by omega] at hrec
  have hpow := uw_pow_two m
  omega

/-! ### Part 4: Closed-form evaluation of `A048645`, `A032925`, and `A209492` -/

lemma two_dvd_tri (k : ℕ) : 2 ∣ k ^ 2 - k + 2 := by
  induction k with
  | zero => exact ⟨1, rfl⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + k, ?_⟩
    have hk : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
    have hk1 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by omega) (k + 1)
    have hstep : (k + 1) ^ 2 - (k + 1) + 2 = (k ^ 2 - k + 2) + 2 * k := by
      zify [hk, hk1]
      ring
    rw [hstep, hq]
    ring

def triK (i : ℕ) : ℕ := (1 + Nat.sqrt (8 * i - 7)) / 2
def triM (i : ℕ) : ℕ := i - ((triK i) ^ 2 - triK i + 2) / 2

lemma tri_bounds {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ triK i ∧ (triK i ^ 2 - triK i + 2) / 2 ≤ i ∧ triM i < triK i ∧
      2 * ((triK i ^ 2 - triK i + 2) / 2) = triK i ^ 2 - triK i + 2 := by
  set s := Nat.sqrt (8 * i - 7)
  set k := (1 + s) / 2
  have hs1 : s ^ 2 ≤ 8 * i - 7 := by
    rw [sq]
    exact Nat.sqrt_le (8 * i - 7)
  have hs2 : 8 * i - 7 < (s + 1) ^ 2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt (8 * i - 7)
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs2
    omega
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hsk1 : 2 * k - 1 ≤ s := by dsimp [k]; omega
  have hsk2 : s ≤ 2 * k := by dsimp [k]; omega
  have hsq1 : (2 * k - 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hsk1 2
  have hsq2 : (s + 1) ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hdvd : 2 ∣ k ^ 2 - k + 2 := two_dvd_tri k
  have heq2 : 2 * ((k ^ 2 - k + 2) / 2) = k ^ 2 - k + 2 := Nat.mul_div_cancel' hdvd
  have hk2 : 1 ≤ 2 * k := by omega
  have hi7 : 7 ≤ 8 * i := by omega
  have hk_le_k2 : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
  have h_low : k ^ 2 - k + 2 ≤ 2 * i := by
    zify [hk_pos, hk_le_k2, hi, hk2, hi7] at hsq1 hs1 ⊢
    nlinarith
  have h_high : 2 * i < k ^ 2 + k + 2 := by
    zify [hk_pos, hk_le_k2, hi, hk2, hi7] at hs2 hsq2 ⊢
    nlinarith
  have hle_i : (k ^ 2 - k + 2) / 2 ≤ i := by omega
  have hlt_k : i - (k ^ 2 - k + 2) / 2 < k := by omega
  exact ⟨hk_pos, hle_i, hlt_k, heq2⟩

lemma tri_coord_unique {k m : ℕ} (hk : 1 ≤ k) (hm : m < k) :
    let i := (k ^ 2 - k + 2) / 2 + m
    1 ≤ i ∧ triK i = k ∧ triM i = m := by
  intro i
  have hdvd : 2 ∣ k ^ 2 - k + 2 := two_dvd_tri k
  have heq2 : 2 * ((k ^ 2 - k + 2) / 2) = k ^ 2 - k + 2 := Nat.mul_div_cancel' hdvd
  have hk_le_k2 : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
  have hi_2 : 2 * i = k ^ 2 - k + 2 + 2 * m := by dsimp [i]; omega
  have hi_pos : 1 ≤ i := by omega
  have hk2 : 1 ≤ 2 * k := by omega
  have hi7 : 7 ≤ 8 * i := by omega
  have h_sq_low : (2 * k - 1) ^ 2 ≤ 8 * i - 7 := by
    zify [hk, hk_le_k2, hi_pos, hk2, hi7] at hi_2 ⊢
    nlinarith
  have h_sq_high : 8 * i - 7 < (2 * k + 1) ^ 2 := by
    zify [hk, hk_le_k2, hi_pos, hk2, hi7] at hi_2 ⊢
    nlinarith
  have hs_low : 2 * k - 1 ≤ Nat.sqrt (8 * i - 7) := Nat.le_sqrt.mpr (by simpa [sq] using h_sq_low)
  have hs_high : Nat.sqrt (8 * i - 7) < 2 * k + 1 := Nat.sqrt_lt'.mpr (by simpa [sq] using h_sq_high)
  have hK : triK i = k := by dsimp [triK]; omega
  have hM : triM i = m := by dsimp [triM]; rw [hK]; dsimp [i]; omega
  exact ⟨hi_pos, hK, hM⟩

def seq048645 (i : ℕ) : ℕ :=
  if i = 0 then 1 else 2 ^ (triK i - 1) + 2 ^ (triM i)

lemma seq048645_strictMono : StrictMono seq048645 := by
  intro i j hij
  rcases eq_or_ne i 0 with rfl | hi0
  · have hj1 : 1 ≤ j := hij
    simp only [seq048645, ite_true, show j ≠ 0 by omega, ite_false]
    have h1 : 1 ≤ 2 ^ (triK j - 1) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (triM j) := Nat.one_le_two_pow
    omega
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hj1 : 1 ≤ j := le_trans hi1 hij.le
    obtain ⟨hk1, hle1, hm1_lt, _⟩ := tri_bounds hi1
    obtain ⟨hk2, hle2, hm2_lt, _⟩ := tri_bounds hj1
    have hi_eq : i = (triK i ^ 2 - triK i + 2) / 2 + triM i := by dsimp [triM]; omega
    have hj_eq : j = (triK j ^ 2 - triK j + 2) / 2 + triM j := by dsimp [triM]; omega
    have hk_le : triK i ≤ triK j := by
      by_contra hlt
      have hk21 : triK j + 1 ≤ triK i := by omega
      have h1 : 2 * j < triK j ^ 2 + triK j + 2 := by
        have hjm := tri_bounds hj1
        have hlt' : triM j < triK j := hjm.2.2.1
        have heq' : 2 * ((triK j ^ 2 - triK j + 2) / 2) = triK j ^ 2 - triK j + 2 := hjm.2.2.2
        have hsq : triK j ≤ triK j ^ 2 := Nat.le_self_pow (by omega) (triK j)
        omega
      have h2 : triK i ^ 2 - triK i + 2 ≤ 2 * i := by
        have him := tri_bounds hi1
        have heq' : 2 * ((triK i ^ 2 - triK i + 2) / 2) = triK i ^ 2 - triK i + 2 := him.2.2.2
        omega
      have hk1_sq : triK i ≤ triK i ^ 2 := Nat.le_self_pow (by omega) (triK i)
      have hk2_sq : triK j ≤ triK j ^ 2 := Nat.le_self_pow (by omega) (triK j)
      zify [hk1, hk2, hk1_sq, hk2_sq] at h1 h2
      nlinarith
    simp only [seq048645, show i ≠ 0 by omega, show j ≠ 0 by omega, ite_false]
    rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
    · have hm_lt : triM i < triM j := by
        rw [hk_eq] at hi_eq
        omega
      rw [hk_eq]
      have hpow : 2 ^ triM i < 2 ^ triM j := Nat.pow_lt_pow_right (by omega) hm_lt
      omega
    · have h1 : 2 ^ (triK i - 1) ≤ 2 ^ (triK j - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ triM i ≤ 2 ^ (triK j - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (triK j - 2) + 2 ^ (triK j - 2) = 2 ^ (triK j - 1) := by
        rw [show triK j - 1 = (triK j - 2) + 1 by omega, Nat.pow_succ]
        ring
      have h4 : 0 < 2 ^ triM j := by positivity
      calc
        2 ^ (triK i - 1) + 2 ^ triM i ≤ 2 ^ (triK j - 2) + 2 ^ (triK j - 2) :=
          Nat.add_le_add h1 h2
        _ = 2 ^ (triK j - 1) := h3
        _ < 2 ^ (triK j - 1) + 2 ^ triM j := Nat.lt_add_of_pos_right h4

lemma digits_two_pow (k : ℕ) : (Nat.digits 2 (2 ^ k)).count 1 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hadd := Nat.digits_add 2 (by omega) 0 (2 ^ k) (by omega) (Or.inr (by positivity))
    rw [zero_add, ← Nat.pow_succ'] at hadd
    rw [hadd, List.count_cons, show (0 == (1 : ℕ)) = false by decide]
    simpa using ih

lemma digits_two_pows {a b : ℕ} (hab : a < b) :
    (Nat.digits 2 (2 ^ b + 2 ^ a)).count 1 = 2 := by
  induction a generalizing b with
  | zero =>
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hadd := Nat.digits_add 2 (by omega) 1 (2 ^ b') (by omega) (Or.inl (by omega))
    rw [show 1 + 2 * 2 ^ b' = 2 ^ (b' + 1) + 2 ^ 0 by rw [Nat.pow_succ']; ring] at hadd
    rw [hadd, List.count_cons, show (1 == (1 : ℕ)) = true by decide, digits_two_pow b']
    decide
  | succ a ih =>
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hadd := Nat.digits_add 2 (by omega) 0 (2 ^ b' + 2 ^ a) (by omega)
      (Or.inr (by positivity))
    rw [show 0 + 2 * (2 ^ b' + 2 ^ a) = 2 ^ (b' + 1) + 2 ^ (a + 1) by
      rw [Nat.pow_succ', Nat.pow_succ']; ring] at hadd
    rw [hadd, List.count_cons, show (0 == (1 : ℕ)) = false by decide]
    simpa using ih (by omega)

lemma digits_two_count_zero {x : ℕ} (hx : (Nat.digits 2 x).count 1 = 0) : x = 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases eq_or_ne x 0 with rfl | hx0
    · rfl
    · have hdig := Nat.digits_of_two_le_of_pos (by omega : 2 ≤ 2) (Nat.pos_of_ne_zero hx0)
      rw [hdig, List.count_cons] at hx
      have hmod : x % 2 = 0 := by
        have : x % 2 < 2 := Nat.mod_lt x (by omega)
        by_contra h1
        have h1' : x % 2 = 1 := by omega
        simp [h1'] at hx
      have hx' : (Nat.digits 2 (x / 2)).count 1 = 0 := by simpa [hmod] using hx
      have hdiv := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by omega)) hx'
      omega

lemma exists_pow_of_digits_count_one :
    ∀ x, (Nat.digits 2 x).count 1 = 1 → ∃ k, x = 2 ^ k := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp at hx
    · have hdig := Nat.digits_of_two_le_of_pos (by omega : 2 ≤ 2) (Nat.pos_of_ne_zero hx0)
      rw [hdig, List.count_cons] at hx
      have hlt2 : x % 2 < 2 := Nat.mod_lt x (by omega)
      rcases Nat.mod_two_eq_zero_or_one x with hm0 | hm1
      · simp only [hm0, show ((0 : ℕ) == 1) = false by decide] at hx
        obtain ⟨k, hk⟩ := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by omega)) hx
        exact ⟨k + 1, by rw [Nat.pow_succ']; omega⟩
      · simp only [hm1, show ((1 : ℕ) == 1) = true by decide, if_true] at hx
        have h0 : (Nat.digits 2 (x / 2)).count 1 = 0 := by omega
        have hdiv := digits_two_count_zero h0
        exact ⟨0, by omega⟩

lemma exists_two_pows_of_digits_count_two :
    ∀ x, (Nat.digits 2 x).count 1 = 2 → ∃ a b, a < b ∧ x = 2 ^ b + 2 ^ a := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp at hx
    · have hdig := Nat.digits_of_two_le_of_pos (by omega : 2 ≤ 2) (Nat.pos_of_ne_zero hx0)
      rw [hdig, List.count_cons] at hx
      rcases Nat.mod_two_eq_zero_or_one x with hm0 | hm1
      · simp only [hm0, show ((0 : ℕ) == 1) = false by decide] at hx
        obtain ⟨a, b, hab, hdiv⟩ :=
          ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by omega)) hx
        refine ⟨a + 1, b + 1, by omega, ?_⟩
        rw [Nat.pow_succ', Nat.pow_succ']
        omega
      · simp only [hm1, show ((1 : ℕ) == 1) = true by decide, if_true] at hx
        have h1 : (Nat.digits 2 (x / 2)).count 1 = 1 := by omega
        obtain ⟨k, hdiv⟩ := exists_pow_of_digits_count_one (x / 2) h1
        refine ⟨0, k + 1, by omega, ?_⟩
        rw [Nat.pow_succ', Nat.pow_zero]
        omega

lemma seq048645_range (x : ℕ) :
    ((Nat.digits 2 x).count 1 = 1 ∨ (Nat.digits 2 x).count 1 = 2) ↔ ∃ i, seq048645 i = x := by
  constructor
  · rintro (h1 | h2)
    · obtain ⟨k, rfl⟩ := exists_pow_of_digits_count_one x h1
      rcases eq_or_ne k 0 with rfl | hk0
      · exact ⟨0, by simp [seq048645]⟩
      · obtain ⟨hi1, hK, hM⟩ := tri_coord_unique (by omega : 1 ≤ k) (by omega : k - 1 < k)
        refine ⟨(k ^ 2 - k + 2) / 2 + (k - 1), ?_⟩
        simp only [seq048645, show (k ^ 2 - k + 2) / 2 + (k - 1) ≠ 0 by omega, ite_false, hK, hM]
        conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
        ring
    · obtain ⟨a, b, hab, rfl⟩ := exists_two_pows_of_digits_count_two x h2
      obtain ⟨hi1, hK, hM⟩ := tri_coord_unique (by omega : 1 ≤ b + 1) (by omega : a < b + 1)
      refine ⟨((b + 1) ^ 2 - (b + 1) + 2) / 2 + a, ?_⟩
      simp only [seq048645, show ((b + 1) ^ 2 - (b + 1) + 2) / 2 + a ≠ 0 by omega, ite_false, hK, hM]
      simp
  · rintro ⟨i, rfl⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [seq048645]
    · obtain ⟨hk1, _, hm_lt, _⟩ := tri_bounds (Nat.pos_of_ne_zero hi0)
      simp only [seq048645, hi0, ite_false]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm_lt) with hm1_lt | hm1_eq
      · right
        exact digits_two_pows (by omega : triM i < triK i - 1)
      · left
        have hm_eq : triM i = triK i - 1 := by omega
        rw [hm_eq, ← two_mul, ← Nat.pow_succ']
        exact digits_two_pow _

lemma A048645_eq {n : ℕ} (_hn : 1 ≤ n) : A048645 n = seq048645 (n - 1) := by
  dsimp [A048645]
  exact nth_eq_of_strictMono_range seq048645_strictMono seq048645_range (n - 1)

def g4 : ℕ → ℕ
  | 0 => 0
  | m + 1 => 4 * g4 (m / 2) + (m % 2 + 1)

lemma g4_lt_succ : ∀ m, g4 m < g4 (m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · rcases eq_or_ne q 0 with rfl | hq0
      · have : m = 0 := by omega
        subst this
        simp [g4]
      · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
        have hm : m = 2 * q' + 2 := by omega
        rw [hm]
        have hev : g4 (2 * q' + 2) = 4 * g4 q' + 2 := by
          conv_lhs => rw [show 2 * q' + 2 = (2 * q' + 1) + 1 from rfl, g4]
          have h1 : (2 * q' + 1) / 2 = q' := by omega
          have h2 : (2 * q' + 1) % 2 = 1 := by omega
          rw [h1, h2]
        have hod : g4 (2 * q' + 3) = 4 * g4 (q' + 1) + 1 := by
          conv_lhs => rw [show 2 * q' + 3 = (2 * q' + 2) + 1 from rfl, g4]
          have h1 : (2 * q' + 2) / 2 = q' + 1 := by omega
          have h2 : (2 * q' + 2) % 2 = 0 := by omega
          rw [h1, h2]
        have hlt := ih q' (by omega)
        rw [hev, hod]
        omega
    · rw [hq]
      have h1 : g4 (2 * q + 1) = 4 * g4 q + 1 := by
        conv_lhs => rw [g4]
        have ha : (2 * q) / 2 = q := by omega
        have hb : (2 * q) % 2 = 0 := by omega
        rw [ha, hb]
      have h2 : g4 (2 * q + 2) = 4 * g4 q + 2 := by
        conv_lhs => rw [show 2 * q + 1 + 1 = (2 * q + 1) + 1 from rfl, g4]
        have ha : (2 * q + 1) / 2 = q := by omega
        have hb : (2 * q + 1) % 2 = 1 := by omega
        rw [ha, hb]
      rw [h1, h2]
      omega

lemma g4_strictMono : StrictMono g4 := strictMono_nat_of_lt_succ g4_lt_succ

lemma g4_digits_prop : ∀ j : ℕ,
    0 < g4 (j + 1) ∧ ∀ d ∈ Nat.digits 4 (g4 (j + 1)), d = 1 ∨ d = 2 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hpos : 0 < g4 (j + 1) := by rw [g4]; omega
    refine ⟨hpos, ?_⟩
    have hadd := Nat.digits_add 4 (by omega) (j % 2 + 1) (g4 (j / 2)) (by omega) (Or.inl (by omega))
    rw [show j % 2 + 1 + 4 * g4 (j / 2) = g4 (j + 1) by rw [g4]; omega] at hadd
    rw [hadd]
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · rcases eq_or_ne (j / 2) 0 with hj0 | hj0
      · simp [hj0, g4] at hd
      · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        rw [hj'] at hd
        exact (ih j' (by omega)).2 d hd

lemma g4_range (x : ℕ) :
    (0 < x ∧ ∀ d ∈ Nat.digits 4 x, d = 1 ∨ d = 2) ↔ ∃ j : ℕ, g4 (j + 1) = x := by
  constructor
  · rintro ⟨hx, hdig⟩
    induction x using Nat.strong_induction_on with
    | h x ih =>
      have hds := Nat.digits_of_two_le_of_pos (by omega : 2 ≤ 4) hx
      rw [hds] at hdig
      have hmod : x % 4 = 1 ∨ x % 4 = 2 := hdig (x % 4) (by simp)
      have hrest : ∀ d ∈ Nat.digits 4 (x / 4), d = 1 ∨ d = 2 := fun d hd => hdig d (by simp [hd])
      rcases eq_or_ne (x / 4) 0 with hq0 | hq0
      · rcases hmod with hm | hm
        · exact ⟨0, by simp [g4]; omega⟩
        · exact ⟨1, by simp [g4]; omega⟩
      · obtain ⟨q, hq⟩ := ih (x / 4) (Nat.div_lt_self hx (by omega)) (Nat.pos_of_ne_zero hq0) hrest
        rcases hmod with hm | hm
        · refine ⟨2 * q + 2, ?_⟩
          rw [show 2 * q + 2 + 1 = (2 * q + 2) + 1 from rfl, g4]
          have h1 : (2 * q + 2) / 2 = q + 1 := by omega
          have h2 : (2 * q + 2) % 2 = 0 := by omega
          rw [h1, h2, hq]
          omega
        · refine ⟨2 * q + 3, ?_⟩
          rw [show 2 * q + 3 + 1 = (2 * q + 3) + 1 from rfl, g4]
          have h1 : (2 * q + 3) / 2 = q + 1 := by omega
          have h2 : (2 * q + 3) % 2 = 1 := by omega
          rw [h1, h2, hq]
          omega
  · rintro ⟨j, rfl⟩
    exact g4_digits_prop j

lemma A032925_eq {m : ℕ} (hm : 1 ≤ m) : A032925 m = g4 m := by
  dsimp [A032925]
  have hf : StrictMono fun j : ℕ => g4 (j + 1) := g4_strictMono.comp (fun a b hab => by omega)
  have heq := nth_eq_of_strictMono_range hf g4_range (m - 1)
  rw [show m - 1 + 1 = m from by omega] at heq
  exact heq

lemma g4_odd (q : ℕ) : g4 (2 * q + 1) = 4 * g4 q + 1 := by
  rw [g4]
  have h1 : (2 * q) / 2 = q := by omega
  have h2 : (2 * q) % 2 = 0 := by omega
  rw [h1, h2]

lemma g4_even (q : ℕ) : g4 (2 * q + 2) = 4 * g4 q + 2 := by
  rw [show 2 * q + 2 = (2 * q + 1) + 1 from rfl, g4]
  have h1 : (2 * q + 1) / 2 = q := by omega
  have h2 : (2 * q + 1) % 2 = 1 := by omega
  rw [h1, h2]

lemma g4_pow_sub_one (r : ℕ) : g4 (2 ^ (r + 1) - 1) = uw (2 ^ r) := by
  induction r with
  | zero =>
    simp [g4, uw, gen]
  | succ r ih =>
    have hr : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    rw [show 2 ^ (r + 2) - 1 = 2 * (2 ^ (r + 1) - 1) + 1 by rw [Nat.pow_succ (2 : ℕ) (r + 1)]; omega]
    rw [g4_odd, ih]
    have hpow := uw_pow_two r
    have hpow_next := uw_pow_two (r + 1)
    rw [Nat.pow_succ (4 : ℕ) (r + 1)] at hpow_next
    omega

lemma g4_pow_eq (r : ℕ) : g4 (2 ^ (r + 1)) = uw (2 ^ r) + 1 := by
  have hr : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rw [show 2 ^ (r + 1) = 2 * (2 ^ r - 1) + 2 by rw [Nat.pow_succ]; omega]
  rw [g4_even]
  cases r with
  | zero => simp [g4, uw, gen]
  | succ r' =>
    rw [g4_pow_sub_one r']
    have h1 := uw_pow_two r'
    have h2 := uw_pow_two (r' + 1)
    rw [Nat.pow_succ (4 : ℕ) (r' + 1)] at h2
    omega

lemma g4_two_pows : ∀ m k : ℕ, m + 1 < k →
    g4 (2 ^ k + 2 ^ (m + 1) - 1) = uw (2 ^ (k - 1)) + 4 ^ (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨k'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
    rw [show 2 ^ (k'' + 2) + 2 ^ 1 - 1 = 2 * 2 ^ (k'' + 1) + 1 by
      rw [Nat.pow_succ (2 : ℕ) (k'' + 1)]; omega]
    rw [g4_odd, g4_pow_eq k'']
    have h1 := uw_pow_two k''
    have h2 := uw_pow_two (k'' + 1)
    rw [Nat.pow_succ (4 : ℕ) (k'' + 1)] at h2
    rw [show k'' + 2 - 1 = k'' + 1 from by omega]
    simp only [zero_add, pow_one]
    omega
  | succ m ih =>
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hm' : m + 1 < k' := by omega
    have hk1 : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
    have hm1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    rw [show 2 ^ (k' + 1) + 2 ^ (m + 2) - 1 = 2 * (2 ^ k' + 2 ^ (m + 1) - 1) + 1 by
      rw [Nat.pow_succ (2 : ℕ) k', Nat.pow_succ (2 : ℕ) (m + 1)]; omega]
    have ih' := ih k' hm'
    rw [g4_odd, ih']
    obtain ⟨k'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
    have h1 := uw_pow_two k''
    have h2 := uw_pow_two (k'' + 1)
    rw [Nat.pow_succ (4 : ℕ) (k'' + 1)] at h2
    rw [Nat.pow_succ (4 : ℕ) (m + 1)]
    rw [show k'' + 1 + 1 - 1 = k'' + 1 from by omega,
        show k'' + 1 - 1 = k'' from by omega]
    omega

lemma main_proof : ∀ n : ℕ, 1 ≤ n → a n = A032925 (A209492 (n - 1)) := by
  intro n hn
  dsimp [a]
  rw [A048645_eq hn]
  set i := n - 1
  rcases eq_or_ne i 0 with hi0 | hi0
  · rw [hi0]
    simp [seq048645, A209492, uw, gen, A032925_eq (m := 1) le_rfl, g4]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    obtain ⟨hk1, _, hm_lt, _⟩ := tri_bounds hi1
    have h209 : A209492 i = 2 ^ triK i + 2 ^ (triM i + 1) - 1 := by
      dsimp [A209492]
      rw [if_neg hi0]
      rfl
    have h209_pos : 1 ≤ A209492 i := by
      rw [h209]
      have : 1 ≤ 2 ^ triK i := Nat.one_le_two_pow
      have : 1 ≤ 2 ^ (triM i + 1) := Nat.one_le_two_pow
      omega
    rw [A032925_eq h209_pos, h209]
    simp only [seq048645, hi0, ite_false]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm_lt) with hm1_lt | hm1_eq
    · rw [uw_pow_two_add (by omega : triM i < triK i - 1), g4_two_pows (triM i) (triK i) hm1_lt]
    · have hm_eq : triM i = triK i - 1 := by omega
      rw [hm_eq, show triK i - 1 + 1 = triK i by omega]
      rw [← two_mul, ← Nat.pow_succ', show (triK i - 1).succ = triK i by omega]
      conv_rhs => rw [← two_mul, ← Nat.pow_succ']
      exact (g4_pow_sub_one (triK i)).symm

end OMAOESA255264

theorem OMA.solution : type_of% @OMA.S_oeis_a255264.main :=
  OMAOESA255264.main_proof
