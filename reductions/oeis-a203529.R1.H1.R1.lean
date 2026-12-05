import OMAReductions.R_oeis_a203529_R1
import Mathlib

/-!
# Two-block boundary for A203529 at powers of two

Let d = 4t = 2^r, with r ≥ 4. For d ≤ n ≤ 2d, the denominator count
is n - d. Eight fixed primes are absent from the nonprime prefix, so
all even composites up to n + 8 occur among the first n terms.

Count disjoint families of even composite pairs with sums d, 2d and
3d. With L = (n + 8) / 2, the three cardinalities are t - 2,
min(L, 4t - 2) - 2t and L - 3t, using truncated natural subtraction.
Their sum is at least n - d. This extends the single-sum boundary
argument in desk note 1064824.

The remaining inputs are moduli four and eight, and the range n > 2d
for larger powers of two.
-/

-- Credit: @pRizz

namespace OMA.R_oeis_a203529_R1_H1_R1

open Finset OMA.S_oeis_a203529

private theorem count_nonprime_le (n : ℕ) (hn : 16 ≤ n) :
    Nat.count (fun x : ℕ => 0 < x ∧ ¬ x.Prime) (n+9) ≤ n := by
  let p := fun x : ℕ => 0 < x ∧ ¬ x.Prime
  have hf : (range (n+9)).filter p = (Icc 1 (n+8)).filter p := by
    ext x
    simp only [mem_filter, mem_range, mem_Icc, p]
    constructor
    · rintro ⟨h, h0, hp⟩
      exact ⟨⟨by omega, by omega⟩, h0, hp⟩
    · rintro ⟨⟨hl, hu⟩, h0, hp⟩
      exact ⟨by omega, h0, hp⟩
  have hsub : ({2,3,5,7,11,13,17,19} : Finset ℕ) ⊆
      (Icc 1 (n+8)).filter (fun x => ¬ p x) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by omega⟩, by decide⟩
  have hc := card_le_card hsub
  change 8 ≤ _ at hc
  have h := card_filter_add_card_filter_not p (s := Icc 1 (n+8))
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  change Nat.count p (n+9) ≤ n
  rw [Nat.count_eq_card_filter_range, hf]
  omega

private theorem even_nonprime (v : ℕ) (hv : 2 ≤ v) :
    0 < 2*v ∧ ¬ (2*v).Prime := by
  refine ⟨by omega, fun hp => ?_⟩
  rcases (Nat.dvd_prime hp).mp (dvd_mul_right 2 v) with h | h <;> omega

private theorem index_even (n v : ℕ) (hn : 16 ≤ n) (hv : 2 ≤ v) (hvn : 2*v ≤ n+8) :
    let i := Nat.count (fun x : ℕ => 0 < x ∧ ¬ x.Prime) (2*v) + 1
    1 ≤ i ∧ i ≤ n ∧ c i = 2*v := by
  have hc := count_nonprime_le n hn
  have hh := Nat.count_strict_mono (p := fun x : ℕ => 0 < x ∧ ¬ x.Prime) (even_nonprime v hv) (by omega : 2*v < n+9)
  exact ⟨by omega, by omega, by simp [c, Nat.nth_count (p := fun x : ℕ => 0 < x ∧ ¬ x.Prime) (even_nonprime v hv)]⟩

private theorem count_pairs (a : ℕ → ℕ) (D n : ℕ) :
    ((Icc 1 n ×ˢ Icc 1 n).filter
      (fun z : ℕ × ℕ => z.2 < z.1 ∧ D ∣ a z.2 + a z.1)).card =
        ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if D ∣ a i + a j then 1 else 0 := by
  classical
  trans ∑ z ∈ Icc 1 n ×ˢ Icc 1 n, if z.2 < z.1 ∧ D ∣ a z.2 + a z.1 then (1 : ℕ) else 0
  · simp only [Finset.sum_boole, Nat.cast_id]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j hj
  have hf : Ico 1 j = (Icc 1 n).filter (fun i => i < j) := by
    ext i
    obtain ⟨hjl,hjn⟩ := mem_Icc.mp hj
    simp only [mem_filter, mem_Icc, mem_Ico]
    omega
  rw [hf, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < j <;> simp [h]

private theorem denominator_window (D n : ℕ) (hD : 0 < D) (hn : n ≤ 2*D) :
    (∑ j ∈ range n, j / D) = n - D := by
  have hval {j : ℕ} (hj : j ∈ range n) : j / D = if D ≤ j then 1 else 0 := by
    have hjlt := mem_range.mp hj
    by_cases h : D ≤ j
    · have hlo := (Nat.le_div_iff_mul_le hD).mpr (by simpa using h : 1*D ≤ j)
      have hhi := (Nat.div_lt_iff_lt_mul hD).mpr (by omega : j < 2*D)
      simp [h]
      omega
    · simp [h, Nat.div_eq_of_lt (by omega : j < D)]
  rw [Finset.sum_congr rfl (fun j hj => hval hj), Finset.sum_boole]
  have hf : (range n).filter (fun j => D ≤ j) = Ico D n := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico, and_comm]
  simp only [hf, Nat.card_Ico, Nat.cast_id]

theorem window_bound (t n : ℕ) (ht : 4 ≤ t) (hn : n ≤ 8*t) :
    (∑ j ∈ range n, j/(4*t)) ≤
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if 4*t ∣ c i+c j then 1 else 0 := by
  classical
  rw [denominator_window (4*t) n (by omega) (by omega), ← count_pairs]
  by_cases hn0 : n < 4*t
  · omega
  have hn16 : 16 ≤ n := by omega
  let L := (n+8)/2
  let B (s lo hi : ℕ) : Finset (ℕ × ℕ) := (Icc lo hi).image (fun v => (v,s-v))
  let B1 := B (2*t) (t+1) (2*t-2)
  let B2 := B (4*t) (2*t+1) (min L (4*t-2))
  let B3 := B (6*t) (3*t+1) L
  have spec (s lo hi : ℕ) {z : ℕ × ℕ} (hz : z ∈ B s lo hi) :
      lo ≤ z.1 ∧ z.1 ≤ hi ∧ z.2 = s-z.1 := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    exact ⟨(mem_Icc.mp hv).1, (mem_Icc.mp hv).2, rfl⟩
  have pack {z : ℕ × ℕ} (hz : z ∈ (B1 ∪ B2) ∪ B3) :
      2 ≤ z.2 ∧ z.2 < z.1 ∧ z.1 ≤ L ∧
        (z.1+z.2 = 2*t ∨ z.1+z.2 = 4*t ∨ z.1+z.2 = 6*t) := by
    rcases mem_union.mp hz with hz | hz
    · rcases mem_union.mp hz with hz | hz
      · obtain ⟨hlo, hhi, hz⟩ := spec _ _ _ hz
        dsimp [L] at *
        omega
      · obtain ⟨hlo, hhi, hz⟩ := spec _ _ _ hz
        dsimp [L] at *
        omega
    · obtain ⟨hlo, hhi, hz⟩ := spec _ _ _ hz
      dsimp [L] at *
      omega
  have disj12 : Disjoint B1 B2 := Finset.disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨hl1, hh1, he1⟩ := spec _ _ _ h1
    obtain ⟨hl2, hh2, he2⟩ := spec _ _ _ h2
    omega
  have disj3 : Disjoint (B1 ∪ B2) B3 := Finset.disjoint_left.mpr fun z h12 h3 => by
    obtain ⟨hl3, hh3, he3⟩ := spec _ _ _ h3
    rcases mem_union.mp h12 with h1 | h2
    · obtain ⟨hl1, hh1, he1⟩ := spec _ _ _ h1
      omega
    · obtain ⟨hl2, hh2, he2⟩ := spec _ _ _ h2
      omega
  have hcard (s lo hi : ℕ) : (B s lo hi).card = hi+1-lo := by
    dsimp [B]
    rw [Finset.card_image_of_injective _ (fun u v e => congrArg Prod.fst e), Nat.card_Icc]
  have hmass : n-4*t ≤ ((B1 ∪ B2) ∪ B3).card := by
    rw [card_union_of_disjoint disj3, card_union_of_disjoint disj12]
    dsimp only [B1, B2, B3]
    simp only [hcard]
    dsimp [L]
    omega
  let idx (v : ℕ) := Nat.count (fun x : ℕ => 0 < x ∧ ¬ x.Prime) (2*v) + 1
  have hidx (v : ℕ) (hv : 2 ≤ v) (hvL : v ≤ L) :
      idx v ∈ Icc 1 n ∧ c (idx v) = 2*v := by
    obtain ⟨hl, hu, he⟩ := index_even n v hn16 hv (by dsimp [L] at hvL; omega)
    exact ⟨mem_Icc.mpr ⟨hl, hu⟩, he⟩
  have hinj : Set.InjOn idx {v | 2 ≤ v ∧ v ≤ L} := by
    intro v hv w hw he
    have hv' := (hidx v hv.1 hv.2).2
    have hw' := (hidx w hw.1 hw.2).2
    rw [he, hw'] at hv'
    omega
  apply hmass.trans
  apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => (idx z.1, idx z.2))
  · intro z hz
    obtain ⟨hv2, hvlt, hvL, hs⟩ := pack hz
    obtain ⟨hj,hjval⟩ := hidx z.1 (by omega) hvL
    obtain ⟨hi,hival⟩ := hidx z.2 hv2 (by omega)
    have hlt := Nat.count_strict_mono (p := fun x : ℕ => 0 < x ∧ ¬ x.Prime) (even_nonprime z.2 hv2) (by omega : 2*z.2 < 2*z.1)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hj, hi⟩, ?_⟩
    change idx z.2 < idx z.1 ∧ 4*t ∣ c (idx z.2) + c (idx z.1)
    refine ⟨Nat.add_lt_add_right hlt 1, ?_⟩
    rw [hival, hjval]
    rcases hs with hs | hs | hs
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨3, by omega⟩
  · intro u hu v hv he
    obtain ⟨hu2, hul, huL, _⟩ := pack hu
    obtain ⟨hv2, hvl, hvL, _⟩ := pack hv
    exact Prod.ext
      (hinj (show 2 ≤ u.1 ∧ u.1 ≤ L from ⟨by omega, huL⟩)
        (show 2 ≤ v.1 ∧ v.1 ≤ L from ⟨by omega, hvL⟩) (congrArg Prod.fst he))
      (hinj (show 2 ≤ u.2 ∧ u.2 ≤ L from ⟨hu2, by omega⟩)
        (show 2 ≤ v.2 ∧ v.2 ≤ L from ⟨hv2, by omega⟩) (congrArg Prod.snd he))

/-- The pair count at moduli four and eight. -/
def H1 : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 2 ≤ r → r ≤ 3 → r < n →
    (∑ j ∈ range n, j / 2 ^ r) ≤
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if 2 ^ r ∣ c i + c j then 1 else 0

/-- The pair count beyond two full blocks at larger powers of two. -/
def H2 : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 4 ≤ r → r < n → 2 * 2 ^ r < n →
    (∑ j ∈ range n, j / 2 ^ r) ≤
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if 2 ^ r ∣ c i + c j then 1 else 0

theorem main : H1 → H2 → OMA.R_oeis_a203529_R1.H1 := by
  intro h1 h2 n r hn hr hrn
  by_cases hsmall : r ≤ 3
  · exact h1 n r hn hr hsmall hrn
  by_cases hlarge : 2 * 2 ^ r < n
  · exact h2 n r hn (by omega) hrn hlarge
  let t : ℕ := 2 ^ (r-2)
  have ht : 4 ≤ t := by
    change (2 : ℕ)^2 ≤ 2 ^ (r-2)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2 ^ r = 4*t := by
    conv_lhs => rw [show r = 2 + (r-2) by omega, pow_add]
    rfl
  rw [he]
  apply window_bound t n ht
  rw [he] at hlarge
  omega

end OMA.R_oeis_a203529_R1_H1_R1
