import OMAReductions.R_oeis_a401670_R1

/-! A direct free-square block construction for the first limit in A401670. -/

namespace KingDimer

open OMA.S_oeis_a401670 Filter
open scoped Topology

abbrev Matching (n : ℕ) := {mate : Cell n → Cell n // Function.Involutive mate ∧
  ∀ u, mate u ≠ u ∧ Near false n (mate u).1 u.1 ∧ Near false n (mate u).2 u.2}

def flip (n : ℕ) (i : Fin (2*n)) : Fin (2*n) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split <;> omega⟩

@[simp] lemma flip_flip (n : ℕ) (i : Fin (2*n)) : flip n (flip n i) = i := by
  apply Fin.ext
  simp only [flip]
  split_ifs <;> omega

lemma flip_ne (n : ℕ) (i : Fin (2*n)) : flip n i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [flip] at h'
  split_ifs at h' <;> omega

lemma flip_dist (n : ℕ) (i : Fin (2*n)) : Nat.dist (flip n i).val i.val ≤ 1 := by
  simp only [flip, Nat.dist]
  split_ifs <;> omega

abbrev Axis (n k : ℕ) := (Fin (n/k) × Fin (2*k)) ⊕ Fin (2*(n%k))

def axis (n k : ℕ) : Axis n k ≃ Fin (2*n) :=
  ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by have h := Nat.mod_add_div n k; nlinarith))

lemma axis_left (n k : ℕ) (b : Fin (n/k)) (v : Fin (2*k)) :
    ((axis n k) (.inl (b, v))).val = v.val + (2*k)*b.val := rfl

lemma axis_right (n k : ℕ) (w : Fin (2*(n%k))) :
    ((axis n k) (.inr w)).val = (n/k)*(2*k) + w.val := rfl

abbrev Block (n k : ℕ) := Fin (n/k) × Fin (n/k)

def rawMate {n k : ℕ} (tiles : Block n k → Matching k) :
    Axis n k × Axis n k → Axis n k × Axis n k
  | (.inl (a, x), .inl (b, y)) =>
    let p := (tiles (a,b)).val (x,y)
    (.inl (a,p.1), .inl (b,p.2))
  | (.inr x, .inl (b, y)) => (.inr x, .inl (b,flip k y))
  | (.inl x, .inr y) => (.inl x, .inr (flip (n%k) y))
  | (.inr x, .inr y) => (.inr x, .inr (flip (n%k) y))

lemma raw_involutive {n k : ℕ} (tiles : Block n k → Matching k) :
    Function.Involutive (rawMate tiles) := by
  rintro ⟨⟨a,x⟩ | x, ⟨b,y⟩ | y⟩
  · have h := (tiles (a,b)).property.1 (x,y)
    simp only [rawMate, Prod.mk.eta, h]
  · simp [rawMate]
  · simp [rawMate]
  · simp [rawMate]

lemma raw_valid {n k : ℕ} (tiles : Block n k → Matching k)
    (p : Axis n k × Axis n k) :
    rawMate tiles p ≠ p ∧
    Near false n (axis n k (rawMate tiles p).1) (axis n k p.1) ∧
    Near false n (axis n k (rawMate tiles p).2) (axis n k p.2) := by
  rcases p with ⟨⟨a,x⟩ | x, ⟨b,y⟩ | y⟩
  · obtain ⟨hne, hx, hy⟩ := (tiles (a,b)).property.2 (x,y)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      simp only [rawMate, Prod.mk.injEq, Sum.inl.injEq, true_and] at h
      exact hne (Prod.ext h.1 h.2)
    · simpa [Near, rawMate, axis_left, Nat.dist_add_add_right] using hx
    · simpa [Near, rawMate, axis_left, Nat.dist_add_add_right] using hy
  · simp [rawMate, Near, axis_right, Nat.dist_add_add_left, flip_ne, flip_dist]
  · simp [rawMate, Near, axis_left, Nat.dist_add_add_right, flip_ne, flip_dist]
  · simp [rawMate, Near, axis_right, Nat.dist_add_add_left, flip_ne, flip_dist]

abbrev board (n k : ℕ) := (axis n k).prodCongr (axis n k)

def glue {n k : ℕ} (tiles : Block n k → Matching k) : Matching n :=
  ⟨fun z => board n k (rawMate tiles ((board n k).symm z)), by
    constructor
    · intro z
      simp only [Equiv.symm_apply_apply]
      rw [raw_involutive tiles, Equiv.apply_symm_apply]
    · intro z
      obtain ⟨p, rfl⟩ := (board n k).surjective z
      simp only [Equiv.symm_apply_apply]
      obtain ⟨hn, hx, hy⟩ := raw_valid tiles p
      exact ⟨fun h => hn ((board n k).injective h), hx, hy⟩⟩

lemma glue_injective (n k : ℕ) : Function.Injective (@glue n k) := by
  intro A B h
  funext b
  apply Subtype.ext
  funext p
  have h' := congrFun (congrArg Subtype.val h) (board n k (.inl (b.1,p.1), .inl (b.2,p.2)))
  change board n k (rawMate A _) = board n k (rawMate B _) at h'
  simp only [Equiv.symm_apply_apply] at h'
  have hin := (board n k).injective h'
  simp only [rawMate, Prod.mk.eta, Prod.mk.injEq, Sum.inl.injEq, true_and] at hin
  exact Prod.ext hin.1 hin.2

theorem free_pack (n k : ℕ) : tilingCount false k ^ ((n/k)^2) ≤ tilingCount false n := by
  have h := Nat.card_le_card_of_injective (@glue n k) (glue_injective n k)
  simpa [tilingCount, Matching, Block, Nat.card_fun, Nat.card_prod, Nat.card_fin, pow_two] using h

lemma free_pos (n : ℕ) : 0 < tilingCount false n := by
  let mate : Cell n → Cell n := fun p => (p.1, flip n p.2)
  have valid : ∀ p, mate p ≠ p ∧ Near false n (mate p).1 p.1 ∧ Near false n (mate p).2 p.2 := by
    rintro ⟨x,y⟩
    simp [mate, Near, flip_ne, flip_dist]
  have inv : Function.Involutive mate := by rintro ⟨x,y⟩; simp [mate]
  exact Nat.card_pos_iff.2 ⟨⟨⟨mate, inv, valid⟩⟩, inferInstance⟩

def delta {m : ℕ} (j i : Fin m) (h : Nat.dist j.val i.val ≤ 1) : Fin 3 :=
  ⟨j.val + 1 - i.val, by simp only [Nat.dist] at h; omega⟩

def encode {n : ℕ} (M : Matching n) (u : Cell n) : Fin 3 × Fin 3 :=
  (delta (M.val u).1 u.1 (by simpa [Near] using (M.property.2 u).2.1),
   delta (M.val u).2 u.2 (by simpa [Near] using (M.property.2 u).2.2))

lemma encode_injective (n : ℕ) : Function.Injective (@encode n) := by
  intro A B h
  apply Subtype.ext
  funext u
  obtain ⟨_,hA₁,hA₂⟩ := A.property.2 u
  obtain ⟨_,hB₁,hB₂⟩ := B.property.2 u
  simp [Near, Nat.dist] at hA₁ hA₂ hB₁ hB₂
  have hx := congrArg (fun p : Fin 3 × Fin 3 => p.1.val) (congrFun h u)
  have hy := congrArg (fun p : Fin 3 × Fin 3 => p.2.val) (congrFun h u)
  simp only [encode, delta] at hx hy
  apply Prod.ext <;> apply Fin.ext <;> omega

lemma free_upper (n : ℕ) : tilingCount false n ≤ 9^((2*n)^2) := by
  have h := Nat.card_le_card_of_injective (@encode n) (encode_injective n)
  simpa [tilingCount, Matching, Cell, Nat.card_fun, Nat.card_prod, Nat.card_fin, pow_two] using h

noncomputable def density (n : ℕ) : ℝ := Real.log (tilingCount false n : ℝ) / (4 * (n : ℝ)^2)

lemma density_bd (n : ℕ) : density n ≤ Real.log 9 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [density] using (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 9))
  have h := Real.log_le_log (Nat.cast_pos.mpr (free_pos n))
    (by exact_mod_cast free_upper n : (tilingCount false n : ℝ) ≤ (9:ℝ)^((2*n)^2))
  rw [Real.log_pow] at h
  push_cast at h
  unfold density
  apply (div_le_iff₀ (by positivity)).2
  exact h.trans_eq (by ring)

lemma density_pack {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    density k * (1 - (k : ℝ) / n)^2 ≤ density n := by
  have hn : 0 < n := hk.trans_le hkn
  have kr : 0 < (k : ℝ) := by exact_mod_cast hk
  have nr : 0 < (n : ℝ) := by exact_mod_cast hn
  have fr : 0 < (tilingCount false k : ℝ) := by exact_mod_cast free_pos k
  have logpos : 0 ≤ Real.log (tilingCount false k : ℝ) := Real.log_nonneg (by exact_mod_cast free_pos k)
  have h := Real.log_le_log (pow_pos fr ((n/k)^2))
    (by exact_mod_cast free_pack n k : (tilingCount false k : ℝ)^((n/k)^2) ≤ (tilingCount false n : ℝ))
  rw [Real.log_pow] at h
  push_cast at h
  have rem := Nat.mod_lt n hk
  have split := Nat.mod_add_div n k
  have small : n ≤ (n/k)*k + k := by nlinarith
  have small' : (n:ℝ) ≤ (n/k:ℕ)*k + k := by exact_mod_cast small
  have bound : ((n:ℝ) - k)^2 ≤ ((n/k:ℕ):ℝ)^2 * (k:ℝ)^2 := by
    rw [← mul_pow]
    gcongr <;> linarith [show (k:ℝ) ≤ n by exact_mod_cast hkn]
  unfold density
  calc
    _ = Real.log (tilingCount false k : ℝ) * (n-k)^2 / (4*(k:ℝ)^2*(n:ℝ)^2) := by field_simp
    _ ≤ Real.log (tilingCount false k : ℝ) * (((n/k:ℕ):ℝ)^2*(k:ℝ)^2) / (4*(k:ℝ)^2*(n:ℝ)^2) := by gcongr
    _ = ((n/k:ℕ):ℝ)^2 * Real.log (tilingCount false k : ℝ) / (4*(n:ℝ)^2) := by field_simp
    _ ≤ _ := by gcongr

noncomputable def freeEntropy : ℝ := sSup (Set.range fun j : ℕ => density (j+1))

/-- The unrestricted first limit with the original `tilingCount` and a specified limit. -/
theorem density_to_freeEntropy : Tendsto density atTop (𝓝 freeEntropy) := by
  let E := Set.range (fun j : ℕ => density (j+1))
  have hb : BddAbove E := ⟨Real.log 9, by rintro _ ⟨j,rfl⟩; exact density_bd _⟩
  have he : E.Nonempty := ⟨_, ⟨0,rfl⟩⟩
  change Tendsto density atTop (𝓝 (sSup E))
  apply tendsto_order.2
  constructor
  · intro b hlt
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (lt_csSup_iff hb he).1 hlt
    let k := j+1
    have hz := tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)
    have hs : Tendsto (fun n : ℕ => density k * (1 - (k:ℝ)/n)^2)
        atTop (𝓝 (density k)) := by
      simpa using ((tendsto_const_nhds (x := density k)).mul (((tendsto_const_nhds (x := (1:ℝ))).sub hz).pow 2))
    filter_upwards [(tendsto_order.1 hs).1 b hj, eventually_ge_atTop k] with n h₁ h₂
    exact lt_of_lt_of_le h₁ (density_pack (Nat.succ_pos _) h₂)
  · intro b hb'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact lt_of_le_of_lt (le_csSup hb ⟨j,rfl⟩) hb'

theorem free_entropy_exists : ∃ s : ℝ,
    Tendsto (fun n : ℕ => Real.log (tilingCount false n : ℝ) / (4 * (n : ℝ)^2)) atTop (𝓝 s) :=
  ⟨freeEntropy, density_to_freeEntropy⟩


end KingDimer

theorem OMA.solution : OMA.R_oeis_a401670_R1.H1 := KingDimer.free_entropy_exists
