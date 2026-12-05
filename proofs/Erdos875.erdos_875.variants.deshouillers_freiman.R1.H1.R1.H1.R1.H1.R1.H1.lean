import OMAReductions.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step H1 of reduction Erdos875.erdos_875.variants.deshouillers_freiman.R1.H1.R1.H1.R1.H1.R1 (Erdos Problem 875): the first absorber.
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Claim: a large admissible set A has a subset C with |A| / (4 * 10^6) elements whose sums of
-- 2 (|C| / 10^6) distinct elements contain a progression with |C|^2 / 10^8 terms.
-- Proof: Propositions 1, 2, 3.2, 3.3 and 4 of Deshouillers and Freiman (Israel J. Math. 92, 1995)
-- and the 3k-4 theorem of Freiman (elementary induction). The lemmas in the namespaces OMA.DF.* and
-- OMA.Freiman3k4 were written by helper agents of the same team.

namespace OMA.DF.Prop2

open Finset

/-- Packing: disjoint sets of (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard at with)) most `t` summands lie in `[1, t N]`. -/
lemma packing {A : Finset ℕ} {N : ℕ} (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (I : Finset ℕ) (t : ℕ) (hI : ∀ s ∈ I, 1 ≤ s ∧ s ≤ t) :
    ∑ s ∈ I, ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s A))).card ≤ t * N := by
  have hS_sub : ∀ r ∈ I, (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard r A)) ⊆ Finset.Icc 1 (t * N) := by
    intro r hr s hs
    have hr' := hI r hr
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_powersetCard] at hT
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hTne
    have h1 : 1 ≤ ∑ x ∈ T, x := by
      have hx1 : 1 ≤ x₀ := (hsub (Finset.mem_coe.mpr (hT.1 hx₀))).1
      exact le_trans hx1 (Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx₀)
    have h2 : ∑ x ∈ T, x ≤ t * N := calc
      ∑ x ∈ T, x ≤ ∑ _x ∈ T, N :=
        Finset.sum_le_sum fun x hx => (hsub (Finset.mem_coe.mpr (hT.1 hx))).2
      _ = T.card * N := by simp
      _ = r * N := by rw [hT.2]
      _ ≤ t * N := Nat.mul_le_mul_right N hr'.2
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hdisj : (I : Set ℕ).PairwiseDisjoint (fun r => (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard r A))) := by
    intro r hr s hs hrs
    have hr' := hI r hr
    have hs' := hI s hs
    refine Finset.disjoint_left.mpr fun x hxr hxs => ?_
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hxr
    obtain ⟨T₂, hT₂, hsum⟩ := Finset.mem_image.mp hxs
    rw [Finset.mem_powersetCard] at hT₁ hT₂
    exact hadm T₁ T₂ hT₁.1 hT₂.1 (by omega) (by omega) (by rw [hT₁.2, hT₂.2]; exact hrs)
      hsum.symm
  rw [← Finset.card_biUnion hdisj]
  calc (I.biUnion (fun r => (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard r A)))).card
    _ ≤ (Finset.Icc 1 (t * N)).card := Finset.card_le_card (Finset.biUnion_subset.mpr hS_sub)
    _ = t * N := by simp

/-- Closed form of `∑_{s ≤ t} s (K - s)` over the integers. -/
lemma sum_range_quad (K : ℤ) (t : ℕ) :
    6 * ∑ s ∈ Finset.range (t + 1), ((s : ℤ) * (K - s)) =
      3 * K * t * (t + 1) - t * (t + 1) * (2 * t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The sum of `s (20 q - s)` over `2 q + 2 ≤ s ≤ 15 q`. -/
lemma sum_Ico_quad (q : ℕ) (hq : 1 ≤ q) :
    6 * ∑ s ∈ Finset.Ico (2 * q + 2) (15 * q + 1), ((s : ℤ) * (20 * (q : ℤ) - s)) =
      6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6 := by
  rw [Finset.sum_Ico_eq_sub _ (by omega : 2 * q + 2 ≤ 15 * q + 1), mul_sub,
    sum_range_quad, sum_range_quad]
  push_cast
  ring

/-- **Proposition 1 of Deshouillers-Freiman 1995**, explicit threshold `N ≥ 10^8`.
Let `A ⊆ [1, N]` be admissible with `|A| ≥ 1.96 √N`. Then there is `s` with
`|A| / 10 ≤ s ≤ 3 |A| / 4` and `|s^A| < 1.44 s (|A| - s)`. -/
theorem prop1_explicit {N : ℕ} (hN : 10 ^ 8 ≤ N) {A : Finset ℕ}
    (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hcard : 9604 * N ≤ 2500 * A.card ^ 2) :
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      100 * ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 144 * (s * (A.card - s)) := by
  by_contra hcon
  have hall : ∀ s : ℕ, A.card ≤ 10 * s → 4 * s ≤ 3 * A.card →
      144 * (s * (A.card - s)) ≤ 100 * ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s A))).card := by
    intro s h1 h2
    by_contra h3
    exact hcon ⟨s, h1, h2, not_le.mp h3⟩
  obtain ⟨k, hk⟩ : ∃ k, A.card = k := ⟨_, rfl⟩
  rw [hk] at hall hcard
  obtain ⟨q, hq⟩ : ∃ q, k / 20 = q := ⟨_, rfl⟩
  have hk1 : 20 * q ≤ k := by omega
  have hk2 : k ≤ 20 * q + 19 := by omega
  have hklarge : 14020 ≤ k := by
    by_contra hlt
    have hlt' : k ≤ 14019 := by omega
    have : k ^ 2 ≤ 14019 ^ 2 := Nat.pow_le_pow_left hlt' 2
    omega
  have hq700 : 700 ≤ q := by omega
  have hpack := packing hsub hadm (Finset.Ico (2 * q + 2) (15 * q + 1)) (15 * q) (by
    intro s hs
    rw [Finset.mem_Ico] at hs
    omega)
  have hterm : ∀ s ∈ Finset.Ico (2 * q + 2) (15 * q + 1),
      144 * (s * (20 * q - s)) ≤ 100 * ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s A))).card := by
    intro s hs
    rw [Finset.mem_Ico] at hs
    refine le_trans ?_ (hall s (by omega) (by omega))
    exact Nat.mul_le_mul_left 144 (Nat.mul_le_mul_left s (by omega))
  have hsum : 144 * ∑ s ∈ Finset.Ico (2 * q + 2) (15 * q + 1), (s * (20 * q - s)) ≤
      100 * (15 * q * N) := by
    calc 144 * ∑ s ∈ Finset.Ico (2 * q + 2) (15 * q + 1), (s * (20 * q - s))
        = ∑ s ∈ Finset.Ico (2 * q + 2) (15 * q + 1), 144 * (s * (20 * q - s)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ s ∈ Finset.Ico (2 * q + 2) (15 * q + 1), 100 * ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s A))).card :=
          Finset.sum_le_sum hterm
      _ = 100 * ∑ s ∈ Finset.Ico (2 * q + 2) (15 * q + 1), ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s A))).card :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 100 * (15 * q * N) := Nat.mul_le_mul_left 100 hpack
  have hcast : ((∑ s ∈ Finset.Ico (2 * q + 2) (15 * q + 1), (s * (20 * q - s)) : ℕ) : ℤ) =
      ∑ s ∈ Finset.Ico (2 * q + 2) (15 * q + 1), ((s : ℤ) * (20 * (q : ℤ) - s)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hquad := sum_Ico_quad q (by omega)
  have hsumZ : (144 : ℤ) * ∑ s ∈ Finset.Ico (2 * q + 2) (15 * q + 1),
      ((s : ℤ) * (20 * (q : ℤ) - s)) ≤ 100 * (15 * q * N) := by
    rw [← hcast]
    exact_mod_cast hsum
  have hcardZ : (9604 : ℤ) * N ≤ 2500 * (k : ℤ) ^ 2 := by exact_mod_cast hcard
  have hk2Z : (k : ℤ) ≤ 20 * q + 19 := by exact_mod_cast hk2
  have hqZ : (700 : ℤ) ≤ q := by exact_mod_cast hq700
  have hNZ : (0 : ℤ) ≤ N := Int.natCast_nonneg N
  have hkZ : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have h1 : (144 : ℤ) * (6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6) ≤
      9000 * q * N := by
    rw [← hquad]
    linarith
  have hksq : (k : ℤ) ^ 2 ≤ (20 * (q : ℤ) + 19) ^ 2 := by nlinarith
  have h2 : (9604 : ℤ) * (9000 * q * N) ≤ 9000 * q * (2500 * (20 * (q : ℤ) + 19) ^ 2) := by
    have hq0 : (0 : ℤ) ≤ 9000 * q := by linarith
    have : (9604 : ℤ) * N ≤ 2500 * (20 * (q : ℤ) + 19) ^ 2 := by linarith
    nlinarith
  have h3 : (9604 : ℤ) * (144 * (6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6)) ≤
      9000 * q * (2500 * (20 * (q : ℤ) + 19) ^ 2) := by linarith
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by positivity
  have hq3 : 700 * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := by nlinarith
  nlinarith

lemma sums_mono {C C' : Finset ℕ} (h : C ⊆ C') (s : ℕ) : (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s C)) ⊆ (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s C')) :=
  Finset.image_subset_image (Finset.powersetCard_mono h)

/-- Every finite set of natural numbers is the image of an initial segment under a strictly
increasing function. -/
lemma exists_enum (A : Finset ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ A = (Finset.range A.card).image f := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a A hmax ih =>
    obtain ⟨f, hf, hA⟩ := ih
    have ha : a ∉ A := fun h => (hmax a h).false
    have hfA : ∀ i, i < A.card → f i < a := by
      intro i hi
      apply hmax
      rw [hA]
      exact Finset.mem_image_of_mem f (Finset.mem_range.mpr hi)
    refine ⟨fun i => if i < A.card then f i else a + (i - A.card), ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with h1 h2 h2
      · exact hf hij
      · have := hfA i h1
        omega
      · omega
      · omega
    · rw [Finset.card_insert_of_notMem ha, Finset.range_add_one, Finset.image_insert]
      have e1 : (if A.card < A.card then f A.card else a + (A.card - A.card)) = a := by simp
      have e2 : (Finset.range A.card).image
          (fun i => if i < A.card then f i else a + (i - A.card)) =
          (Finset.range A.card).image f := by
        refine Finset.image_congr fun i hi => ?_
        have hi' : i < A.card := Finset.mem_range.mp hi
        simp [hi']
      rw [e1, e2, ← hA]

lemma bottom_le {f : ℕ → ℕ} (hf : Monotone f) : ∀ (s : ℕ) (U : Finset ℕ) (i : ℕ),
    U.card = s → (∀ u ∈ U, i ≤ u) → ∑ j ∈ Finset.range s, f (i + j) ≤ ∑ u ∈ U, f u := by
  intro s
  induction s with
  | zero => intro U i _ _; simp
  | succ s ih =>
    intro U i hU hlow
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hmem := Finset.max'_mem U hne
    have hsub : U ⊆ Finset.Icc i (U.max' hne) := fun u hu =>
      Finset.mem_Icc.mpr ⟨hlow u hu, Finset.le_max' U u hu⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, hU] at hc
    have h1 : f (i + s) ≤ f (U.max' hne) := hf (by omega)
    have h2 := ih (U.erase (U.max' hne)) i (by rw [Finset.card_erase_of_mem hmem, hU]; rfl)
      (fun u hu => hlow u (Finset.mem_of_mem_erase hu))
    rw [Finset.sum_range_succ, ← Finset.add_sum_erase U f hmem]
    omega

lemma top_ge {f : ℕ → ℕ} (hf : Monotone f) : ∀ (s : ℕ) (U : Finset ℕ) (e : ℕ),
    U.card = s → (∀ u ∈ U, u < e) → ∑ u ∈ U, f u ≤ ∑ j ∈ Finset.range s, f (e - s + j) := by
  intro s
  induction s with
  | zero => intro U e hU _; simp [Finset.card_eq_zero.mp hU]
  | succ s ih =>
    intro U e hU hup
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hmem := Finset.min'_mem U hne
    have hsub : U ⊆ Finset.Ico (U.min' hne) e := fun u hu =>
      Finset.mem_Ico.mpr ⟨Finset.min'_le U u hu, hup u hu⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico, hU] at hc
    have h1 : f (U.min' hne) ≤ f (e - (s + 1) + 0) := hf (by omega)
    have h2 := ih (U.erase (U.min' hne)) e (by rw [Finset.card_erase_of_mem hmem, hU]; rfl)
      (fun u hu => hup u (Finset.mem_of_mem_erase hu))
    have h3 : ∑ j ∈ Finset.range s, f (e - (s + 1) + (j + 1)) =
        ∑ j ∈ Finset.range s, f (e - s + j) :=
      Finset.sum_congr rfl fun j _ => by
        have : e - (s + 1) + (j + 1) = e - s + j := by omega
        rw [this]
    rw [Finset.sum_range_succ', h3, ← Finset.add_sum_erase U f hmem]
    omega

/-- Sums of `s` elements of a block lie between the bottom sum and the top sum. -/
lemma sums_blk_bounds {f : ℕ → ℕ} (hf : StrictMono f) {i m s x : ℕ}
    (hx : x ∈ (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s ((Finset.image f (Finset.Ico i (i + m))))))) :
    ∑ j ∈ Finset.range s, f (i + j) ≤ x ∧ x ≤ ∑ j ∈ Finset.range s, f (i + m - s + j) := by
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨U, hU, rfl⟩ := Finset.subset_image_iff.mp hT.1
  have hcard : U.card = s := by
    rw [← hT.2, Finset.card_image_of_injective U hf.injective]
  rw [Finset.sum_image (fun _ _ _ _ h => hf.injective h)]
  exact ⟨bottom_le hf.monotone s U i hcard (fun u hu => (Finset.mem_Ico.mp (hU hu)).1),
    top_ge hf.monotone s U (i + m) hcard (fun u hu => (Finset.mem_Ico.mp (hU hu)).2)⟩

lemma shift_le {f : ℕ → ℕ} (hf : Monotone f) {a b : ℕ} (h : a ≤ b) (s : ℕ) :
    ∑ j ∈ Finset.range s, f (a + j) ≤ ∑ j ∈ Finset.range s, f (b + j) :=
  Finset.sum_le_sum fun j _ => hf (by omega)

lemma shift_lt {f : ℕ → ℕ} (hf : StrictMono f) {a b : ℕ} (h : a < b) {s : ℕ} (hs : 0 < s) :
    ∑ j ∈ Finset.range s, f (a + j) < ∑ j ∈ Finset.range s, f (b + j) :=
  Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
    fun j _ => hf (by omega)

/-- The complement map: for `|C| = s + t`, `|t^C| ≤ |s^C|`. -/
lemma compl_card (C : Finset ℕ) (s t : ℕ) (h : C.card = s + t) :
    ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard t C))).card ≤ ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s C))).card := by
  have hsub : (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard t C)) ⊆ ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s C))).image (fun x => (∑ c ∈ C, c) - x) := by
    intro y hy
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_powersetCard] at hT
    refine Finset.mem_image.mpr ⟨∑ x ∈ C \ T, x, Finset.mem_image.mpr ⟨C \ T, ?_, rfl⟩, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hT.1, h, hT.2]
      omega
    · have := Finset.sum_sdiff (f := fun x => x) hT.1
      omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma exists_small (n : ℕ) (g : ℕ → ℕ) (X : ℕ) (hn : 0 < n)
    (h : ∑ l ∈ Finset.range n, g l ≤ X) : ∃ l, l < n ∧ n * g l ≤ X := by
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image (Finset.range n) g
    (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨l, Finset.mem_range.mp hl, le_trans ?_ h⟩
  calc n * g l = ∑ _l' ∈ Finset.range n, g l := by simp
    _ ≤ ∑ l' ∈ Finset.range n, g l' := Finset.sum_le_sum hmin

/-- The sets `s^C_l` for the blocks `C_l = {a_(4l+1), ..., a_(4l+s+4)}` are almost disjoint. -/
lemma almost_disjoint_count {f : ℕ → ℕ} (hf : StrictMono f) (s n k : ℕ)
    (hk : 4 * n + s ≤ k) :
    ∑ l ∈ Finset.range n, ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s ((Finset.image f (Finset.Ico (4 * l) ((4 * l) + (s + 4)))))))).card ≤
      ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s ((Finset.image f (Finset.Ico 0 (0 + k))))))).card + n := by
  set D : ℕ → Finset ℕ := fun l => ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s ((Finset.image f (Finset.Ico (4 * l) ((4 * l) + (s + 4)))))))).erase
    (∑ j ∈ Finset.range s, f (4 * l + (s + 4) - s + j)) with hD
  have key : ∀ l l', l < l' → Disjoint (D l) (D l') := by
    intro l l' hll
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    rw [hD] at hx hx'
    dsimp only at hx hx'
    have h1 := (sums_blk_bounds hf (Finset.mem_of_mem_erase hx)).2
    have h1' := Finset.ne_of_mem_erase hx
    have h2 := (sums_blk_bounds hf (Finset.mem_of_mem_erase hx')).1
    have h3 := shift_le hf.monotone (by omega : 4 * l + (s + 4) - s ≤ 4 * l') s
    omega
  have hdisj : ((Finset.range n : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
    intro l _ l' _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key l l' h
    · exact (key l' l h).symm
  have hsub : (Finset.range n).biUnion D ⊆ (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s ((Finset.image f (Finset.Ico 0 (0 + k)))))) := by
    refine Finset.biUnion_subset.mpr fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    refine (Finset.erase_subset _ _).trans (sums_mono ?_ s)
    refine Finset.image_subset_image (Finset.Ico_subset_Ico (Nat.zero_le _) (by omega))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  calc ∑ l ∈ Finset.range n, ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s ((Finset.image f (Finset.Ico (4 * l) ((4 * l) + (s + 4)))))))).card
      ≤ ∑ l ∈ Finset.range n, ((D l).card + 1) :=
        Finset.sum_le_sum fun l _ => by
          have := Finset.pred_card_le_card_erase (s := (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s ((Finset.image f (Finset.Ico (4 * l) ((4 * l) + (s + 4))))))))
            (a := ∑ j ∈ Finset.range s, f (4 * l + (s + 4) - s + j))
          rw [hD]
          dsimp only
          omega
    _ = ∑ l ∈ Finset.range n, (D l).card + n := by
        rw [Finset.sum_add_distrib]
        simp
    _ ≤ ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s ((Finset.image f (Finset.Ico 0 (0 + k))))))).card + n := Nat.add_le_add_right hcard n

/-- The sets `4^B_m` for consecutive blocks `B_m` of `L ≥ 4` elements are disjoint. -/
lemma disjoint_count {f : ℕ → ℕ} (hf : StrictMono f) (i L M : ℕ) (hL : 4 ≤ L) :
    ∑ m ∈ Finset.range M, ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico (i + m * L) ((i + m * L) + L))))))).card ≤
      ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico i (i + (M * L)))))))).card := by
  have key : ∀ m m', m < m' → Disjoint ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico (i + m * L) ((i + m * L) + L)))))))
      ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico (i + m' * L) ((i + m' * L) + L))))))) := by
    intro m m' hmm
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have h1 := (sums_blk_bounds hf hx).2
    have h2 := (sums_blk_bounds hf hx').1
    have h4 : (m + 1) * L ≤ m' * L := Nat.mul_le_mul_right L hmm
    rw [Nat.succ_mul] at h4
    have h3 := shift_lt hf (by omega : i + m * L + L - 4 < i + m' * L) (by omega : 0 < 4)
    omega
  have hdisj : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m => (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico (i + m * L) ((i + m * L) + L))))))) := by
    intro m _ m' _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key m m' h
    · exact (key m' m h).symm
  have hsub : (Finset.range M).biUnion (fun m => (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico (i + m * L) ((i + m * L) + L))))))) ⊆
      (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico i (i + (M * L))))))) := by
    refine Finset.biUnion_subset.mpr fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    have h4 : (m + 1) * L ≤ M * L := Nat.mul_le_mul_right L hm'
    rw [Nat.succ_mul] at h4
    refine sums_mono ?_ 4
    exact Finset.image_subset_image (Finset.Ico_subset_Ico (by omega) (by omega))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  exact hcard

/-- **Proposition 2 of Deshouillers-Freiman 1995, core form** (no admissibility needed):
if `|A| ≥ 8000` and some `s` with `|A| / 10 ≤ s ≤ 3 |A| / 4` has `|s^A| < 1.44 s (|A| - s)`,
then for every `1 ≤ L ≤ |A| / 2000` there is `B ⊆ A` with `|B| = L` and `|4^B| < 5.8 L`. -/
theorem prop2_core (A : Finset ℕ) (s L : ℕ) (hk : 8000 ≤ A.card) (h1 : A.card ≤ 10 * s)
    (h2 : 4 * s ≤ 3 * A.card)
    (h3 : 100 * ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card <
      144 * (s * (A.card - s)))
    (hL1 : 1 ≤ L) (hL : 2000 * L ≤ A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = L ∧
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card < 58 * L := by
  by_cases hL4 : L < 4
  · obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (by omega : L ≤ A.card)
    refine ⟨B, hB, hBc, ?_⟩
    have : B.powersetCard 4 = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    rw [this]
    simp
    omega
  obtain ⟨f, hf, hA⟩ := exists_enum A
  obtain ⟨k, hkdef⟩ : ∃ k, A.card = k := ⟨_, rfl⟩
  rw [hkdef] at hk h1 h2 h3 hL hA
  have hA' : A = (Finset.image f (Finset.Ico 0 (0 + k))) := by
    rw [hA, Finset.range_eq_Ico]
    rw [Nat.zero_add]
  obtain ⟨n, hn⟩ : ∃ n, (k - s) / 4 = n := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, (s + 4) / L = M := ⟨_, rfl⟩
  have hn1 : 4 * n ≤ k - s := by omega
  have hn2 : k - s ≤ 4 * n + 3 := by omega
  have hn3 : 499 ≤ n := by omega
  have hML : M * L ≤ s + 4 := by
    rw [← hM]
    exact Nat.div_mul_le_self _ _
  have hML2 : s + 4 < M * L + L := by
    rw [← hM]
    have := Nat.div_add_mod (s + 4) L
    have hmod := Nat.mod_lt (s + 4) (by omega : 0 < L)
    have e : (s + 4) / L * L = L * ((s + 4) / L) := Nat.mul_comm _ _
    omega
  have hM1 : 0 < M := by
    rw [← hM]
    exact Nat.div_pos (by omega) (by omega)
  -- first stage
  have hcount := almost_disjoint_count hf s n k (by omega)
  have hcompl : ∑ l ∈ Finset.range n, ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico (4 * l) ((4 * l) + (s + 4)))))))).card ≤
      ∑ l ∈ Finset.range n, ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s ((Finset.image f (Finset.Ico (4 * l) ((4 * l) + (s + 4)))))))).card := by
    refine Finset.sum_le_sum fun l _ => compl_card _ s 4 ?_
    rw [Finset.card_image_of_injective _ hf.injective, Nat.card_Ico]
    omega
  obtain ⟨l, hl, hlc⟩ := exists_small n _ _ (by omega) (hcompl.trans hcount)
  -- second stage
  have hcount2 := disjoint_count hf (4 * l) L M (by omega)
  have hsub2 : (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico (4 * l) ((4 * l) + (M * L))))))) ⊆ (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico (4 * l) ((4 * l) + (s + 4))))))) :=
    sums_mono (Finset.image_subset_image (Finset.Ico_subset_Ico (le_refl _) (by omega))) 4
  obtain ⟨m, hm, hmc⟩ := exists_small M _ _ hM1
    (hcount2.trans (Finset.card_le_card hsub2))
  have h4 : (m + 1) * L ≤ M * L := Nat.mul_le_mul_right L hm
  rw [Nat.succ_mul] at h4
  refine ⟨(Finset.image f (Finset.Ico (4 * l + m * L) ((4 * l + m * L) + L))), ?_, ?_, ?_⟩
  · rw [hA']
    exact Finset.image_subset_image (Finset.Ico_subset_Ico (Nat.zero_le _) (by omega))
  · rw [Finset.card_image_of_injective _ hf.injective, Nat.card_Ico]
    omega
  · rw [← hA'] at hlc
    obtain ⟨X, hX⟩ : ∃ X, ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s A))).card = X := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico (4 * l) ((4 * l) + (s + 4)))))))).card = c := ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c', ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 ((Finset.image f (Finset.Ico (4 * l + m * L) ((4 * l + m * L) + L))))))).card = c' := ⟨_, rfl⟩
    change 100 * ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard s A))).card < _ at h3
    rw [hX] at h3 hlc
    rw [hc] at hlc hmc
    rw [hc'] at hmc ⊢
    by_contra hcon
    have hcon' : 58 * L ≤ 10 * c' := by omega
    have ha : M * (58 * L) ≤ M * (10 * c') := Nat.mul_le_mul_left M hcon'
    have hb : 58 * (M * L) ≤ 10 * c := by nlinarith
    have hb2 : 5771 * s + 29000 ≤ 1000 * c := by omega
    have hsD : s * (k - s) ≤ s * (4 * n + 3) := Nat.mul_le_mul_left s hn2
    have hd : n * (5771 * s + 29000) ≤ n * (1000 * c) := Nat.mul_le_mul_left n hb2
    have he : 499 * s ≤ n * s := Nat.mul_le_mul_right s hn3
    nlinarith

/-- **Proposition 2 of Deshouillers-Freiman 1995**, explicit threshold `N ≥ 10^8`. -/
theorem prop2_explicit {N : ℕ} (hN : 10 ^ 8 ≤ N) {A : Finset ℕ}
    (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hcard : 9604 * N ≤ 2500 * A.card ^ 2) {L : ℕ} (hL1 : 1 ≤ L) (hL : 2000 * L ≤ A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = L ∧
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card < 58 * L := by
  obtain ⟨s, h1, h2, h3⟩ := prop1_explicit hN hsub hadm hcard
  have hk : 8000 ≤ A.card := by
    by_contra hlt
    have hlt' : A.card ≤ 7999 := by omega
    have : A.card ^ 2 ≤ 7999 ^ 2 := Nat.pow_le_pow_left hlt' 2
    omega
  exact prop2_core A s L hk h1 h2 h3 hL1 hL

/-- **Proposition 2 of Deshouillers-Freiman 1995** (interface statement of the project plan). -/
theorem prop2 : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    (∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card → T₁.card ≠ T₂.card →
      ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x) →
    9604 * N ≤ 2500 * A.card ^ 2 →
    ∀ L : ℕ, 1 ≤ L → 2000 * L ≤ A.card →
      ∃ B : Finset ℕ, B ⊆ A ∧ B.card = L ∧
        10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card < 58 * L :=
  ⟨10 ^ 8, fun _ hN _ hsub hadm hcard _ hL1 hL => prop2_explicit hN hsub hadm hcard hL1 hL⟩

end OMA.DF.Prop2

namespace OMA.Freiman3k4

open Finset
open scoped Pointwise

/-- Pigeonhole: a set `B` inside the interval `[lo, hi]` with more than half of the points
contains two elements with sum `lo + hi`. -/
lemma pigeon (B : Finset ℤ) (lo hi : ℤ) (hle : lo ≤ hi) (hB : ∀ x ∈ B, lo ≤ x ∧ x ≤ hi)
    (hcard : hi - lo + 1 < 2 * (B.card : ℤ)) : lo + hi ∈ B + B := by
  classical
  have h1 : B ⊆ Icc lo hi := fun x hx => mem_Icc.2 (hB x hx)
  have h2 : B.image (fun x => lo + hi - x) ⊆ Icc lo hi := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have := hB x hx
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have h3 : (B.image (fun x => lo + hi - x)).card = B.card :=
    card_image_of_injective _ (fun x y h => by
      have h' : lo + hi - x = lo + hi - y := h
      omega)
  have h4 : (Icc lo hi).card < B.card + (B.image (fun x => lo + hi - x)).card := by
    have hI := Int.card_Icc lo hi
    omega
  obtain ⟨z, hz⟩ := inter_nonempty_of_card_lt_card_add_card h1 h2 h4
  obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
  obtain ⟨x, hx, hxz⟩ := mem_image.1 hz2
  exact mem_add.2 ⟨z, hz1, x, hx, by omega⟩

/-- The count of the elements `≤ s` is one more than the count of the elements `≤ u`
when `s` is the successor of `u`. -/
lemma count_succ (A : Finset ℤ) (u s : ℤ) (hs : s ∈ A) (hus : u < s)
    (hgap : ∀ t ∈ A, t ≤ u ∨ s ≤ t) :
    (A.filter (fun a => a ≤ s)).card = (A.filter (fun a => a ≤ u)).card + 1 := by
  have h : A.filter (fun a => a ≤ s) = insert s (A.filter (fun a => a ≤ u)) := by
    ext t
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hgap t h1 with h | h
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl (le_antisymm h2 h)
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact ⟨hs, le_rfl⟩
      · exact ⟨h1, by omega⟩
  rw [h, card_insert_of_notMem]
  simp only [mem_filter, not_and, not_le]
  intro _
  exact hus

/-- Mirror of `count_succ`. -/
lemma count_pred (A : Finset ℤ) (u s : ℤ) (hu : u ∈ A) (hus : u < s)
    (hgap : ∀ t ∈ A, t ≤ u ∨ s ≤ t) :
    (A.filter (fun a => u ≤ a)).card = (A.filter (fun a => s ≤ a)).card + 1 := by
  have h : A.filter (fun a => u ≤ a) = insert u (A.filter (fun a => s ≤ a)) := by
    ext t
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hgap t h1 with h | h
      · exact Or.inl (le_antisymm h h2)
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact ⟨hu, le_rfl⟩
      · exact ⟨h1, by omega⟩
  rw [h, card_insert_of_notMem]
  simp only [mem_filter, not_and, not_le]
  intro _
  exact hus

lemma count_ge (A : Finset ℤ) (x : ℤ) (hx : x ∈ A) :
    (A.filter (fun a => a ≤ x)).card + (A.filter (fun a => x ≤ a)).card = A.card + 1 := by
  have h1 : A.filter (fun a => x ≤ a) = insert x (A.filter (fun a => ¬ a ≤ x)) := by
    ext t
    simp only [mem_filter, mem_insert, not_le]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact ⟨hx, le_rfl⟩
      · exact ⟨h1, le_of_lt h2⟩
  have h2 : x ∉ A.filter (fun a => ¬ a ≤ x) := by simp
  rw [h1, card_insert_of_notMem h2]
  have h3 := card_filter_add_card_filter_not (s := A) (fun a => a ≤ x)
  omega

/-- Discrete intermediate value statement for the function `x - 2 * count (≤ x)` along `A`:
this function decreases by at most one at each step, thus a descent from above `v` to at most `v`
contains two adjacent integers of `A` with values `v + 1` and `v`. -/
lemma descent (A : Finset ℤ) (x x' v : ℤ) (hx : x ∈ A) (hx' : x' ∈ A)
    (h1 : v < x - 2 * ((A.filter (fun a => a ≤ x)).card : ℤ))
    (h2 : x' - 2 * ((A.filter (fun a => a ≤ x')).card : ℤ) ≤ v) (hlt : x < x') :
    ∃ u ∈ A, u + 1 ∈ A ∧ x ≤ u ∧ u + 1 ≤ x' ∧
      u - 2 * ((A.filter (fun a => a ≤ u)).card : ℤ) = v + 1 ∧
      (u + 1) - 2 * ((A.filter (fun a => a ≤ u + 1)).card : ℤ) = v := by
  classical
  have hxP : x ∈ A.filter
      (fun t => t ≤ x' ∧ v < t - 2 * ((A.filter (fun a => a ≤ t)).card : ℤ)) :=
    mem_filter.2 ⟨hx, le_of_lt hlt, h1⟩
  have hPne : (A.filter
      (fun t => t ≤ x' ∧ v < t - 2 * ((A.filter (fun a => a ≤ t)).card : ℤ))).Nonempty :=
    ⟨x, hxP⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (A.filter
      (fun t => t ≤ x' ∧ v < t - 2 * ((A.filter (fun a => a ≤ t)).card : ℤ))).max' hPne :=
    ⟨_, rfl⟩
  have huP := max'_mem _ hPne
  rw [← hu] at huP
  obtain ⟨huA, hux', huv⟩ := mem_filter.1 huP
  have hxu : x ≤ u := by rw [hu]; exact le_max' _ _ hxP
  have hune : u ≠ x' := by
    intro e
    rw [e] at huv
    omega
  have hult : u < x' := lt_of_le_of_ne hux' hune
  have hQne : (A.filter (fun t => u < t)).Nonempty := ⟨x', mem_filter.2 ⟨hx', hult⟩⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (A.filter (fun t => u < t)).min' hQne := ⟨_, rfl⟩
  have hsQ := min'_mem _ hQne
  rw [← hs] at hsQ
  obtain ⟨hsA, hus⟩ := mem_filter.1 hsQ
  have hsx' : s ≤ x' := by rw [hs]; exact min'_le _ _ (mem_filter.2 ⟨hx', hult⟩)
  have hgap : ∀ t ∈ A, t ≤ u ∨ s ≤ t := by
    intro t ht
    by_cases h : t ≤ u
    · exact Or.inl h
    · right
      rw [hs]
      exact min'_le _ _ (mem_filter.2 ⟨ht, not_le.1 h⟩)
  have hcs := count_succ A u s hsA hus hgap
  have hsnot : ¬ (v < s - 2 * ((A.filter (fun a => a ≤ s)).card : ℤ)) := by
    intro h
    have : s ≤ u := by
      rw [hu]
      exact le_max' _ _ (mem_filter.2 ⟨hsA, hsx', h⟩)
    omega
  have hs1 : s = u + 1 := by omega
  rw [hs1] at hsA hcs hsnot hsx'
  exact ⟨u, huA, hsA, hxu, hsx', by omega, by omega⟩

/-- The easy bound: if `max - min ≤ 2 |A| - 3`, then `|A + A| ≥ (max - min) + |A|`. -/
lemma easy_bound (A : Finset ℤ) (a0 M : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hmin : ∀ x ∈ A, a0 ≤ x) (hmax : ∀ x ∈ A, x ≤ M)
    (hw : M - a0 + 3 ≤ 2 * (A.card : ℤ)) :
    M - a0 + (A.card : ℤ) ≤ ((A + A).card : ℤ) := by
  classical
  have key : ∀ t, a0 ≤ t → t ≤ M → t ∉ A → a0 + t ∈ A + A ∨ t + M ∈ A + A := by
    intro t h1 h2 ht
    by_contra hcon
    push Not at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have e1 : 2 * ((A.filter (fun a => a ≤ t)).card : ℤ) ≤ t - a0 + 1 := by
      by_contra hlt
      rw [not_le] at hlt
      have := pigeon (A.filter (fun a => a ≤ t)) a0 t h1
        (fun x hx => ⟨hmin x (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩) hlt
      exact hc1 (add_subset_add (filter_subset _ _) (filter_subset _ _) this)
    have e2 : 2 * ((A.filter (fun a => ¬ a ≤ t)).card : ℤ) ≤ M - t + 1 := by
      by_contra hlt
      rw [not_le] at hlt
      have := pigeon (A.filter (fun a => ¬ a ≤ t)) t M h2
        (fun x hx => ⟨by have := (mem_filter.1 hx).2; omega, hmax x (mem_filter.1 hx).1⟩) hlt
      exact hc2 (add_subset_add (filter_subset _ _) (filter_subset _ _) this)
    have e3 := card_filter_add_card_filter_not (s := A) (fun a => a ≤ t)
    omega
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℤ, ∀ t, f t = if a0 + t ∈ A + A then a0 + t else t + M :=
    ⟨_, fun _ => rfl⟩
  have h00 : a0 + a0 ∈ A + A := add_mem_add ha0 ha0
  have hfmem : ∀ t ∈ Icc a0 M, f t ∈ A + A := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_Icc.1 ht
    by_cases h : a0 + t ∈ A + A
    · rw [hf, if_pos h]; exact h
    · rw [hf, if_neg h]
      by_cases hA : t ∈ A
      · exact absurd (add_mem_add ha0 hA) h
      · rcases key t h1 h2 hA with h' | h'
        · exact absurd h' h
        · exact h'
  have hfinj : Set.InjOn f (Icc a0 M : Finset ℤ) := by
    intro t ht t' ht' hEq
    have ht1 := mem_Icc.1 (mem_coe.1 ht)
    have ht1' := mem_Icc.1 (mem_coe.1 ht')
    by_cases h : a0 + t ∈ A + A <;> by_cases h' : a0 + t' ∈ A + A
    · rw [hf, hf, if_pos h, if_pos h'] at hEq; omega
    · rw [hf, hf, if_pos h, if_neg h'] at hEq
      have : t' ≠ a0 := fun e => h' (e ▸ h00)
      omega
    · rw [hf, hf, if_neg h, if_pos h'] at hEq
      have : t ≠ a0 := fun e => h (e ▸ h00)
      omega
    · rw [hf, hf, if_neg h, if_neg h'] at hEq; omega
  have hdisj : Disjoint ((Icc a0 M).image f) ((A.erase a0).image (fun x => x + M)) := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz1
    obtain ⟨x, hx, hxe⟩ := mem_image.1 hz2
    have ht1 := mem_Icc.1 ht
    have hxA := (mem_erase.1 hx).2
    have hxne := (mem_erase.1 hx).1
    have := hmin x hxA
    by_cases h : a0 + t ∈ A + A
    · rw [hf, if_pos h] at hxe; omega
    · rw [hf, if_neg h] at hxe
      have hxt : t = x := by omega
      exact h (hxt ▸ add_mem_add ha0 hxA)
  have hsub : (Icc a0 M).image f ∪ (A.erase a0).image (fun x => x + M) ⊆ A + A := by
    apply union_subset
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
      exact hfmem t ht
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact add_mem_add (mem_erase.1 hx).2 hM
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hfinj,
    card_image_of_injective _ (add_left_injective M), card_erase_of_mem ha0, Int.card_Icc] at hc
  have hle : a0 ≤ M := hmin M hM
  have hpos : 1 ≤ A.card := card_pos.2 ⟨a0, ha0⟩
  omega

/-- Density at the bottom: if the `t`-th element is at most `min + 2 t - 1` for all `t ≥ 1`,
then `L + L` contains the interval `[2 min, 2 min + 2 |L| - 2]`. -/
lemma dense_low (L : Finset ℤ) (a0 : ℤ) (hmin : ∀ x ∈ L, a0 ≤ x)
    (hd : ∀ x ∈ L, x ≠ a0 → x - a0 + 3 ≤ 2 * ((L.filter (fun a => a ≤ x)).card : ℤ))
    (r : ℤ) (hr0 : 0 ≤ r) (hr : r + 2 ≤ 2 * (L.card : ℤ)) : 2 * a0 + r ∈ L + L := by
  classical
  have hB : ∀ x ∈ L.filter (fun a => a ≤ a0 + r), a0 ≤ x ∧ x ≤ a0 + r :=
    fun x hx => ⟨hmin x (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  have hcard : (a0 + r) - a0 + 1 < 2 * ((L.filter (fun a => a ≤ a0 + r)).card : ℤ) := by
    by_cases hall : ∀ x ∈ L, x ≤ a0 + r
    · have h : L.filter (fun a => a ≤ a0 + r) = L := filter_true_of_mem hall
      rw [h]; omega
    · push Not at hall
      obtain ⟨x0, hx0, hx0r⟩ := hall
      have hQne : (L.filter (fun t => a0 + r < t)).Nonempty :=
        ⟨x0, mem_filter.2 ⟨hx0, hx0r⟩⟩
      obtain ⟨s, hs⟩ : ∃ s, s = (L.filter (fun t => a0 + r < t)).min' hQne := ⟨_, rfl⟩
      have hsQ := min'_mem _ hQne
      rw [← hs] at hsQ
      obtain ⟨hsL, hsr⟩ := mem_filter.1 hsQ
      have hgap : ∀ t ∈ L, t ≤ a0 + r ∨ s ≤ t := by
        intro t ht
        by_cases h : t ≤ a0 + r
        · exact Or.inl h
        · right
          rw [hs]
          exact min'_le _ _ (mem_filter.2 ⟨ht, not_le.1 h⟩)
      have hcs := count_succ L (a0 + r) s hsL hsr hgap
      have := hd s hsL (by omega)
      omega
  have h := pigeon _ a0 (a0 + r) (by omega) hB hcard
  have h2 : a0 + (a0 + r) = 2 * a0 + r := by ring
  rw [h2] at h
  exact add_subset_add (filter_subset _ _) (filter_subset _ _) h

/-- Density at the top: mirror of `dense_low`. -/
lemma dense_high (U : Finset ℤ) (M : ℤ) (hmax : ∀ x ∈ U, x ≤ M)
    (hd : ∀ x ∈ U, x ≠ M → M - x + 3 ≤ 2 * ((U.filter (fun a => x ≤ a)).card : ℤ))
    (r : ℤ) (hr0 : 0 ≤ r) (hr : r + 2 ≤ 2 * (U.card : ℤ)) : 2 * M - r ∈ U + U := by
  classical
  have hB : ∀ x ∈ U.filter (fun a => M - r ≤ a), M - r ≤ x ∧ x ≤ M :=
    fun x hx => ⟨(mem_filter.1 hx).2, hmax x (mem_filter.1 hx).1⟩
  have hcard : M - (M - r) + 1 < 2 * ((U.filter (fun a => M - r ≤ a)).card : ℤ) := by
    by_cases hall : ∀ x ∈ U, M - r ≤ x
    · have h : U.filter (fun a => M - r ≤ a) = U := filter_true_of_mem hall
      rw [h]; omega
    · push Not at hall
      obtain ⟨x0, hx0, hx0r⟩ := hall
      have hQne : (U.filter (fun t => t < M - r)).Nonempty :=
        ⟨x0, mem_filter.2 ⟨hx0, hx0r⟩⟩
      obtain ⟨s, hs⟩ : ∃ s, s = (U.filter (fun t => t < M - r)).max' hQne := ⟨_, rfl⟩
      have hsQ := max'_mem _ hQne
      rw [← hs] at hsQ
      obtain ⟨hsU, hsr⟩ := mem_filter.1 hsQ
      have hgap : ∀ t ∈ U, t ≤ s ∨ M - r ≤ t := by
        intro t ht
        by_cases h : M - r ≤ t
        · exact Or.inr h
        · left
          have hle := le_max' (U.filter (fun t => t < M - r)) t
            (mem_filter.2 ⟨ht, not_le.1 h⟩)
          rw [← hs] at hle
          exact hle
      have hcs := count_pred U s (M - r) hsU hsr hgap
      have hsM : s ≠ M := by omega
      have := hd s hsU hsM
      omega
  have h := pigeon _ (M - r) M (by omega) hB hcard
  have h2 : M - r + M = 2 * M - r := by ring
  rw [h2] at h
  exact add_subset_add (filter_subset _ _) (filter_subset _ _) h

/-- Jump lemma: if the interior elements up to `s` are dense from below and the interior elements
above `s` are dense from above, then `A + A` contains two intervals and the disjoint set
`L + U` between them, thus `|A + A| ≥ 3 |A| - 3`. -/
lemma jump (A : Finset ℤ) (a0 M s : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hmin : ∀ x ∈ A, a0 ≤ x) (hmax : ∀ x ∈ A, x ≤ M) (hs1 : a0 ≤ s) (hs2 : s < M)
    (hw : 2 * (A.card : ℤ) ≤ M - a0 + 3)
    (hlow : ∀ x ∈ A, a0 < x → x ≤ s →
      x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ))
    (hhigh : ∀ x ∈ A, s < x → x < M →
      M + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ) + 1 ≤ x + 2 * (A.card : ℤ)) :
    3 * A.card ≤ (A + A).card + 3 := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = A.filter (fun a => a ≤ s) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = A.filter (fun a => ¬ a ≤ s) := ⟨_, rfl⟩
  have hLU : L.card + U.card = A.card := by
    rw [hL, hU]; exact card_filter_add_card_filter_not _
  have ha0L : a0 ∈ L := by rw [hL]; exact mem_filter.2 ⟨ha0, hs1⟩
  have hMU : M ∈ U := by rw [hU]; exact mem_filter.2 ⟨hM, not_le.2 hs2⟩
  have hLA : L ⊆ A := by rw [hL]; exact filter_subset _ _
  have hUA : U ⊆ A := by rw [hU]; exact filter_subset _ _
  have hLs : ∀ x ∈ L, x ≤ s := fun x hx => by rw [hL] at hx; exact (mem_filter.1 hx).2
  have hUs : ∀ x ∈ U, s < x := fun x hx => by rw [hU] at hx; exact not_le.1 (mem_filter.1 hx).2
  have hl1 : 1 ≤ L.card := card_pos.2 ⟨a0, ha0L⟩
  have hu1 : 1 ≤ U.card := card_pos.2 ⟨M, hMU⟩
  have hcL : ∀ x ∈ L, L.filter (fun a => a ≤ x) = A.filter (fun a => a ≤ x) := by
    intro x hx
    have hxs := hLs x hx
    rw [hL]
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  have hcU : ∀ x ∈ U, U.filter (fun a => x ≤ a) = A.filter (fun a => x ≤ a) := by
    intro x hx
    have hxs := hUs x hx
    rw [hU]
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  have hLsmall : ∀ x ∈ L, x + 2 * (U.card : ℤ) < M + 2 := by
    intro x hx
    have hxA := hLA hx
    have hxs := hLs x hx
    rcases eq_or_lt_of_le (hmin x hxA) with h | h
    · omega
    · have h1 := hlow x hxA h hxs
      have h2 : (A.filter (fun a => a ≤ x)).card ≤ L.card := by
        rw [← hcL x hx]; exact card_le_card (filter_subset _ _)
      omega
  have hUbig : ∀ y ∈ U, a0 + 2 * (L.card : ℤ) < y + 2 := by
    intro y hy
    have hyA := hUA hy
    have hys := hUs y hy
    rcases eq_or_lt_of_le (hmax y hyA) with h | h
    · omega
    · have h1 := hhigh y hyA hys h
      have h2 : (A.filter (fun a => y ≤ a)).card ≤ U.card := by
        rw [← hcU y hy]; exact card_le_card (filter_subset _ _)
      have h3 := count_ge A y hyA
      omega
  have hdL : ∀ r : ℤ, 0 ≤ r → r + 2 ≤ 2 * (L.card : ℤ) → 2 * a0 + r ∈ L + L := by
    intro r hr0 hr
    refine dense_low L a0 (fun x hx => hmin x (hLA hx)) ?_ r hr0 hr
    intro x hx hne
    rw [hcL x hx]
    have hxA := hLA hx
    have := hlow x hxA (lt_of_le_of_ne (hmin x hxA) (Ne.symm hne)) (hLs x hx)
    omega
  have hdU : ∀ r : ℤ, 0 ≤ r → r + 2 ≤ 2 * (U.card : ℤ) → 2 * M - r ∈ U + U := by
    intro r hr0 hr
    refine dense_high U M (fun x hx => hmax x (hUA hx)) ?_ r hr0 hr
    intro x hx hne
    rw [hcU x hx]
    have hxA := hUA hx
    have := hhigh x hxA (hUs x hx) (lt_of_le_of_ne (hmax x hxA) hne)
    have h3 := count_ge A x hxA
    omega
  have hLLA : L + L ⊆ A + A := add_subset_add hLA hLA
  have hUUA : U + U ⊆ A + A := add_subset_add hUA hUA
  have hLUA : L + U ⊆ A + A := add_subset_add hLA hUA
  have hI1 : Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2) ⊆ A + A := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_Icc.1 hz
    have h := hdL (z - 2 * a0) (by omega) (by omega)
    have e : 2 * a0 + (z - 2 * a0) = z := by ring
    rw [e] at h
    exact hLLA h
  have hI3 : Icc (2 * M - 2 * (U.card : ℤ) + 2) (2 * M) ⊆ A + A := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_Icc.1 hz
    have h := hdU (2 * M - z) (by omega) (by omega)
    have e : 2 * M - (2 * M - z) = z := by ring
    rw [e] at h
    exact hUUA h
  have hmid : ∀ z ∈ L + U,
      2 * a0 + 2 * (L.card : ℤ) - 2 < z ∧ z < 2 * M - 2 * (U.card : ℤ) + 2 := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    have h1 := hLsmall x hx
    have h2 := hUbig y hy
    have h3 := hmin x (hLA hx)
    have h4 := hmax y (hUA hy)
    constructor <;> omega
  have hd12 : Disjoint (Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2)) (L + U) := by
    rw [disjoint_left]
    intro z hz1 hz2
    have h1 := (mem_Icc.1 hz1).2
    have h2 := (hmid z hz2).1
    omega
  have hd3 : Disjoint (Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2) ∪ (L + U))
      (Icc (2 * M - 2 * (U.card : ℤ) + 2) (2 * M)) := by
    rw [disjoint_left]
    intro z hz1 hz2
    have h3 := (mem_Icc.1 hz2).1
    rcases mem_union.1 hz1 with h | h
    · have h1 := (mem_Icc.1 h).2
      have h2 := hmin M hM
      omega
    · have h2 := (hmid z h).2
      omega
  have hsub : Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2) ∪ (L + U) ∪
      Icc (2 * M - 2 * (U.card : ℤ) + 2) (2 * M) ⊆ A + A :=
    union_subset (union_subset hI1 hLUA) hI3
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd3, card_union_of_disjoint hd12, Int.card_Icc, Int.card_Icc] at hc
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := L) (t := U)
    ⟨a0, ha0L⟩ ⟨M, hMU⟩
  omega

/-- Overlap bound for the forward split at the adjacent pair `y < q`. -/
lemma overlap_fwd (A : Finset ℤ) (y q : ℤ) (hyq : y < q)
    (hgap : ∀ a ∈ A, a ≤ 2 * y - q ∨ a = y ∨ q ≤ a) :
    ((A.filter (fun a => a ≤ q) + A.filter (fun a => a ≤ q)) ∩
      (A.filter (fun a => y ≤ a) + A.filter (fun a => y ≤ a))).card ≤ 3 := by
  have hsub : ((A.filter (fun a => a ≤ q) + A.filter (fun a => a ≤ q)) ∩
      (A.filter (fun a => y ≤ a) + A.filter (fun a => y ≤ a))) ⊆
      ({2 * y, y + q, 2 * q} : Finset ℤ) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hz1
    obtain ⟨c, hc, d, hd, hcd⟩ := mem_add.1 hz2
    obtain ⟨haA, haq⟩ := mem_filter.1 ha
    obtain ⟨hbA, hbq⟩ := mem_filter.1 hb
    obtain ⟨hcA, hcy⟩ := mem_filter.1 hc
    obtain ⟨hdA, hdy⟩ := mem_filter.1 hd
    simp only [mem_insert, mem_singleton]
    rcases hgap a haA with h1 | h1 | h1 <;> rcases hgap b hbA with h2 | h2 | h2 <;> omega
  exact (card_le_card hsub).trans card_le_three

/-- Overlap bound for the backward split at the adjacent pair `p < y`. -/
lemma overlap_bwd (A : Finset ℤ) (p y : ℤ) (hpy : p < y)
    (hgap : ∀ a ∈ A, a ≤ p ∨ a = y ∨ 2 * y - p ≤ a) :
    ((A.filter (fun a => a ≤ y) + A.filter (fun a => a ≤ y)) ∩
      (A.filter (fun a => p ≤ a) + A.filter (fun a => p ≤ a))).card ≤ 3 := by
  have hsub : ((A.filter (fun a => a ≤ y) + A.filter (fun a => a ≤ y)) ∩
      (A.filter (fun a => p ≤ a) + A.filter (fun a => p ≤ a))) ⊆
      ({2 * p, p + y, 2 * y} : Finset ℤ) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hz1
    obtain ⟨c, hc, d, hd, hcd⟩ := mem_add.1 hz2
    obtain ⟨haA, haq⟩ := mem_filter.1 ha
    obtain ⟨hbA, hbq⟩ := mem_filter.1 hb
    obtain ⟨hcA, hcy⟩ := mem_filter.1 hc
    obtain ⟨hdA, hdy⟩ := mem_filter.1 hd
    simp only [mem_insert, mem_singleton]
    rcases hgap c hcA with h1 | h1 | h1 <;> rcases hgap d hdA with h2 | h2 | h2 <;> omega
  exact (card_le_card hsub).trans card_le_three

/-- Two overlapping parts with at most three common sums, each one with the bound of the
induction hypothesis, give the bound for `A`. -/
lemma split_finish (A L U : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (hL : L ⊆ A) (hU : U ⊆ A) (hcard : L.card + U.card = A.card + 2)
    (hLlt : L.card < A.card) (hUlt : U.card < A.card)
    (hGL : ∀ d : ℤ, (∀ x ∈ L, ∀ y ∈ L, d ∣ x - y) → IsUnit d)
    (hGU : ∀ d : ℤ, (∀ x ∈ U, ∀ y ∈ U, d ∣ x - y) → IsUnit d)
    (hTL : ∃ x ∈ L, ∃ y ∈ L, 2 * (L.card : ℤ) ≤ y - x + 3)
    (hTU : ∃ x ∈ U, ∃ y ∈ U, 2 * (U.card : ℤ) ≤ y - x + 3)
    (hov : ((L + L) ∩ (U + U)).card ≤ 3) : 3 * A.card ≤ (A + A).card + 3 := by
  have h1 := IH L hLlt hGL hTL
  have h2 := IH U hUlt hGU hTU
  have h3 := card_union_add_card_inter (L + L) (U + U)
  have h4 : ((L + L) ∪ (U + U)).card ≤ (A + A).card :=
    card_le_card (union_subset (add_subset_add hL hL) (add_subset_add hU hU))
  omega

/-- Forward split at the adjacent pair `y < q` of `A`. -/
lemma split_fwd (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (a0 M y q : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hy : y ∈ A) (hq : q ∈ A) (hyq : y < q)
    (hgap : ∀ a ∈ A, a ≤ 2 * y - q ∨ a = y ∨ q ≤ a) (hy0 : a0 < y) (hqM : q < M)
    (hGL : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => a ≤ q), ∀ z ∈ A.filter (fun a => a ≤ q),
      d ∣ x - z) → IsUnit d)
    (hGU : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => y ≤ a), ∀ z ∈ A.filter (fun a => y ≤ a),
      d ∣ x - z) → IsUnit d)
    (hq3 : a0 + 2 * ((A.filter (fun a => a ≤ q)).card : ℤ) ≤ q + 3)
    (hy3 : y + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) + 1) :
    3 * A.card ≤ (A + A).card + 3 := by
  have hcs := count_succ A y q hq hyq (fun t ht => by
    rcases hgap t ht with h | h | h <;> omega)
  have hcg := count_ge A y hy
  refine split_finish A (A.filter (fun a => a ≤ q)) (A.filter (fun a => y ≤ a)) IH
    (filter_subset _ _) (filter_subset _ _) (by omega) ?_ ?_ hGL hGU ?_ ?_
    (overlap_fwd A y q hyq hgap)
  · exact card_lt_card (filter_ssubset.2 ⟨M, hM, not_le.2 hqM⟩)
  · exact card_lt_card (filter_ssubset.2 ⟨a0, ha0, not_le.2 hy0⟩)
  · exact ⟨a0, mem_filter.2 ⟨ha0, by omega⟩, q, mem_filter.2 ⟨hq, le_rfl⟩, by omega⟩
  · exact ⟨y, mem_filter.2 ⟨hy, le_rfl⟩, M, mem_filter.2 ⟨hM, by omega⟩, by omega⟩

/-- Backward split at the adjacent pair `p < y` of `A`. -/
lemma split_bwd (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (a0 M p y : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hp : p ∈ A) (hy : y ∈ A) (hpy : p < y)
    (hgap : ∀ a ∈ A, a ≤ p ∨ a = y ∨ 2 * y - p ≤ a) (hp0 : a0 < p) (hyM : y < M)
    (hGL : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => a ≤ y), ∀ z ∈ A.filter (fun a => a ≤ y),
      d ∣ x - z) → IsUnit d)
    (hGU : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => p ≤ a), ∀ z ∈ A.filter (fun a => p ≤ a),
      d ∣ x - z) → IsUnit d)
    (hy3 : a0 + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) ≤ y + 3)
    (hp3 : p + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ p)).card : ℤ) + 1) :
    3 * A.card ≤ (A + A).card + 3 := by
  have hcs := count_succ A p y hy hpy (fun t ht => by
    rcases hgap t ht with h | h | h <;> omega)
  have hcg := count_ge A p hp
  refine split_finish A (A.filter (fun a => a ≤ y)) (A.filter (fun a => p ≤ a)) IH
    (filter_subset _ _) (filter_subset _ _) (by omega) ?_ ?_ hGL hGU ?_ ?_
    (overlap_bwd A p y hpy hgap)
  · exact card_lt_card (filter_ssubset.2 ⟨M, hM, not_le.2 hyM⟩)
  · exact card_lt_card (filter_ssubset.2 ⟨a0, ha0, not_le.2 hp0⟩)
  · exact ⟨a0, mem_filter.2 ⟨ha0, by omega⟩, y, mem_filter.2 ⟨hy, le_rfl⟩, by omega⟩
  · exact ⟨p, mem_filter.2 ⟨hp, le_rfl⟩, M, mem_filter.2 ⟨hM, by omega⟩, by omega⟩

lemma gen_of_adjacent (X : Finset ℤ) (u : ℤ) (hu : u ∈ X) (hu1 : u + 1 ∈ X) :
    ∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d := by
  intro d hd
  have h := hd (u + 1) hu1 u hu
  have e : u + 1 - u = 1 := by ring
  rw [e] at h
  exact isUnit_of_dvd_one h

/-- Removal of the maximum: either the rest has a common difference `d > 1`, or the induction
hypothesis applies to the rest and three new sums exist. -/
lemma remove_max (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (hgen : ∀ d : ℤ, (∀ x ∈ A, ∀ y ∈ A, d ∣ x - y) → IsUnit d)
    (M M' : ℤ) (hM : M ∈ A) (hM' : M' ∈ A) (hM'lt : M' < M)
    (hmax' : ∀ x ∈ A, x ≠ M → x ≤ M') (hk : 3 ≤ A.card)
    (hyp : ¬ (∀ d : ℤ, (∀ x ∈ A.erase M, ∀ y ∈ A.erase M, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase M, ∃ y ∈ A.erase M, 2 * ((A.erase M).card : ℤ) ≤ y - x + 3) ∧
        (M' + 2 ≤ M ∨ M - 2 ∉ A))) :
    3 * A.card ≤ (A + A).card + 3 := by
  classical
  have hBA : A.erase M ⊆ A := erase_subset _ _
  have hBc : (A.erase M).card + 1 = A.card := card_erase_add_one hM
  have hM'B : M' ∈ A.erase M := mem_erase.2 ⟨ne_of_lt hM'lt, hM'⟩
  have hBle : ∀ x ∈ A.erase M, x ≤ M' :=
    fun x hx => hmax' x (mem_erase.1 hx).2 (mem_erase.1 hx).1
  by_cases hG : ∀ d : ℤ, (∀ x ∈ A.erase M, ∀ y ∈ A.erase M, d ∣ x - y) → IsUnit d
  · rcases hyp with h | ⟨hT, hD⟩
    · exact absurd hG h
    have hIH := IH (A.erase M) (by omega) hG hT
    have hthird : ∃ p ∈ A.erase M, p < M' ∧ M + p ∉ A.erase M + A.erase M := by
      by_cases hDD : M' + 2 ≤ M
      · have hne : ((A.erase M).filter (fun b => ¬ (M - M') ∣ M - b)).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hall : ∀ b ∈ A.erase M, (M - M') ∣ M - b := by
            intro b hb
            by_contra hn
            have hmem : b ∈ (A.erase M).filter (fun b => ¬ (M - M') ∣ M - b) :=
              mem_filter.2 ⟨hb, hn⟩
            rw [hemp] at hmem
            exact absurd hmem (notMem_empty _)
          have hallA : ∀ b ∈ A, (M - M') ∣ M - b := by
            intro b hb
            by_cases hbM : b = M
            · rw [hbM, sub_self]; exact dvd_zero _
            · exact hall b (mem_erase.2 ⟨hbM, hb⟩)
          have hu := hgen (M - M') (fun x hx y hy => by
            have h1 := hallA x hx
            have h2 := hallA y hy
            have e : x - y = (M - y) - (M - x) := by ring
            rw [e]
            exact dvd_sub h2 h1)
          rcases Int.isUnit_iff.1 hu with h | h <;> omega
        obtain ⟨p, hp⟩ : ∃ p, p =
            ((A.erase M).filter (fun b => ¬ (M - M') ∣ M - b)).max' hne := ⟨_, rfl⟩
        have hpF := max'_mem _ hne
        rw [← hp] at hpF
        obtain ⟨hpB, hpnd⟩ := mem_filter.1 hpF
        have hbig : ∀ u ∈ A.erase M, p < u → (M - M') ∣ M - u := by
          intro u hu hpu
          by_contra hn
          have hle := le_max' ((A.erase M).filter (fun b => ¬ (M - M') ∣ M - b)) u
            (mem_filter.2 ⟨hu, hn⟩)
          rw [← hp] at hle
          omega
        have hpM' : p ≠ M' := by
          intro e
          rw [e] at hpnd
          exact hpnd (dvd_refl _)
        refine ⟨p, hpB, lt_of_le_of_ne (hBle p hpB) hpM', ?_⟩
        intro hmem
        obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hmem
        have h1 := hBle u hu
        have h2 := hBle v hv
        have hdu := hbig u hu (by omega)
        have hdv := hbig v hv (by omega)
        apply hpnd
        have e : M - p = (M - u) + (M - v) := by omega
        rw [e]
        exact dvd_add hdu hdv
      · have hD2 : M - 2 ∉ A := hD.resolve_left hDD
        have hne : ((A.erase M).erase M').Nonempty := by
          rw [← card_pos, card_erase_of_mem hM'B]
          omega
        obtain ⟨p, hp⟩ : ∃ p, p = ((A.erase M).erase M').max' hne := ⟨_, rfl⟩
        have hpF := max'_mem _ hne
        rw [← hp] at hpF
        have hpB := (mem_erase.1 hpF).2
        have hpne := (mem_erase.1 hpF).1
        have hbig : ∀ u ∈ A.erase M, p < u → u = M' := by
          intro u hu hpu
          by_contra hn
          have hle := le_max' ((A.erase M).erase M') u (mem_erase.2 ⟨hn, hu⟩)
          rw [← hp] at hle
          omega
        refine ⟨p, hpB, lt_of_le_of_ne (hBle p hpB) hpne, ?_⟩
        intro hmem
        obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hmem
        have h1 := hBle u hu
        have h2 := hBle v hv
        have hdu := hbig u hu (by omega)
        have hdv := hbig v hv (by omega)
        apply hD2
        have e : M - 2 = p := by omega
        rw [e]
        exact hBA hpB
    obtain ⟨p, hpB, hpM', hpnot⟩ := hthird
    have hsub : insert (M + M) (insert (M + M') (insert (M + p) (A.erase M + A.erase M))) ⊆
        A + A := by
      intro z hz
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM hM
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM hM'
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM (hBA hpB)
      · exact add_subset_add hBA hBA hz
    have hBBle : ∀ z ∈ A.erase M + A.erase M, z ≤ M' + M' := by
      intro z hz
      obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hz
      have h1 := hBle u hu
      have h2 := hBle v hv
      omega
    have hn1 : M + M' ∉ insert (M + p) (A.erase M + A.erase M) := by
      intro h
      rcases mem_insert.1 h with h | h
      · omega
      · have h1 := hBBle _ h
        omega
    have hn2 : M + M ∉ insert (M + M') (insert (M + p) (A.erase M + A.erase M)) := by
      intro h
      rcases mem_insert.1 h with h | h
      · omega
      rcases mem_insert.1 h with h | h
      · omega
      · have h1 := hBBle _ h
        omega
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hn2, card_insert_of_notMem hn1, card_insert_of_notMem hpnot] at hc
    omega
  · push Not at hG
    obtain ⟨d, hd, hdu⟩ := hG
    have hdisj : Disjoint (A.erase M + A.erase M) ((A.erase M).image (fun b => M + b)) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hz1
      obtain ⟨b, hb, hbz⟩ := mem_image.1 hz2
      apply hdu
      have hMd : ∀ b' ∈ A.erase M, d ∣ M - b' := by
        intro b' hb'
        have e : M - b' = (u - b') + (v - b) := by omega
        rw [e]
        exact dvd_add (hd u hu b' hb') (hd v hv b hb)
      apply hgen
      intro x hx y hy
      by_cases hxM : x = M <;> by_cases hyM : y = M
      · rw [hxM, hyM, sub_self]; exact dvd_zero _
      · rw [hxM]; exact hMd y (mem_erase.2 ⟨hyM, hy⟩)
      · rw [hyM]
        have h1 := hMd x (mem_erase.2 ⟨hxM, hx⟩)
        have e : x - M = -(M - x) := by ring
        rw [e]
        exact (dvd_neg).2 h1
      · exact hd x (mem_erase.2 ⟨hxM, hx⟩) y (mem_erase.2 ⟨hyM, hy⟩)
    have hsub : insert (M + M)
        ((A.erase M + A.erase M) ∪ (A.erase M).image (fun b => M + b)) ⊆ A + A := by
      intro z hz
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM hM
      rcases mem_union.1 hz with hz | hz
      · exact add_subset_add hBA hBA hz
      · obtain ⟨b, hb, hbz⟩ := mem_image.1 hz
        rw [← hbz]
        exact add_mem_add hM (hBA hb)
    have hn : M + M ∉ (A.erase M + A.erase M) ∪ (A.erase M).image (fun b => M + b) := by
      intro h
      rcases mem_union.1 h with h | h
      · obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 h
        have h1 := hBle u hu
        have h2 := hBle v hv
        omega
      · obtain ⟨b, hb, hbz⟩ := mem_image.1 h
        have h1 := hBle b hb
        omega
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hn, card_union_of_disjoint hdisj,
      card_image_of_injective _ (add_right_injective M)] at hc
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := A.erase M)
      (t := A.erase M) ⟨M', hM'B⟩ ⟨M', hM'B⟩
    omega

lemma neg_sumset_card (A : Finset ℤ) :
    (A.image (fun x => -x) + A.image (fun x => -x)).card = (A + A).card := by
  have h : A.image (fun x => -x) + A.image (fun x => -x) = (A + A).image (fun x => -x) := by
    ext z
    simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨-x, ⟨x, hx, rfl⟩, -y, ⟨y, hy, rfl⟩, by ring⟩
  rw [h, card_image_of_injective _ neg_injective]

lemma gen_neg (B : Finset ℤ)
    (h : ∀ d : ℤ, (∀ x ∈ B, ∀ y ∈ B, d ∣ x - y) → IsUnit d) :
    ∀ d : ℤ, (∀ x ∈ B.image (fun x => -x), ∀ y ∈ B.image (fun x => -x), d ∣ x - y) →
      IsUnit d := by
  intro d hd
  apply h d
  intro x hx y hy
  have h1 := hd (-x) (mem_image_of_mem _ hx) (-y) (mem_image_of_mem _ hy)
  have e : x - y = -(-x - -y) := by ring
  rw [e]
  exact (dvd_neg).2 h1

lemma gen_of_neg (B : Finset ℤ)
    (h : ∀ d : ℤ, (∀ x ∈ B.image (fun x => -x), ∀ y ∈ B.image (fun x => -x), d ∣ x - y) →
      IsUnit d) :
    ∀ d : ℤ, (∀ x ∈ B, ∀ y ∈ B, d ∣ x - y) → IsUnit d := by
  intro d hd
  apply h d
  intro x hx y hy
  obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
  obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
  have h1 := hd x' hx' y' hy'
  have e : -x' - -y' = -(x' - y') := by ring
  rw [e]
  exact (dvd_neg).2 h1

/-- Removal of the minimum: mirror of `remove_max`. -/
lemma remove_min (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (hgen : ∀ d : ℤ, (∀ x ∈ A, ∀ y ∈ A, d ∣ x - y) → IsUnit d)
    (a0 a1 : ℤ) (ha0 : a0 ∈ A) (ha1 : a1 ∈ A) (ha1lt : a0 < a1)
    (hmin' : ∀ x ∈ A, x ≠ a0 → a1 ≤ x) (hk : 3 ≤ A.card)
    (hyp : ¬ (∀ d : ℤ, (∀ x ∈ A.erase a0, ∀ y ∈ A.erase a0, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase a0, ∃ y ∈ A.erase a0, 2 * ((A.erase a0).card : ℤ) ≤ y - x + 3) ∧
        (a0 + 2 ≤ a1 ∨ a0 + 2 ∉ A))) :
    3 * A.card ≤ (A + A).card + 3 := by
  classical
  have hcard : (A.image (fun x => -x)).card = A.card :=
    card_image_of_injective _ neg_injective
  have hE : (A.image (fun x => -x)).erase (-a0) = (A.erase a0).image (fun x => -x) := by
    ext z
    simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨h1, x, hx, rfl⟩
      exact ⟨x, ⟨fun e => h1 (by rw [e]), hx⟩, rfl⟩
    · rintro ⟨x, ⟨h1, hx⟩, rfl⟩
      exact ⟨fun e => h1 (neg_injective e), x, hx, rfl⟩
  have hEc : ((A.erase a0).image (fun x => -x)).card = (A.erase a0).card :=
    card_image_of_injective _ neg_injective
  have key := remove_max (A.image (fun x => -x))
    (fun X hX => IH X (by omega)) (gen_neg A hgen) (-a0) (-a1)
    (mem_image_of_mem _ ha0) (mem_image_of_mem _ ha1) (by omega)
    (by
      intro x hx hne
      obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
      have h1 := hmin' x' hx' (fun e => hne (by rw [e]))
      omega)
    (by omega)
    (by
      rw [hE, hEc]
      rcases hyp with h | ⟨⟨x, hx, y, hy, hxy⟩, hD⟩
      · left
        intro hG
        exact h (gen_of_neg _ hG)
      · right
        refine ⟨⟨-y, mem_image_of_mem _ hy, -x, mem_image_of_mem _ hx, by omega⟩, ?_⟩
        rcases hD with h | h
        · left; omega
        · right
          intro hmem
          obtain ⟨x', hx', hx'e⟩ := mem_image.1 hmem
          have e : x' = a0 + 2 := by omega
          rw [e] at hx'
          exact h hx')
  rw [neg_sumset_card, hcard] at key
  exact key

/-- **Freiman's lemma, hard part.**  Let `A` be a finite set of integers whose differences have
no common divisor `> 1`, with `max A - min A ≥ 2 |A| - 3`.  Then `|A + A| ≥ 3 |A| - 3`. -/
theorem core : ∀ n : ℕ, ∀ A : Finset ℤ, A.card = n →
    (∀ d : ℤ, (∀ x ∈ A, ∀ y ∈ A, d ∣ x - y) → IsUnit d) →
    (∃ x ∈ A, ∃ y ∈ A, 2 * (A.card : ℤ) ≤ y - x + 3) →
    3 * A.card ≤ (A + A).card + 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hgen hthr
  classical
  have IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3 := by
    intro X hX
    exact ih X.card (by omega) X rfl
  have hk2 : 2 ≤ A.card := by
    by_contra hlt
    have h1 : A.card ≤ 1 := by omega
    have h0 := hgen 0 (fun x hx y hy => by
      rw [card_le_one.1 h1 x hx y hy, sub_self])
    exact not_isUnit_zero h0
  have hne : A.Nonempty := card_pos.1 (by omega)
  by_cases hk3 : A.card < 3
  · have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := A) (t := A) hne hne
    omega
  have hk : 3 ≤ A.card := by omega
  obtain ⟨a0, ha0e⟩ : ∃ a0, a0 = A.min' hne := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ M, M = A.max' hne := ⟨_, rfl⟩
  have ha0 : a0 ∈ A := by rw [ha0e]; exact min'_mem _ _
  have hM : M ∈ A := by rw [hMe]; exact max'_mem _ _
  have hmin : ∀ x ∈ A, a0 ≤ x := by
    intro x hx
    have h := min'_le A x hx
    rw [← ha0e] at h
    exact h
  have hmax : ∀ x ∈ A, x ≤ M := by
    intro x hx
    have h := le_max' A x hx
    rw [← hMe] at h
    exact h
  have hw : 2 * (A.card : ℤ) ≤ M - a0 + 3 := by
    obtain ⟨x, hx, y, hy, h⟩ := hthr
    have h1 := hmin x hx
    have h2 := hmax y hy
    omega
  have ha0M : a0 < M := by omega
  have hBne : (A.erase M).Nonempty := by
    rw [← card_pos, card_erase_of_mem hM]; omega
  obtain ⟨M', hM'e⟩ : ∃ M', M' = (A.erase M).max' hBne := ⟨_, rfl⟩
  have hM'B : M' ∈ A.erase M := by rw [hM'e]; exact max'_mem _ _
  have hM'A := (mem_erase.1 hM'B).2
  have hM'lt : M' < M := lt_of_le_of_ne (hmax M' hM'A) (mem_erase.1 hM'B).1
  have hmax' : ∀ x ∈ A, x ≠ M → x ≤ M' := by
    intro x hx hne'
    have h := le_max' (A.erase M) x (mem_erase.2 ⟨hne', hx⟩)
    rw [← hM'e] at h
    exact h
  have hB'ne : (A.erase a0).Nonempty := by
    rw [← card_pos, card_erase_of_mem ha0]; omega
  obtain ⟨a1, ha1e⟩ : ∃ a1, a1 = (A.erase a0).min' hB'ne := ⟨_, rfl⟩
  have ha1B : a1 ∈ A.erase a0 := by rw [ha1e]; exact min'_mem _ _
  have ha1A := (mem_erase.1 ha1B).2
  have ha1lt : a0 < a1 := lt_of_le_of_ne (hmin a1 ha1A) (Ne.symm (mem_erase.1 ha1B).1)
  have hmin' : ∀ x ∈ A, x ≠ a0 → a1 ≤ x := by
    intro x hx hne'
    have h := min'_le (A.erase a0) x (mem_erase.2 ⟨hne', hx⟩)
    rw [← ha1e] at h
    exact h
  by_cases hC1 : ¬ (∀ d : ℤ, (∀ x ∈ A.erase M, ∀ y ∈ A.erase M, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase M, ∃ y ∈ A.erase M, 2 * ((A.erase M).card : ℤ) ≤ y - x + 3) ∧
        (M' + 2 ≤ M ∨ M - 2 ∉ A))
  · exact remove_max A IH hgen M M' hM hM'A hM'lt hmax' hk hC1
  by_cases hC1' : ¬ (∀ d : ℤ, (∀ x ∈ A.erase a0, ∀ y ∈ A.erase a0, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase a0, ∃ y ∈ A.erase a0, 2 * ((A.erase a0).card : ℤ) ≤ y - x + 3) ∧
        (a0 + 2 ≤ a1 ∨ a0 + 2 ∉ A))
  · exact remove_min A IH hgen a0 a1 ha0 ha1A ha1lt hmin' hk hC1'
  rw [not_or, not_not] at hC1 hC1'
  obtain ⟨hGB, hTB⟩ := hC1
  obtain ⟨hGB', hTB'⟩ := hC1'
  have hcM : (A.filter (fun a => a ≤ M)).card = A.card := by
    rw [filter_true_of_mem hmax]
  have hca0 : (A.filter (fun a => a ≤ a0)).card = 1 := by
    have h : A.filter (fun a => a ≤ a0) = {a0} := by
      ext t
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact le_antisymm h2 (hmin t h1)
      · intro h
        rw [h]
        exact ⟨ha0, le_rfl⟩
    rw [h, card_singleton]
  have hcM' := count_succ A M' M hM hM'lt (fun t ht => by
    by_cases h : t = M
    · exact Or.inr (le_of_eq h.symm)
    · exact Or.inl (hmax' t ht h))
  have hca1 := count_succ A a0 a1 ha1A ha1lt (fun t ht => by
    by_cases h : t = a0
    · exact Or.inl (le_of_eq h)
    · exact Or.inr (hmin' t ht h))
  by_cases hC3 : ∃ x ∈ A, x + 1 ∈ A ∧ a0 < x ∧ x + 1 < M ∧
      x + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ) + 1 ∧ a0 + 2 * ((A.filter (fun a => a ≤ (x + 1))).card : ℤ) ≤ x + 1 + 3
  · obtain ⟨x, hx, hx1, hxa, hxM, h1, h2⟩ := hC3
    exact split_fwd A IH a0 M x (x + 1) ha0 hM hx hx1 (by omega) (fun a _ => by omega)
      hxa hxM
      (gen_of_adjacent _ x (mem_filter.2 ⟨hx, by omega⟩) (mem_filter.2 ⟨hx1, le_rfl⟩))
      (gen_of_adjacent _ x (mem_filter.2 ⟨hx, le_rfl⟩) (mem_filter.2 ⟨hx1, by omega⟩))
      h2 h1
  have noC3 : ∀ x ∈ A, x + 1 ∈ A → a0 < x → x + 1 < M →
      x + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ) + 1 → a0 + 2 * ((A.filter (fun a => a ≤ (x + 1))).card : ℤ) ≤ x + 1 + 3 → False :=
    fun x hx hx1 h1 h2 h3 h4 => hC3 ⟨x, hx, hx1, h1, h2, h3, h4⟩
  by_cases hmid : ∃ y ∈ A, a0 < y ∧ y < M ∧ a0 + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) < y + 3 ∧
      y + 2 * (A.card : ℤ) < M + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) + 1
  · obtain ⟨y, hy, hya, hyM, hy1, hy2⟩ := hmid
    have hTop : M - 1 ∈ A := by
      by_contra hno
      have hnT : ¬ (∃ x ∈ A.erase M, ∃ y ∈ A.erase M,
          2 * ((A.erase M).card : ℤ) ≤ y - x + 3) := by
        intro hT
        apply hTB
        refine ⟨hT, ?_⟩
        by_contra hcon
        rw [not_or, not_not, not_le] at hcon
        have e : M' = M - 1 := by omega
        rw [e] at hM'A
        exact hno hM'A
      have hlow : M' - 2 * ((A.filter (fun a => a ≤ M')).card : ℤ) ≤ a0 - 3 := by
        by_contra hgt
        apply hnT
        exact ⟨a0, mem_erase.2 ⟨ne_of_lt ha0M, ha0⟩, M', hM'B, by
          rw [card_erase_of_mem hM]; omega⟩
      have hyM' : y < M' := by
        rcases eq_or_lt_of_le (hmax' y hy (ne_of_lt hyM)) with e | e
        · rw [e] at hy1; omega
        · exact e
      obtain ⟨u, hu, hu1, hyu, hu1M', e1, e2⟩ :=
        descent A y M' (a0 - 3) hy hM'A (by omega) hlow hyM'
      exact noC3 u hu hu1 (by omega) (by omega) (by omega) (by omega)
    have hBot : a0 + 1 ∈ A := by
      by_contra hno
      have hnT : ¬ (∃ x ∈ A.erase a0, ∃ y ∈ A.erase a0,
          2 * ((A.erase a0).card : ℤ) ≤ y - x + 3) := by
        intro hT
        apply hTB'
        refine ⟨hT, ?_⟩
        by_contra hcon
        rw [not_or, not_not, not_le] at hcon
        have e : a1 = a0 + 1 := by omega
        rw [e] at ha1A
        exact hno ha1A
      have hhigh : M - 2 * (A.card : ℤ) + 1 < a1 - 2 * ((A.filter (fun a => a ≤ a1)).card : ℤ) := by
        by_contra hle
        apply hnT
        exact ⟨a1, ha1B, M, mem_erase.2 ⟨ne_of_gt ha0M, hM⟩, by
          rw [card_erase_of_mem ha0]; omega⟩
      have ha1y : a1 < y := by
        rcases eq_or_lt_of_le (hmin' y hy (ne_of_gt hya)) with e | e
        · rw [← e] at hy2; omega
        · exact e
      obtain ⟨u, hu, hu1, ha1u, hu1y, e1, e2⟩ :=
        descent A a1 y (M - 2 * (A.card : ℤ)) ha1A hy (by omega) (by omega) ha1y
      exact noC3 u hu hu1 (by omega) (by omega) (by omega) (by omega)
    have hcM1 := count_succ A (M - 1) M hM (by omega) (fun t ht => by
      have h := hmax t ht
      omega)
    have hyM1 : y < M - 1 := by
      rcases eq_or_lt_of_le (show y ≤ M - 1 by omega) with e | e
      · rw [e] at hy2; omega
      · exact e
    have hca01 := count_succ A a0 (a0 + 1) hBot (by omega) (fun t ht => by
      have h := hmin t ht
      omega)
    have hya1 : a0 + 1 < y := by
      rcases eq_or_lt_of_le (show a0 + 1 ≤ y by omega) with e | e
      · rw [← e] at hy1; omega
      · exact e
    have hPne : (A.filter (fun t => t < y)).Nonempty := ⟨a0, mem_filter.2 ⟨ha0, hya⟩⟩
    have hQne : (A.filter (fun t => y < t)).Nonempty := ⟨M, mem_filter.2 ⟨hM, hyM⟩⟩
    obtain ⟨p, hp⟩ : ∃ p, p = (A.filter (fun t => t < y)).max' hPne := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = (A.filter (fun t => y < t)).min' hQne := ⟨_, rfl⟩
    have hpF := max'_mem _ hPne
    rw [← hp] at hpF
    have hqF := min'_mem _ hQne
    rw [← hq] at hqF
    obtain ⟨hpA, hpy⟩ := mem_filter.1 hpF
    obtain ⟨hqA, hyq⟩ := mem_filter.1 hqF
    have hpmax : ∀ t ∈ A, t < y → t ≤ p := by
      intro t ht h
      have hle := le_max' (A.filter (fun t => t < y)) t (mem_filter.2 ⟨ht, h⟩)
      rw [← hp] at hle
      exact hle
    have hqmin : ∀ t ∈ A, y < t → q ≤ t := by
      intro t ht h
      have hle := min'_le (A.filter (fun t => y < t)) t (mem_filter.2 ⟨ht, h⟩)
      rw [← hq] at hle
      exact hle
    have hp1 : a0 + 1 ≤ p := hpmax _ hBot hya1
    have hq1 : q ≤ M - 1 := hqmin _ hTop hyM1
    have hcyp := count_succ A p y hy hpy (fun t ht => by
      by_cases h : t < y
      · exact Or.inl (hpmax t ht h)
      · exact Or.inr (not_lt.1 h))
    have hcqy := count_succ A y q hqA hyq (fun t ht => by
      by_cases h : y < t
      · exact Or.inr (hqmin t ht h)
      · exact Or.inl (not_lt.1 h))
    by_cases hdir : q - y ≤ y - p
    · refine split_fwd A IH a0 M y q ha0 hM hy hqA hyq ?_ hya (by omega) ?_ ?_
        (by omega) (by omega)
      · intro a ha
        rcases lt_trichotomy a y with h | h | h
        · left
          have h1 := hpmax a ha h
          omega
        · right; left; exact h
        · right; right; exact hqmin a ha h
      · exact gen_of_adjacent _ a0 (mem_filter.2 ⟨ha0, by omega⟩)
          (mem_filter.2 ⟨hBot, by omega⟩)
      · exact gen_of_adjacent _ (M - 1) (mem_filter.2 ⟨hTop, by omega⟩)
          (mem_filter.2 ⟨by rw [sub_add_cancel]; exact hM, by omega⟩)
    · refine split_bwd A IH a0 M p y ha0 hM hpA hy hpy ?_ (by omega) hyM ?_ ?_
        (by omega) (by omega)
      · intro a ha
        rcases lt_trichotomy a y with h | h | h
        · left; exact hpmax a ha h
        · right; left; exact h
        · right; right
          have h1 := hqmin a ha h
          omega
      · exact gen_of_adjacent _ a0 (mem_filter.2 ⟨ha0, by omega⟩)
          (mem_filter.2 ⟨hBot, by omega⟩)
      · exact gen_of_adjacent _ (M - 1) (mem_filter.2 ⟨hTop, by omega⟩)
          (mem_filter.2 ⟨by rw [sub_add_cancel]; exact hM, by omega⟩)
  have hnomid : ∀ y ∈ A, a0 < y → y < M →
      y + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) ∨ M + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) + 1 ≤ y + 2 * (A.card : ℤ) := by
    intro y hy h1 h2
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact hmid ⟨y, hy, h1, h2, hcon.1, hcon.2⟩
  have hSne : (A.filter (fun x => x = a0 ∨ (x < M ∧ x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ)))).Nonempty :=
    ⟨a0, mem_filter.2 ⟨ha0, Or.inl rfl⟩⟩
  obtain ⟨s, hs⟩ : ∃ s, s =
      (A.filter (fun x => x = a0 ∨ (x < M ∧ x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ)))).max' hSne := ⟨_, rfl⟩
  have hsF := max'_mem _ hSne
  rw [← hs] at hsF
  obtain ⟨hsA, hsP⟩ := mem_filter.1 hsF
  have hsmax : ∀ t ∈ A, t < M → t + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ t)).card : ℤ) → t ≤ s := by
    intro t ht h1 h2
    have hle := le_max' (A.filter (fun x => x = a0 ∨ (x < M ∧ x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ)))) t
      (mem_filter.2 ⟨ht, Or.inr ⟨h1, h2⟩⟩)
    rw [← hs] at hle
    exact hle
  have hs1 : a0 ≤ s := hmin s hsA
  have hs2 : s < M := by
    rcases hsP with h | h
    · omega
    · exact h.1
  refine jump A a0 M s ha0 hM hmin hmax hs1 hs2 hw ?_ ?_
  · intro x hx hxa hxs
    by_contra hnl
    have hslow : s + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ s)).card : ℤ) := by
      rcases hsP with h | h
      · omega
      · exact h.2
    have hxs' : x < s := by
      rcases eq_or_lt_of_le hxs with e | e
      · exfalso
        rw [← e] at hslow
        exact hnl hslow
      · exact e
    have hxhigh := (hnomid x hx hxa (by omega)).resolve_left hnl
    obtain ⟨u, hu, hu1, hxu, hu1s, e1, e2⟩ :=
      descent A x s (a0 - 3) hx hsA (by omega) (by omega) hxs'
    exact noC3 u hu hu1 (by omega) (by omega) (by omega) (by omega)
  · intro x hx hsx hxM
    rcases hnomid x hx (by omega) hxM with h | h
    · have h1 := hsmax x hx hxM h
      omega
    · exact h

/-- **Freiman's 3k-4 theorem**, integer version with the explicit base point `a = min S`. -/
theorem freiman_3k4_int_min (S : Finset ℤ) (b : ℕ) (hb : b + 3 ≤ S.card)
    (h : (S + S).card ≤ 2 * S.card - 1 + b) (a : ℤ) (ha : a ∈ S) (hmin : ∀ x ∈ S, a ≤ x) :
    ∃ d : ℤ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, g = S.gcd (fun x => x - a) := ⟨_, rfl⟩
  have hgdvd : ∀ x ∈ S, g ∣ x - a := by
    intro x hx
    rw [hg]
    exact Finset.gcd_dvd hx
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hg, Finset.gcd_eq_zero_iff] at h0
    have hc : S.card ≤ 1 := card_le_one.2 (fun x hx y hy => by
      have h1 : x - a = 0 := h0 x hx
      have h2 : y - a = 0 := h0 y hy
      omega)
    omega
  obtain ⟨e, he⟩ : ∃ e, e = |g| := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by rw [he]; exact Int.one_le_abs hg0
  have he0 : e ≠ 0 := by omega
  have hedvd : ∀ x ∈ S, e ∣ x - a := by
    intro x hx
    rw [he]
    exact (abs_dvd g _).2 (hgdvd x hx)
  have hrep : ∀ x ∈ S, e * ((x - a) / e) = x - a :=
    fun x hx => Int.mul_ediv_cancel' (hedvd x hx)
  obtain ⟨T, hT⟩ : ∃ T, T = S.image (fun x => (x - a) / e) := ⟨_, rfl⟩
  have hmemT : ∀ x ∈ S, (x - a) / e ∈ T := by
    intro x hx
    rw [hT]
    exact mem_image_of_mem _ hx
  have hTcard : T.card = S.card := by
    rw [hT]
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hxy' : (x - a) / e = (y - a) / e := hxy
    have h1 := hrep x hx
    have h2 := hrep y hy
    rw [hxy'] at h1
    linarith
  have hsum : (S + S).card = (T + T).card := by
    have hST : S + S = (T + T).image (fun t => 2 * a + e * t) := by
      ext z
      constructor
      · intro hz
        obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.1 hz
        refine mem_image.2 ⟨(x - a) / e + (y - a) / e,
          add_mem_add (hmemT x hx) (hmemT y hy), ?_⟩
        have h1 := hrep x hx
        have h2 := hrep y hy
        rw [← hxy, mul_add, h1, h2]
        ring
      · intro hz
        obtain ⟨t, ht, htz⟩ := mem_image.1 hz
        obtain ⟨t1, ht1, t2, ht2, ht12⟩ := mem_add.1 ht
        rw [hT] at ht1 ht2
        obtain ⟨x, hx, hxt⟩ := mem_image.1 ht1
        obtain ⟨y, hy, hyt⟩ := mem_image.1 ht2
        have h1 := hrep x hx
        have h2 := hrep y hy
        have e2 : z = x + y := by
          rw [← htz, ← ht12, ← hxt, ← hyt, mul_add, h1, h2]
          ring
        rw [e2]
        exact add_mem_add hx hy
    rw [hST]
    apply card_image_of_injective
    intro t1 t2 h12
    have h3 : e * t1 = e * t2 := by
      have h4 : 2 * a + e * t1 = 2 * a + e * t2 := h12
      linarith
    exact mul_left_cancel₀ he0 h3
  have h0T : (0 : ℤ) ∈ T := by
    have h1 := hmemT a ha
    rw [sub_self, Int.zero_ediv] at h1
    exact h1
  have hTnonneg : ∀ t ∈ T, 0 ≤ t := by
    intro t ht
    rw [hT] at ht
    obtain ⟨x, hx, hxt⟩ := mem_image.1 ht
    rw [← hxt]
    have h1 := hmin x hx
    exact Int.ediv_nonneg (by omega) (by omega)
  have hGenT : ∀ d : ℤ, (∀ x ∈ T, ∀ y ∈ T, d ∣ x - y) → IsUnit d := by
    intro d hd
    have h1 : e * d ∣ g := by
      rw [hg]
      apply Finset.dvd_gcd
      intro x hx
      have h2 := hd _ (hmemT x hx) 0 h0T
      rw [sub_zero] at h2
      have h3 := mul_dvd_mul_left e h2
      rw [hrep x hx] at h3
      exact h3
    have h2 : e * d ∣ e * 1 := by
      rw [mul_one, he]
      exact (dvd_abs _ _).2 (by rw [← he]; exact h1)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left he0).1 h2)
  have hTne : T.Nonempty := ⟨0, h0T⟩
  obtain ⟨m, hm⟩ : ∃ m, m = T.max' hTne := ⟨_, rfl⟩
  have hmT : m ∈ T := by rw [hm]; exact max'_mem _ _
  have hTle : ∀ t ∈ T, t ≤ m := by
    intro t ht
    have hle := le_max' T t ht
    rw [← hm] at hle
    exact hle
  by_cases hbig : 2 * (T.card : ℤ) ≤ m - 0 + 3
  · have hcore := core T.card T rfl hGenT ⟨0, h0T, m, hmT, hbig⟩
    omega
  · have hE := easy_bound T 0 m h0T hmT hTnonneg hTle (by omega)
    refine ⟨e, he1, fun x hx => ⟨((x - a) / e).toNat, ?_, ?_⟩⟩
    · have h1 := hTle _ (hmemT x hx)
      have h2 := hTnonneg _ (hmemT x hx)
      omega
    · have h2 := hTnonneg _ (hmemT x hx)
      have h1 := hrep x hx
      rw [Int.toNat_of_nonneg h2, mul_comm, h1]
      ring

/-- **Freiman's 3k-4 theorem** for finite sets of integers.  If `|S| = k ≥ 3` and
`|S + S| ≤ 2 k - 1 + b` with `0 ≤ b ≤ k - 3`, then `S` is a subset of an arithmetic progression
of length `k + b`. -/
theorem freiman_3k4_int (S : Finset ℤ) (b : ℕ) (hb : b + 3 ≤ S.card)
    (h : (S + S).card ≤ 2 * S.card - 1 + b) :
    ∃ a d : ℤ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d := by
  have hne : S.Nonempty := card_pos.1 (by omega)
  exact ⟨S.min' hne, freiman_3k4_int_min S b hb h _ (min'_mem _ _)
    (fun x hx => min'_le _ _ hx)⟩

/-- **Freiman's 3k-4 theorem** for finite sets of natural numbers (Proposition 3.1 of
Deshouillers-Freiman). -/
theorem freiman_3k4 (S : Finset ℕ) (b : ℕ) (hb : b + 3 ≤ S.card)
    (h : (S + S).card ≤ 2 * S.card - 1 + b) :
    ∃ a d : ℕ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d := by
  classical
  have hne : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = S.image (fun n : ℕ => (n : ℤ)) := ⟨_, rfl⟩
  have hcard : T.card = S.card := by
    rw [hT]
    exact card_image_of_injective _ Nat.cast_injective
  have hsum : (T + T).card = (S + S).card := by
    have hTT : T + T = (S + S).image (fun n : ℕ => (n : ℤ)) := by
      rw [hT]
      ext z
      simp only [mem_add, mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by push_cast; ring⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, by push_cast; ring⟩
    rw [hTT]
    exact card_image_of_injective _ Nat.cast_injective
  have ha : ((S.min' hne : ℕ) : ℤ) ∈ T := by
    rw [hT]
    exact mem_image_of_mem _ (min'_mem _ _)
  have hmin : ∀ x ∈ T, ((S.min' hne : ℕ) : ℤ) ≤ x := by
    intro x hx
    rw [hT] at hx
    obtain ⟨n, hn, hnx⟩ := mem_image.1 hx
    rw [← hnx]
    exact_mod_cast min'_le _ _ hn
  obtain ⟨d, hd1, hd⟩ := freiman_3k4_int_min T b (by omega) (by omega) _ ha hmin
  refine ⟨S.min' hne, d.toNat, by omega, fun x hx => ?_⟩
  obtain ⟨j, hj, hxj⟩ := hd (x : ℤ) (by rw [hT]; exact mem_image_of_mem _ hx)
  refine ⟨j, by omega, ?_⟩
  have hdn : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hcast : ((x : ℕ) : ℤ) = ((S.min' hne + j * d.toNat : ℕ) : ℤ) := by
    push_cast
    rw [hdn]
    exact hxj
  exact_mod_cast hcast

end OMA.Freiman3k4

namespace OMA.DF.Prop4

open Finset
open scoped Pointwise

/-- General form of Proposition 3.3 of Deshouillers-Freiman 1995, in any cancellative commutative
additive monoid: `|B + B| ≤ 3 |B| + |4^B|`, where `4^B` is the set of (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard four of)) distinct
elements of `B`. -/
theorem card_sumset_le_gen {α : Type*} [AddCancelCommMonoid α] [DecidableEq α] (B : Finset α) :
    ((B ×ˢ B).image (fun p => p.1 + p.2)).card ≤
      3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by
  classical
  by_cases h2 : ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂
  · obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := h2
    set B' := (B.erase b₁).erase b₂ with hB'
    set P := (B'.powersetCard 2).image (fun T => ∑ x ∈ T, x) with hP
    have hsub : (B ×ˢ B).image (fun p => p.1 + p.2) ⊆
        (B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)) ∪ B.image (fun x => x + x) ∪ P := by
      intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_product] at hxy
      obtain ⟨hx, hy⟩ := hxy
      simp only [Finset.mem_union, Finset.mem_image]
      by_cases hx1 : x = b₁
      · exact Or.inl (Or.inl (Or.inl ⟨y, hy, by rw [hx1]⟩))
      by_cases hx2 : x = b₂
      · exact Or.inl (Or.inl (Or.inr ⟨y, hy, by rw [hx2]⟩))
      by_cases hy1 : y = b₁
      · exact Or.inl (Or.inl (Or.inl ⟨x, hx, by rw [hy1, add_comm]⟩))
      by_cases hy2 : y = b₂
      · exact Or.inl (Or.inl (Or.inr ⟨x, hx, by rw [hy2, add_comm]⟩))
      by_cases hxy : x = y
      · exact Or.inl (Or.inr ⟨x, hx, by rw [hxy]⟩)
      · refine Or.inr (Finset.mem_image.mpr ⟨{x, y}, ?_, Finset.sum_pair hxy⟩)
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hxy⟩
        intro w hw
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [hB', Finset.mem_erase, Finset.mem_erase]
        rcases hw with rfl | rfl
        · exact ⟨hx2, hx1, hx⟩
        · exact ⟨hy2, hy1, hy⟩
    have hP4 : P.card ≤ ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by
      have hinj : Function.Injective (fun z : α => b₁ + b₂ + z) := fun u v h => add_left_cancel h
      rw [← Finset.card_image_of_injective P hinj]
      apply Finset.card_le_card
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_powersetCard] at hT
      have hT1 : b₁ ∉ T := fun h => by
        have := hT.1 h
        rw [hB', Finset.mem_erase, Finset.mem_erase] at this
        exact this.2.1 rfl
      have hT2 : b₂ ∉ T := fun h => by
        have := hT.1 h
        rw [hB', Finset.mem_erase] at this
        exact this.1 rfl
      have hT2' : b₂ ∉ insert b₁ T := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hne h.symm
        · exact hT2 h
      refine Finset.mem_image.mpr ⟨insert b₂ (insert b₁ T), ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro w hw
          rw [Finset.mem_insert, Finset.mem_insert] at hw
          rcases hw with rfl | rfl | hw
          · exact hb₂
          · exact hb₁
          · have := hT.1 hw
            rw [hB', Finset.mem_erase, Finset.mem_erase] at this
            exact this.2.2
        · rw [Finset.card_insert_of_notMem hT2', Finset.card_insert_of_notMem hT1, hT.2]
      · rw [Finset.sum_insert hT2', Finset.sum_insert hT1]
        simp only [add_assoc, add_left_comm b₂ b₁]
    calc ((B ×ˢ B).image (fun p => p.1 + p.2)).card
        ≤ ((B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)) ∪
            B.image (fun x => x + x) ∪ P).card := Finset.card_le_card hsub
      _ ≤ ((B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)) ∪
            B.image (fun x => x + x)).card + P.card := Finset.card_union_le _ _
      _ ≤ (B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)).card +
            (B.image (fun x => x + x)).card + P.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (B.image (fun x => b₁ + x)).card + (B.image (fun x => b₂ + x)).card +
            (B.image (fun x => x + x)).card + P.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ B.card + B.card + B.card + P.card :=
          Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add Finset.card_image_le
            Finset.card_image_le) Finset.card_image_le) _
      _ ≤ 3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by omega
  · have hall : ∀ x ∈ B, ∀ y ∈ B, x = y := by
      intro x hx y hy
      by_contra hxy
      exact h2 ⟨x, hx, y, hy, hxy⟩
    have hsub : (B ×ˢ B).image (fun p => p.1 + p.2) ⊆ B.image (fun x => x + x) := by
      intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_product] at hxy
      exact Finset.mem_image.mpr ⟨x, hxy.1, by rw [hall x hxy.1 y hxy.2]⟩
    calc ((B ×ˢ B).image (fun p => p.1 + p.2)).card
        ≤ (B.image (fun x => x + x)).card := Finset.card_le_card hsub
      _ ≤ B.card := Finset.card_image_le
      _ ≤ 3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by omega

open scoped Pointwise in
/-- Pointwise-sum form in a general cancellative commutative additive monoid. -/
theorem card_add_self_le_gen {α : Type*} [AddCancelCommMonoid α] [DecidableEq α] (B : Finset α) :
    (B + B).card ≤ 3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by
  have h : B + B = (B ×ˢ B).image (fun p => p.1 + p.2) := by
    ext z
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  rw [h]
  exact card_sumset_le_gen B

/-- Pigeonhole: a set `I` of indices below `l` with more than `(z + 1) / 2` elements,
where `l ≤ z + 1`, contains two (possibly equal) indices with sum `z`. -/
lemma exists_pair_sum {I : Finset ℕ} {l z : ℕ} (hI : ∀ i ∈ I, i < l) (hz1 : l ≤ z + 1)
    (hz2 : z + 2 ≤ 2 * I.card) : ∃ i ∈ I, ∃ i' ∈ I, i + i' = z := by
  by_contra hcon
  have hinj : Set.InjOn (fun i => z - i) (I : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hI x hx
    have h2 := hI y hy
    dsimp only at hxy
    omega
  have hdisj : Disjoint I (I.image (fun i => z - i)) := by
    refine Finset.disjoint_left.mpr fun i hi hi2 => ?_
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi2
    have h2 := hI i' hi'
    exact hcon ⟨z - i', hi, i', hi', by omega⟩
  have hsub : I ∪ I.image (fun i => z - i) ⊆ Finset.range (z + 1) := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with h | h
    · have := hI x h
      omega
    · obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp h
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
    Finset.card_range] at hcard
  omega

section progression

variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

/-- The interval `[l - 1, 2 |S| - 2]` of indices lies in `S + S`. -/
lemma two_mem {S : Finset α} {a d : α} {l : ℕ}
    (hS : ∀ x ∈ S, ∃ i : ℕ, i < l ∧ x = a + i • d) {z : ℕ} (hz1 : l ≤ z + 1)
    (hz2 : z + 2 ≤ 2 * S.card) : 2 • a + z • d ∈ S + S := by
  classical
  set I := (Finset.range l).filter (fun i => a + i • d ∈ S) with hIdef
  have hcard : S.card ≤ I.card := by
    have hsub : S ⊆ I.image (fun i => a + i • d) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := hS x hx
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hx⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hI : ∀ i ∈ I, i < l := fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  obtain ⟨i, hi, i', hi', hsum⟩ := exists_pair_sum hI hz1 (by omega)
  have h1 : a + i • d ∈ S := (Finset.mem_filter.mp hi).2
  have h2 : a + i' • d ∈ S := (Finset.mem_filter.mp hi').2
  have h3 : 2 • a + z • d = (a + i • d) + (a + i' • d) := by
    rw [← hsum, add_nsmul, two_nsmul]
    abel
  rw [h3]
  exact Finset.add_mem_add h1 h2

/-- The even multiples: `(2 m) S` contains a full progression. -/
lemma even_mem {S : Finset α} {a d : α} {l : ℕ}
    (hS : ∀ x ∈ S, ∃ i : ℕ, i < l ∧ x = a + i • d) (hl1 : 1 ≤ l) (hl : l + 1 ≤ 2 * S.card)
    (m : ℕ) : ∀ j : ℕ, j ≤ m * (2 * S.card - 1 - l) →
      (2 * m) • a + (m * (l - 1) + j) • d ∈ (2 * m) • S := by
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ m ih =>
    intro j hj
    have hsplit : ∃ j1 j2 : ℕ, j = j1 + j2 ∧ j1 ≤ m * (2 * S.card - 1 - l) ∧
        j2 ≤ 2 * S.card - 1 - l := by
      rw [Nat.succ_mul] at hj
      by_cases hc : j ≤ m * (2 * S.card - 1 - l)
      · exact ⟨j, 0, by omega, hc, Nat.zero_le _⟩
      · exact ⟨m * (2 * S.card - 1 - l), j - m * (2 * S.card - 1 - l), by omega, le_refl _,
          by omega⟩
    obtain ⟨j1, j2, rfl, hj1, hj2⟩ := hsplit
    have h1 := ih j1 hj1
    have h2 : 2 • a + (l - 1 + j2) • d ∈ S + S := two_mem hS (by omega) (by omega)
    have e1 : (2 * (m + 1)) • S = (2 * m) • S + (S + S) := by
      rw [Nat.mul_succ, add_nsmul, two_nsmul]
    have e2 : (2 * (m + 1)) • a + ((m + 1) * (l - 1) + (j1 + j2)) • d =
        ((2 * m) • a + (m * (l - 1) + j1) • d) + (2 • a + (l - 1 + j2) • d) := by
      have e3 : (m + 1) * (l - 1) + (j1 + j2) = (m * (l - 1) + j1) + (l - 1 + j2) := by ring
      rw [e3, Nat.mul_succ, add_nsmul, add_nsmul]
      abel
    rw [e1, e2]
    exact Finset.add_mem_add h1 h2

/-- A nonempty set has nonempty iterated sumsets. -/
lemma nsmul_nonempty {S : Finset α} (hne : S.Nonempty) (h : ℕ) : (h • S).Nonempty := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [succ_nsmul]
    exact ih.add hne

/-- **Proposition 3.2 of Deshouillers-Freiman 1995, general quantitative form.**
Let `S` be a nonempty finite subset of the progression `a, a + d, ..., a + (l - 1) d`.
Then for every `h` the `h`-fold sumset `h S` contains a progression with difference `d` and
`(h / 2) * (2 |S| - 1 - l) + 1` terms. -/
theorem exists_progression {S : Finset α} {a d : α} {l : ℕ} (hne : S.Nonempty)
    (hS : ∀ x ∈ S, ∃ i : ℕ, i < l ∧ x = a + i • d) (h : ℕ) :
    ∃ x₀ : α, ∀ j : ℕ, j ≤ (h / 2) * (2 * S.card - 1 - l) → x₀ + j • d ∈ h • S := by
  by_cases hl : l + 1 ≤ 2 * S.card
  · have hl1 : 1 ≤ l := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨i, hi, _⟩ := hS x hx
      omega
    rcases Nat.even_or_odd' h with ⟨m, rfl | rfl⟩
    · refine ⟨(2 * m) • a + (m * (l - 1)) • d, fun j hj => ?_⟩
      have hm : 2 * m / 2 = m := by omega
      rw [hm] at hj
      have := even_mem hS hl1 hl m j hj
      rw [add_nsmul, ← add_assoc] at this
      exact this
    · obtain ⟨s, hs⟩ := hne
      refine ⟨((2 * m) • a + (m * (l - 1)) • d) + s, fun j hj => ?_⟩
      have hm : (2 * m + 1) / 2 = m := by omega
      rw [hm] at hj
      have h1 := even_mem hS hl1 hl m j hj
      have e : ((2 * m) • a + (m * (l - 1)) • d) + s + j • d =
          ((2 * m) • a + (m * (l - 1) + j) • d) + s := by
        rw [add_nsmul]
        abel
      rw [e, succ_nsmul]
      exact Finset.add_mem_add h1 hs
  · obtain ⟨x, hx⟩ := nsmul_nonempty hne h
    refine ⟨x, fun j hj => ?_⟩
    have h0 : 2 * S.card - 1 - l = 0 := by omega
    rw [h0, Nat.mul_zero] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hx

end progression

/-- Every finite set of natural numbers is the image of an initial segment under a strictly
increasing function. -/
lemma exists_enum (A : Finset ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ A = (Finset.range A.card).image f := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a A hmax ih =>
    obtain ⟨f, hf, hA⟩ := ih
    have ha : a ∉ A := fun h => (hmax a h).false
    have hfA : ∀ i, i < A.card → f i < a := by
      intro i hi
      apply hmax
      rw [hA]
      exact Finset.mem_image_of_mem f (Finset.mem_range.mpr hi)
    refine ⟨fun i => if i < A.card then f i else a + (i - A.card), ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with h1 h2 h2
      · exact hf hij
      · have := hfA i h1
        omega
      · omega
      · omega
    · rw [Finset.card_insert_of_notMem ha, Finset.range_add_one, Finset.image_insert]
      have e1 : (if A.card < A.card then f A.card else a + (A.card - A.card)) = a := by simp
      have e2 : (Finset.range A.card).image
          (fun i => if i < A.card then f i else a + (i - A.card)) =
          (Finset.range A.card).image f := by
        refine Finset.image_congr fun i hi => ?_
        have hi' : i < A.card := Finset.mem_range.mp hi
        simp [hi']
      rw [e1, e2, ← hA]

lemma pair_eq {T T' : Finset ℕ} (hT : T.card = 2) (hT' : T'.card = 2)
    (hs : ∑ y ∈ T, y = ∑ y ∈ T', y) {a : ℕ} (ha : a ∈ T) (ha' : a ∈ T') : T = T' := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem ha, hT] : (T.erase a).card = 1)
  obtain ⟨b', hb'⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem ha', hT'] : (T'.erase a).card = 1)
  have h1 : a + ∑ y ∈ T.erase a, y = ∑ y ∈ T, y := Finset.add_sum_erase T (fun y => y) ha
  have h2 : a + ∑ y ∈ T'.erase a, y = ∑ y ∈ T', y := Finset.add_sum_erase T' (fun y => y) ha'
  rw [hb, Finset.sum_singleton] at h1
  rw [hb', Finset.sum_singleton] at h2
  have hbb : b = b' := by omega
  rw [← Finset.insert_erase ha, ← Finset.insert_erase ha', hb, hb', hbb]

/-- A sum with more representations than `|G|` has a representation disjoint from `G`. -/
lemma greedy (B G : Finset ℕ) (x : ℕ) (h : G.card < ((Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (Finset.powersetCard 2 B))).card) :
    ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 ∧ ∑ y ∈ T, y = x ∧ Disjoint T G := by
  by_contra hcon
  have hall : ∀ T ∈ (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (Finset.powersetCard 2 B)), ∃ a, a ∈ T ∧ a ∈ G := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    by_contra hno
    exact hcon ⟨T, hT.1.1, hT.1.2, hT.2, Finset.disjoint_left.mpr fun a ha hG => hno ⟨a, ha, hG⟩⟩
  choose! g hg using hall
  have hle : ((Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (Finset.powersetCard 2 B))).card ≤ G.card := by
    refine Finset.card_le_card_of_injOn g (fun T hT => (hg T hT).2) ?_
    intro T hT T' hT' hgg
    have hT1 := hT
    have hT1' := hT'
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT1 hT1'
    refine pair_eq hT1.1.2 hT1'.1.2 (by rw [hT1.2, hT1'.2]) (hg T hT).1 ?_
    rw [hgg]
    exact (hg T' hT').1
  omega

/-- Sums of `h` popular (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard sums are)) of `2 h` distinct elements. -/
lemma hfold_distinct (B : Finset ℕ) (v : ℕ) : ∀ h : ℕ, 2 * h ≤ v + 2 →
    ∀ x ∈ h • (Finset.filter (fun xx : ℕ => v < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 B)).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 B))), ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * h ∧ ∑ y ∈ T, y = x := by
  intro h
  induction h with
  | zero =>
    intro _ x hx
    rw [zero_nsmul, Finset.mem_zero] at hx
    exact ⟨∅, Finset.empty_subset _, by simp, by simp [hx]⟩
  | succ h ih =>
    intro hh x hx
    rw [succ_nsmul, Finset.mem_add] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨T, hTB, hTc, rfl⟩ := ih (by omega) y hy
    have hz2 := (Finset.mem_filter.mp hz).2
    obtain ⟨T2, h2B, h2c, rfl, hdis⟩ := greedy B T z (by omega)
    refine ⟨T ∪ T2, Finset.union_subset hTB h2B, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis.symm, hTc, h2c]
      omega
    · rw [Finset.sum_union hdis.symm]

lemma sumset_le (B : Finset ℕ) (v : ℕ) (hv : 2 ≤ v) :
    ((Finset.filter (fun xx : ℕ => v < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 B)).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 B))) + (Finset.filter (fun xx : ℕ => v < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 B)).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 B)))).card ≤ ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 B))).card := by
  refine Finset.card_le_card fun x hx => ?_
  rw [← two_nsmul] at hx
  obtain ⟨T, hTB, hTc, hTs⟩ := hfold_distinct B v 2 (by omega) x hx
  exact Finset.mem_image.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTB, hTc⟩, hTs⟩

lemma pairs_sub (B : Finset ℕ) : (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 B)) ⊆ B + B := by
  intro x hx
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hT.2
  rw [Finset.sum_pair hpq]
  exact Finset.add_mem_add (hT.1 (Finset.mem_insert_self _ _))
    (hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

/-- The number of index pairs `i < j ≤ i + u` below `L` is at least `(L - u) u`. -/
lemma wall_card (L u : ℕ) : (L - u) * u ≤ ((Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))).card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (L - u) ×ˢ Finset.range u)
    (t := (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))) (fun q : ℕ × ℕ => (q.1, q.1 + 1 + q.2)) (by
      intro q hq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range]
      dsimp only
      omega) (by
      intro q hq q' hq' hqq
      rw [Prod.mk.injEq] at hqq
      exact Prod.ext hqq.1 (by omega))
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h
  exact h

lemma nest {f : ℕ → ℕ} (hf : StrictMono f) {q q' : ℕ × ℕ}
    (h : f q.1 + f q.2 = f q'.1 + f q'.2) (hlt : q.1 < q'.1) : q'.2 < q.2 := by
  have := hf hlt
  exact hf.lt_iff_lt.mp (by omega)

lemma nest0 {f : ℕ → ℕ} (hf : StrictMono f) {q q' : ℕ × ℕ}
    (h : f q.1 + f q.2 = f q'.1 + f q'.2) (heq : q.1 = q'.1) : q = q' := by
  refine Prod.ext heq (hf.injective ?_)
  rw [heq] at h
  omega

/-- A sum has at most `(u + 1) / 2` representations by index pairs `i < j ≤ i + u`. -/
lemma fib_card {f : ℕ → ℕ} (hf : StrictMono f) (L u x : ℕ) :
    2 * ((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))).card ≤ u + 1 := by
  rcases ((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))).eq_empty_or_nonempty with he | hne
  · rw [he]
    simp
  have hmem : ∀ q ∈ (Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))), q.1 < q.2 ∧ q.2 ≤ q.1 + u ∧ f q.1 + f q.2 = x := by
    intro q hq
    have h1 := Finset.mem_filter.mp hq
    have h2 := (Finset.mem_filter.mp h1.1).2
    exact ⟨h2.1, h2.2, h1.2⟩
  have hsum : ∀ q ∈ (Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))), ∀ q' ∈ (Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))),
      f q.1 + f q.2 = f q'.1 + f q'.2 := by
    intro q hq q' hq'
    rw [(hmem q hq).2.2, (hmem q' hq').2.2]
  obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image ((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))) (fun q => q.1) hne
  have hbd : ∀ q ∈ (Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))), p0.1 ≤ q.1 ∧ q.2 ≤ p0.2 := by
    intro q hq
    refine ⟨hmin q hq, ?_⟩
    rcases eq_or_lt_of_le (hmin q hq) with h | h
    · rw [nest0 hf (hsum p0 hp0 q hq) h]
    · exact (nest hf (hsum p0 hp0 q hq) h).le
  have hinj1 : Set.InjOn (fun q : ℕ × ℕ => q.1) (((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro q hq q' hq' h
    exact nest0 hf (hsum q hq q' hq') h
  have hinj2 : Set.InjOn (fun q : ℕ × ℕ => q.2) (((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro q hq q' hq' h
    dsimp only at h
    rcases lt_trichotomy q.1 q'.1 with h1 | h1 | h1
    · have := nest hf (hsum q hq q' hq') h1
      omega
    · exact nest0 hf (hsum q hq q' hq') h1
    · have := nest hf (hsum q' hq' q hq) h1
      omega
  have hdisj : Disjoint (((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))).image (fun q : ℕ × ℕ => q.1))
      (((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))).image (fun q : ℕ × ℕ => q.2)) := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q', hq', hqq⟩ := Finset.mem_image.mp hi'
    have h1 := (hmem q hq).1
    have h2 := (hmem q' hq').1
    have := nest hf (hsum q' hq' q hq) (by omega)
    omega
  have hsub : ((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))).image (fun q : ℕ × ℕ => q.1) ∪
      ((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))).image (fun q : ℕ × ℕ => q.2) ⊆ Finset.Icc p0.1 (p0.1 + u) := by
    intro i hi
    rw [Finset.mem_Icc]
    have h0 := hmem p0 hp0
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      have h1 := hbd q hq
      have h2 := hmem q hq
      omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      have h1 := hbd q hq
      have h2 := hmem q hq
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2, Nat.card_Icc] at hcard
  omega

lemma pair_mem {f : ℕ → ℕ} (hf : StrictMono f) {L u : ℕ} {q : ℕ × ℕ} (hq : q ∈ (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))) :
    ({f q.1, f q.2} : Finset ℕ) ∈ Finset.powersetCard 2 ((Finset.range L).image f) ∧
      ∑ y ∈ ({f q.1, f q.2} : Finset ℕ), y = f q.1 + f q.2 := by
  have h1 := Finset.mem_filter.mp hq
  have h2 := Finset.mem_product.mp h1.1
  have hne : f q.1 ≠ f q.2 := hf.injective.ne (by omega)
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, Finset.sum_pair hne⟩
  intro y hy
  rw [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact Finset.mem_image_of_mem f h2.1
  · exact Finset.mem_image_of_mem f h2.2

lemma fib_le_reps {f : ℕ → ℕ} (hf : StrictMono f) (L u x : ℕ) :
    ((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))).card ≤ ((Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (Finset.powersetCard 2 ((Finset.range L).image f)))).card := by
  refine Finset.card_le_card_of_injOn (fun q : ℕ × ℕ => ({f q.1, f q.2} : Finset ℕ)) ?_ ?_
  · intro q hq
    have h1 := Finset.mem_filter.mp hq
    have h2 := pair_mem hf h1.1
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h2.1, by rw [h2.2]; exact h1.2⟩)
  · intro q hq q' hq' hqq
    have h1 := Finset.mem_filter.mp hq
    have h1' := Finset.mem_filter.mp hq'
    have h2 := (Finset.mem_filter.mp h1.1).2
    have h2' := (Finset.mem_filter.mp h1'.1).2
    have hsum : f q.1 + f q.2 = f q'.1 + f q'.2 := by rw [h1.2, h1'.2]
    have hin : f q.1 ∈ ({f q'.1, f q'.2} : Finset ℕ) := by
      have hqq' : ({f q.1, f q.2} : Finset ℕ) = {f q'.1, f q'.2} := hqq
      rw [← hqq']
      exact Finset.mem_insert_self _ _
    rw [Finset.mem_insert, Finset.mem_singleton] at hin
    rcases hin with h | h
    · exact nest0 hf hsum (hf.injective h)
    · have h3 : q.1 = q'.2 := hf.injective h
      have := nest hf hsum.symm (by omega : q'.1 < q.1)
      omega

/-- The double count of the paper: facts (i), (ii), (iii) of p. 38. -/
lemma count {f : ℕ → ℕ} (hf : StrictMono f) (L u v : ℕ) :
    2 * ((L - u) * u) ≤ ((Finset.filter (fun xx : ℕ => v < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 ((Finset.range L).image f))).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 ((Finset.range L).image f))))).card * (u + 1) +
      2 * v * ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 ((Finset.range L).image f)))).card := by
  have hW := wall_card L u
  have hfw : ((Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))).card = ∑ x ∈ (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 ((Finset.range L).image f))), ((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun q : ℕ × ℕ => f q.1 + f q.2) (by
      intro q hq
      have h2 := pair_mem hf (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, h2.1, h2.2⟩))
  have hterm : ∀ x ∈ (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 ((Finset.range L).image f))), 2 * ((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))).card ≤
      (if v < ((Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (Finset.powersetCard 2 ((Finset.range L).image f)))).card then u + 1 else 0) + 2 * v := by
    intro x _
    split_ifs with hc
    · have := fib_card hf L u x
      omega
    · have := fib_le_reps hf L u x
      omega
  have hsumite : ∑ x ∈ (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 ((Finset.range L).image f))),
      (if v < ((Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (Finset.powersetCard 2 ((Finset.range L).image f)))).card then u + 1 else 0) =
      ((Finset.filter (fun xx : ℕ => v < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 ((Finset.range L).image f))).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 ((Finset.range L).image f))))).card * (u + 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  calc 2 * ((L - u) * u) ≤ 2 * ((Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L))).card := Nat.mul_le_mul_left 2 hW
    _ = ∑ x ∈ (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 ((Finset.range L).image f))), 2 * ((Finset.filter (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (Finset.filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (Finset.range L ×ˢ Finset.range L)))).card := by
        rw [hfw, Finset.mul_sum]
    _ ≤ ∑ x ∈ (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 ((Finset.range L).image f))),
          ((if v < ((Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (Finset.powersetCard 2 ((Finset.range L).image f)))).card then u + 1 else 0) + 2 * v) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.filter (fun xx : ℕ => v < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 ((Finset.range L).image f))).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 ((Finset.range L).image f))))).card * (u + 1) +
          2 * v * ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 ((Finset.range L).image f)))).card := by
        rw [Finset.sum_add_distrib, hsumite, Finset.sum_const, smul_eq_mul]
        ring

lemma arith1 {L u w n X : ℕ} (hL : 10000000 ≤ L) (hu : L / 1000 = u) (hw : L / 1000000 = w)
    (hX : 10 * X ≤ 88 * L) (hc : 2 * ((L - u) * u) ≤ n * (u + 1) + 2 * (2 * w) * X) :
    196 * L ≤ 100 * n := by
  by_contra hcon
  have hn : 100 * n ≤ 196 * L := by omega
  have hu1 : 1000 * u ≤ L := by omega
  have hu2 : L ≤ 1000 * u + 999 := by omega
  have hw1 : 1000000 * w ≤ L := by omega
  have hu3 : 10000 ≤ u := by omega
  have s1 : w * (10 * X) ≤ w * (88 * L) := Nat.mul_le_mul_left w hX
  have s2 : 1000000 * w * L ≤ L * L := Nat.mul_le_mul_right L hw1
  have s3 : L * L ≤ L * (1000 * u + 999) := Nat.mul_le_mul_left L hu2
  have s4 : 999 * L * u ≤ 1000 * (L - u) * u := Nat.mul_le_mul_right u (by omega)
  have s5 : 100 * n * (u + 1) ≤ 196 * L * (u + 1) := Nat.mul_le_mul_right _ hn
  have s6 : 10000 * L ≤ u * L := Nat.mul_le_mul_right L hu3
  nlinarith

lemma arith3 {L w m j : ℕ} (hL : 10000000 ≤ L) (hw : L / 1000000 = w)
    (hm : 8 * L ≤ 100 * m + 200) (hj : 100000000 * j < L * L) : j ≤ (w / 2) * m := by
  obtain ⟨c, hc⟩ : ∃ c, w / 2 = c := ⟨_, rfl⟩
  rw [hc]
  have hc1 : L ≤ 2000000 * c + 1999999 := by omega
  have hc2 : 2000000 * c ≤ L := by omega
  have t1 : c * (8 * L) ≤ c * (100 * m + 200) := Nat.mul_le_mul_left c hm
  have t2 : L * (8 * L) ≤ (2000000 * c + 1999999) * (8 * L) := Nat.mul_le_mul_right _ hc1
  have t4 : 10000000 * L ≤ L * L := Nat.mul_le_mul_right L hL
  have : L * L ≤ 100000000 * (c * m) := by nlinarith
  omega

/-- **Proposition 4 of Deshouillers-Freiman 1995**, explicit threshold `|B| ≥ 10^7`, with the
3k-4 theorem as a hypothesis. -/
theorem prop4_explicit
    (hF : ∀ (S : Finset ℕ) (b : ℕ), b + 3 ≤ S.card → (S + S).card ≤ 2 * S.card - 1 + b →
      ∃ a d : ℕ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d)
    (B : Finset ℕ) (hL : 10 ^ 7 ≤ B.card)
    (h4 : 10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card ≤ 58 * B.card) :
    ∃ x0 d : ℕ, 1 ≤ d ∧ ∀ j : ℕ, 10 ^ 8 * j < B.card ^ 2 →
      ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * (B.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * d := by
  obtain ⟨f, hf, hB⟩ := exists_enum B
  have h33 := card_add_self_le_gen B
  obtain ⟨L, hLdef⟩ : ∃ L, B.card = L := ⟨_, rfl⟩
  rw [hLdef] at hL h4 hB h33 ⊢
  have e6 : (10 : ℕ) ^ 6 = 1000000 := by norm_num
  have e7 : (10 : ℕ) ^ 7 = 10000000 := by norm_num
  have e8 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
  rw [e7] at hL
  rw [e6, e8]
  obtain ⟨u, hu⟩ : ∃ u, L / 1000 = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, L / 1000000 = w := ⟨_, rfl⟩
  have hcount := count hf L u (2 * w)
  rw [← hB] at hcount
  have hQ := Finset.card_le_card (pairs_sub B)
  have hD := sumset_le B (2 * w) (by omega)
  obtain ⟨F, hFdef⟩ : ∃ F, ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 4 B))).card = F := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X, ((Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 B))).card = X := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, ((Finset.filter (fun xx : ℕ => (2 * w) < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 B)).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 B)))).card = n := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, ((Finset.filter (fun xx : ℕ => (2 * w) < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 B)).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 B))) + (Finset.filter (fun xx : ℕ => (2 * w) < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 B)).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 B)))).card = D := ⟨_, rfl⟩
  rw [hFdef] at h4 h33 hD
  rw [hXdef] at hQ hcount
  rw [hn] at hcount
  rw [hDdef] at hD
  have hn196 : 196 * L ≤ 100 * n := arith1 hL hu hw (by omega) hcount
  obtain ⟨b, hb⟩ : ∃ b, D + 1 - 2 * n = b := ⟨_, rfl⟩
  obtain ⟨a, d, hd, hAP⟩ := hF ((Finset.filter (fun xx : ℕ => (2 * w) < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 B)).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 B)))) b (by rw [hn]; omega) (by rw [hDdef, hn]; omega)
  have hne : ((Finset.filter (fun xx : ℕ => (2 * w) < (Finset.filter (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (Finset.powersetCard 2 B)).card) (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard 2 B)))).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := exists_progression (a := a) (d := d) (l := n + b) hne (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := hAP x hx
    rw [hn] at hj
    exact ⟨j, hj, by rw [smul_eq_mul]⟩) w
  rw [hn] at hx₀
  refine ⟨x₀, d, hd, fun j hj => ?_⟩
  rw [pow_two] at hj
  have hjle : j ≤ (w / 2) * (2 * n - 1 - (n + b)) := arith3 hL hw (by omega) hj
  have hmem := hx₀ j hjle
  rw [smul_eq_mul] at hmem
  rw [hw]
  exact hfold_distinct B (2 * w) w (by omega) _ hmem

/-- **Proposition 4 of Deshouillers-Freiman 1995** (interface statement of the project plan). -/
theorem prop4
    (hF : ∀ (S : Finset ℕ) (b : ℕ), b + 3 ≤ S.card → (S + S).card ≤ 2 * S.card - 1 + b →
      ∃ a d : ℕ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d) :
    ∃ L₀ : ℕ, ∀ B : Finset ℕ, L₀ ≤ B.card →
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card ≤ 58 * B.card →
      ∃ x0 d : ℕ, 1 ≤ d ∧ ∀ j : ℕ, 10 ^ 8 * j < B.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * (B.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * d :=
  ⟨10 ^ 7, fun B hL h4 => prop4_explicit hF B hL h4⟩

/-- **Proposition 4 of Deshouillers-Freiman 1995, unconditional**: the 3k-4 theorem is
`OMA.Freiman3k4.freiman_3k4` (helper F), included above. -/
theorem prop4_unconditional :
    ∃ L₀ : ℕ, ∀ B : Finset ℕ, L₀ ≤ B.card →
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card ≤ 58 * B.card →
      ∃ x0 d : ℕ, 1 ≤ d ∧ ∀ j : ℕ, 10 ^ 8 * j < B.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * (B.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * d :=
  prop4 OMA.Freiman3k4.freiman_3k4

end OMA.DF.Prop4

namespace OMA.P_Erdos875_DF_AbsorberInput

/-- The first absorber: a subset `C` of size `k / (4 * 10^6)` whose sums of `2 (|C| / 10^6)`
distinct elements contain a progression with at least `|C|^2 / 10^8` terms
(Propositions 2 and 4 of Deshouillers–Freiman 1995). -/
theorem absorber_input : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ C : Finset ℕ, C ⊆ A ∧ ∃ x0 δ : ℕ, C.card = A.card / (4 * 10 ^ 6) ∧ 1 ≤ δ ∧
      ∀ j : ℕ, 10 ^ 8 * j < C.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ C ∧ T.card = 2 * (C.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * δ := by
  obtain ⟨N₂, hN₂⟩ := OMA.DF.Prop2.prop2
  obtain ⟨L₀, hL₀⟩ := OMA.DF.Prop4.prop4_unconditional
  refine ⟨max N₂ ((4 * 10 ^ 6 * (L₀ + 1) + 100) ^ 2), fun N hN A hA hadm h4N => ?_⟩
  have hN1 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : (4 * 10 ^ 6 * (L₀ + 1) + 100) ^ 2 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 4 * 10 ^ 6 * (L₀ + 1) + 100 ≤ A.card := by
    by_contra hc
    have h0 : A.card + 3 ≤ 4 * (4 * 10 ^ 6 * (L₀ + 1) + 100) := by omega
    have h1 : A.card * (A.card + 3) ≤
        (4 * 10 ^ 6 * (L₀ + 1) + 100) * (4 * (4 * 10 ^ 6 * (L₀ + 1) + 100)) :=
      Nat.mul_le_mul (by omega) h0
    have h2 : (4 * 10 ^ 6 * (L₀ + 1) + 100) * (4 * (4 * 10 ^ 6 * (L₀ + 1) + 100)) =
        4 * (4 * 10 ^ 6 * (L₀ + 1) + 100) ^ 2 := by ring
    have h3 : A.card * (A.card + 3) < (4 * 10 ^ 6 * (L₀ + 1) + 100) * (A.card + 3) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h4 : (4 * 10 ^ 6 * (L₀ + 1) + 100) * (A.card + 3) ≤
        (4 * 10 ^ 6 * (L₀ + 1) + 100) * (4 * (4 * 10 ^ 6 * (L₀ + 1) + 100)) :=
      Nat.mul_le_mul_left _ h0
    omega
  have hadmF : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x := by
    intro T₁ T₂ h1 h2 c1 c2 hne heq
    exact Set.disjoint_left.mp (hadm (show T₁.card ∈ Set.Ici 1 from c1)
      (show T₂.card ∈ Set.Ici 1 from c2) hne)
      ⟨T₁, Finset.coe_subset.mpr h1, rfl, rfl⟩ ⟨T₂, Finset.coe_subset.mpr h2, rfl, heq.symm⟩
  have hkk : 100 * A.card ≤ A.card * A.card := Nat.mul_le_mul_right _ (by omega)
  have hexp : A.card * (A.card + 3) = A.card * A.card + 3 * A.card := by ring
  have hsq : A.card ^ 2 = A.card * A.card := sq _
  have hL : L₀ + 1 ≤ A.card / (4 * 10 ^ 6) := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
  have hL2 : 2000 * (A.card / (4 * 10 ^ 6)) ≤ A.card := by
    have := Nat.div_mul_le_self A.card (4 * 10 ^ 6)
    omega
  obtain ⟨B, hBA, hBc, hB4⟩ := hN₂ N hN1 A hA hadmF (by rw [hsq]; omega)
    (A.card / (4 * 10 ^ 6)) (by omega) hL2
  obtain ⟨x0, d, hd, hP⟩ := hL₀ B (by omega) (by rw [hBc]; omega)
  exact ⟨B, hBA, x0, d, hBc, hd, hP⟩

end OMA.P_Erdos875_DF_AbsorberInput

theorem OMA.solution : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Erdos875_DF_AbsorberInput.absorber_input
