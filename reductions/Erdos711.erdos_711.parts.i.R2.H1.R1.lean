import OMAReductions.R_Erdos711_erdos_711_parts_i_R2
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

/-! Small Hall subfamilies are automatic in every interval: each modulus at
most n has at least (L-1)/n multiples in the open interval. The remaining
input is a neighborhood estimate only for larger smooth-modulus subfamilies.
The interval-count and finite-selection bridge are proved in this file. -/

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1

open Filter
open scoped BigOperators


theorem interval_multiples_card (n d m L : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) :
    (L - 1) / n ≤ ((Finset.Ioo m (m + L)).filter (fun a => d ∣ a)).card := by
  let q := (L - 1) / n
  change q ≤ _
  by_cases hq : q = 0
  · simp [hq]
  have hqn : q * n ≤ L - 1 := Nat.div_mul_le_self _ _
  have hL : 0 < L := by
    have hpos : 0 < q * n := Nat.mul_pos (Nat.pos_of_ne_zero hq) hn
    omega
  let f : ℕ → ℕ := fun t => (m / d + t + 1) * d
  have hf : Function.Injective f := by
    intro i j hij
    have he : m / d + i + 1 = m / d + j + 1 :=
      mul_right_cancel₀ (Nat.ne_of_gt hd) hij
    omega
  have hmap : ∀ t ∈ Finset.range q,
      f t ∈ (Finset.Ioo m (m + L)).filter (fun a => d ∣ a) := by
    intro t ht
    have htq : t + 1 ≤ q := by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp ht)
    have hrem := Nat.mod_lt m hd
    have hdecomp := Nat.mod_add_div m d
    have hbase := Nat.div_mul_le_self m d
    have hfirst : m < (m / d + 1) * d := by nlinarith
    have hmono : (m / d + 1) * d ≤ f t := by
      apply Nat.mul_le_mul_right d
      omega
    have hstep : (t + 1) * d ≤ q * d := Nat.mul_le_mul_right d htq
    have hqd : q * d ≤ q * n := Nat.mul_le_mul_left q hdn
    have hupper : f t ≤ m + q * d := by dsimp [f]; nlinarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lt_of_lt_of_le hfirst hmono, ?_⟩, ?_⟩
    · omega
    · refine ⟨m / d + t + 1, ?_⟩
      dsimp [f]
      ring
  have hc := Finset.card_le_card_of_injOn f hmap hf.injOn
  simpa only [Finset.card_range] using hc

theorem partial_large_hall {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (N : ι → Finset ℕ) (q : ℕ)
    (hmin : ∀ i ∈ D, q ≤ (N i).card)
    (hlarge : ∀ S : Finset ι, S ⊆ D → q < S.card → S.card ≤ (S.biUnion N).card) :
    ∃ a : ι → ℕ, Set.InjOn a (D : Set ι) ∧ ∀ i ∈ D, a i ∈ N i := by
  classical
  have hallD : ∀ S : Finset ι, S ⊆ D → S.card ≤ (S.biUnion N).card := by
    intro S hSD
    by_cases hq : q < S.card
    · exact hlarge S hSD hq
    by_cases hs : S = ∅
    · simp [hs]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    calc
      S.card ≤ q := by omega
      _ ≤ (N i).card := hmin i (hSD hi)
      _ ≤ (S.biUnion N).card := Finset.card_le_card (by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
  have hall : ∀ S : Finset D, S.card ≤ (S.biUnion (fun i : D => N i.val)).card := by
    intro S
    have hsub : S.image (fun i : D => i.val) ⊆ D := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have h := hallD (S.image (fun i : D => i.val)) hsub
    rw [Finset.card_image_of_injective S Subtype.val_injective, Finset.image_biUnion] at h
    exact h
  obtain ⟨f, hf, hm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i : D => N i.val)).mp hall
  let a : ι → ℕ := fun i => if hi : i ∈ D then f ⟨i, hi⟩ else 0
  refine ⟨a, ?_, ?_⟩
  · intro i hi j hj he
    change i ∈ D at hi
    change j ∈ D at hj
    have hfe : f ⟨i, hi⟩ = f ⟨j, hj⟩ := by simpa [a, hi, hj] using he
    exact congrArg Subtype.val (hf hfe)
  · intro i hi
    simpa [a, hi] using hm ⟨i, hi⟩

theorem interval_large_hall (n m L : ℕ) (hn : 0 < n) (D : Finset (Fin n))
    (hlarge : ∀ S : Finset (Fin n), S ⊆ D → (L - 1) / n < S.card →
      S.card ≤ (S.biUnion (fun i =>
        (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a))).card) :
    ∃ a : Fin n → ℕ, Set.InjOn a (D : Set (Fin n)) ∧
      ∀ i ∈ D, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i := by
  obtain ⟨a, ha, hm⟩ := partial_large_hall D
    (fun i => (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a)) ((L - 1) / n)
    (fun i hi => interval_multiples_card n (i.val + 1) m L hn (by omega) (by omega)) hlarge
  refine ⟨a, ha, ?_⟩
  intro i hi
  obtain ⟨hI, hd⟩ := Finset.mem_filter.mp (hm i hi)
  exact ⟨(Finset.mem_Ioo.mp hI).1, (Finset.mem_Ioo.mp hI).2, hd⟩


/-- The open large-subfamily neighborhood estimate in the maximal allowed window. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let L := ⌊(n : ℝ) ^ (1 + ε)⌋₊
    ∀ m : ℕ, ∀ S : Finset (Fin n),
      (∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ (i.val + 1) → p ≤ Nat.sqrt n) →
      (L - 1) / n < S.card →
      S.card ≤ (S.biUnion (fun i =>
        (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a))).card

/-- The generic finite bridge, proved above as interval_large_hall. -/
def H2 : Prop :=
  ∀ n m L : ℕ, 0 < n → ∀ D : Finset (Fin n),
    (∀ S : Finset (Fin n), S ⊆ D → (L - 1) / n < S.card →
      S.card ≤ (S.biUnion (fun i =>
        (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a))).card) →
    ∃ a : Fin n → ℕ, Set.InjOn a (D : Set (Fin n)) ∧
      ∀ i ∈ D, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2.H1 := by
  intro h1 h2 ε hε
  classical
  filter_upwards [h1 ε hε, eventually_gt_atTop (0 : ℕ)] with n hh hn
  intro m
  let L : ℕ := ⌊(n : ℝ) ^ (1 + ε)⌋₊
  let D : Finset (Fin n) := Finset.univ.filter
    (fun i => ∀ p : ℕ, p.Prime → p ∣ (i.val + 1) → p ≤ Nat.sqrt n)
  have hD (i : Fin n) : i ∈ D ↔
      (∀ p : ℕ, p.Prime → p ∣ (i.val + 1) → p ≤ Nat.sqrt n) := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlarge : ∀ S : Finset (Fin n), S ⊆ D → (L - 1) / n < S.card →
      S.card ≤ (S.biUnion (fun i =>
        (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a))).card := by
    intro S hSD hq
    exact hh m S (fun i hi => (hD i).mp (hSD hi)) hq
  obtain ⟨a, ha, hm⟩ := h2 n m L hn D hlarge
  refine ⟨L, ?_, a, ?_, ?_⟩
  · dsimp [L]
    exact Nat.floor_le (by positivity)
  · intro i hi j hj he
    exact ha ((hD i).mpr hi) ((hD j).mpr hj) he
  · intro i hi
    exact hm i ((hD i).mpr hi)

end OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1
