import FormalConjectures.ErdosProblems.«142»

-- Reduction Erdos142.erdos_142.variants.lower.R14 of Erdős Problem 142 — lower
-- Credit: @TheBarLab

/-!
# Erdős 142: Unconditional Fekete Subadditivity, Block-Density Transfer, and Exact Prime Cyclic-Group Lifting (`R14`)

We reduce `Erdos142.erdos_142.variants.lower` directly at depth 0 to the prime cyclic-group
extremal problem in `ZMod p` by proving unconditionally from first principles:

1. **Exact characterization of `IsAPOfLengthFree` and maximizers (`apFree_iff`, `exists_maximizer`)**,
   together with the elementary length-two bound `r 2 N ≤ 1` (`r_two_le_one`), closing `k = 2`.
2. **Fekete subadditivity, monotonicity, and block-density transfer (`r_mono`, `r_subadditive`,
   `r_mul_le`, `r_block_density_bound`)**:
   For all `1 < k`, `r k (M + N) ≤ r k M + r k N`, `r k (q * M) ≤ q * r k M`, and whenever
   `1 ≤ M ≤ N`, `(r k N : ℝ) / (N : ℝ) ≤ 2 * (r k M : ℝ) / (M : ℝ)`.
3. **Exact wrap-around-free cyclic embedding (`cyclic_ap_free_embedding`)**:
   For every `1 < k`, `1 ≤ N`, prime `p > k * N`, and `k`-AP-free subset `A ⊆ Icc 1 N`,
   the natural image `E = A.image (Nat.cast : ℕ → ZMod p)` preserves cardinality (`E.card = A.card`)
   and contains no non-trivial `k`-term arithmetic progression in `ZMod p` (handling both positive
   and reversed steps without wrap-around).
4. **Bertrand prime-modulus lifting (`exists_cyclic_ap_free_of_r`)**:
   For every `1 < k` and `1 ≤ N`, there exists a prime `p` with `k * N < p ≤ 2 * k * N` and a
   `k`-AP-free subset `E : Finset (ZMod p)` attaining `E.card = r k N`.

This splits `Erdos142.erdos_142.variants.lower` cleanly into two prime cyclic-group hypotheses:
- `H1`: Quantitative `3`-AP-free bound in prime cyclic groups `ZMod p` (`|E| = o(p / log p)`,
  settled by Kelley–Meka / Bloom–Sisask);
- `H2`: Open core for `k ≥ 4` in prime cyclic groups `ZMod p`: every `k`-AP-free subset
  `E ⊆ ZMod p` satisfies `|E| = o_k(p / log p)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R14

open Asymptotics Erdos142 Filter Real
open scoped Classical Topology

/-- Quantitative `k = 3` Roth / Kelley–Meka bound in prime cyclic groups `ZMod p`:
every `3`-AP-free subset `E ⊆ ZMod p` satisfies `|E| = o(p / log p)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ∀ E : Finset (ZMod p),
      (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin 3, a + (j.val : ZMod p) * d ∉ E) →
      (E.card : ℝ) ≤ ε * ((p : ℝ) / Real.log (p : ℝ))

/-- Open core in prime cyclic groups `ZMod p` for `k ≥ 4`: every `k`-AP-free subset
`E ⊆ ZMod p` satisfies `|E| = o_k(p / log p)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ∀ E : Finset (ZMod p),
      (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E) →
      (E.card : ℝ) ≤ ε * ((p : ℝ) / Real.log (p : ℝ))

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra h
      have he : d = 0 := by omega
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

/-- Elementary length-two bound: `r 2 N ≤ 1` for every `N`. -/
theorem r_two_le_one (N : ℕ) : r 2 N ≤ 1 := by
  obtain ⟨S, _, hf, hcard⟩ := exists_maximizer (by decide : 1 < 2) N
  rw [hcard]
  by_contra hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · apply (apFree_iff (by decide : 1 < 2)).mp hf
    refine ⟨a, b - a, by omega, fun i hi => ?_⟩
    interval_cases i
    · simpa using ha
    · have : a + 1 * (b - a) = b := by omega
      rw [this]
      exact hb
  · apply (apFree_iff (by decide : 1 < 2)).mp hf
    refine ⟨b, a - b, by omega, fun i hi => ?_⟩
    interval_cases i
    · simpa using hb
    · have : b + 1 * (a - b) = a := by omega
      rw [this]
      exact ha

/-- Monotonicity of `r k` in `N`. -/
theorem r_mono {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk M
  rw [hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

/-- Fekete subadditivity of `r k`: `r k (M + N) ≤ r k M + r k N`. -/
theorem r_subadditive {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk (M + N)
  let S1 : Finset ℕ := S.filter (fun x => x ≤ M)
  let S2 : Finset ℕ := S.filter (fun x => M < x)
  let T2 : Finset ℕ := S2.image (fun x => x - M)
  have hS1sub : S1 ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
  have hS1free : (S1 : Set ℕ).IsAPOfLengthFree k :=
    (apFree_iff hk).mpr fun ⟨a, d, hd, hterms⟩ =>
      (apFree_iff hk).mp hf ⟨a, d, hd, fun i hi => Finset.filter_subset _ S (hterms i hi)⟩
  have hT2sub : T2 ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
    have hxle := (Finset.mem_Icc.mp (hS hxS)).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hT2free : (T2 : Set ℕ).IsAPOfLengthFree k := by
    refine (apFree_iff hk).mpr ?_
    rintro ⟨a, d, hd, hterms⟩
    apply (apFree_iff hk).mp hf
    refine ⟨a + M, d, hd, fun i hi => ?_⟩
    obtain ⟨x, hx, hxsub⟩ := Finset.mem_image.mp (hterms i hi)
    obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
    have hxeq : a + M + i * d = x := by omega
    rw [hxeq]
    exact hxS
  have hinj : Set.InjOn (fun x => x - M) (S2 : Set ℕ) := by
    intro x hx y hy hxy
    have hxM : M < x := (Finset.mem_filter.mp hx).2
    have hyM : M < y := (Finset.mem_filter.mp hy).2
    dsimp only at hxy
    omega
  have hT2card : T2.card = S2.card := Finset.card_image_of_injOn hinj
  have hsplit : S.card = S1.card + S2.card := by
    have hunion : S1 ∪ S2 = S := by
      ext x
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : x ≤ M
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h1 := card_le_r hS1sub hS1free
  have h2 := card_le_r hT2sub hT2free
  omega

/-- Multiplicative subadditivity: `r k (q * M) ≤ q * r k M`. -/
theorem r_mul_le {k : ℕ} (hk : 1 < k) (q M : ℕ) : r k (q * M) ≤ q * r k M := by
  induction q with
  | zero =>
    obtain ⟨S, hS, _, hcard⟩ := exists_maximizer hk 0
    have hemp : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have := Finset.mem_Icc.mp (hS hx)
      omega
    simp [hcard, hemp]
  | succ q ih =>
    have hmul : (q + 1) * M = q * M + M := by ring
    rw [hmul]
    calc
      r k (q * M + M) ≤ r k (q * M) + r k M := r_subadditive hk (q * M) M
      _ ≤ q * r k M + r k M := Nat.add_le_add_right ih (r k M)
      _ = (q + 1) * r k M := by ring

/-- Fekete block-density transfer: for all `1 < k` and `1 ≤ M ≤ N`,
`(r k N : ℝ) / (N : ℝ) ≤ 2 * (r k M : ℝ) / (M : ℝ)`. -/
theorem r_block_density_bound {k M N : ℕ} (hk : 1 < k) (hM : 1 ≤ M) (hMN : M ≤ N) :
    (r k N : ℝ) / (N : ℝ) ≤ 2 * (r k M : ℝ) / (M : ℝ) := by
  have hq1 : 1 ≤ N / M := Nat.div_pos hMN (by omega)
  have hNle : N ≤ (N / M + 1) * M := by
    have h := Nat.div_add_mod N M
    have hm := Nat.mod_lt N (by omega : 0 < M)
    nlinarith
  have hr_le : r k N ≤ (N / M + 1) * r k M :=
    (r_mono hk hNle).trans (r_mul_le hk (N / M + 1) M)
  have hq2 : N / M + 1 ≤ 2 * (N / M) := by omega
  have hr_le2 : r k N * M ≤ 2 * N * r k M := by
    have hmul : (N / M) * M ≤ N := Nat.div_mul_le_self N M
    calc
      r k N * M ≤ ((N / M + 1) * r k M) * M := Nat.mul_le_mul_right M hr_le
      _ ≤ (2 * (N / M) * r k M) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_right _ hq2)
      _ = 2 * ((N / M) * M) * r k M := by ring
      _ ≤ 2 * N * r k M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hmul)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  rw [div_le_div_iff₀ hNpos hMpos]
  have hreal : (r k N : ℝ) * (M : ℝ) ≤ 2 * (N : ℝ) * (r k M : ℝ) := by exact_mod_cast hr_le2
  linarith

/-- Exact wrap-around-free cyclic embedding: for `1 < k`, `1 ≤ N`, prime `p > k * N`, and any
`k`-AP-free subset `A ⊆ Icc 1 N`, the image `E = A.image (Nat.cast : ℕ → ZMod p)` preserves
cardinality (`E.card = A.card`) and contains no non-trivial `k`-term progression in `ZMod p`. -/
theorem cyclic_ap_free_embedding {k N p : ℕ} (hk : 1 < k) (hN : 1 ≤ N)
    (hp : p.Prime) (hp_gt : k * N < p) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hfree : (A : Set ℕ).IsAPOfLengthFree k) :
    let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
    E.card = A.card ∧
    ∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E := by
  intro E
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hNp : N < p := by nlinarith
  have hcast_inj : ∀ {x y : ℕ}, x < p → y < p → (x : ZMod p) = (y : ZMod p) → x = y := by
    intro x y hx hy hxy
    have hval := congrArg ZMod.val hxy
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval
    exact hval
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (A : Set ℕ) := by
    intro x hx y hy hxy
    have hxp : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hA hx)).2 hNp
    have hyp : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hA hy)).2 hNp
    exact hcast_inj hxp hyp hxy
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  intro a d hd
  by_contra hall
  have hmem_all : ∀ j : Fin k, a + (j.val : ZMod p) * d ∈ E := by
    intro j
    by_contra hnot
    exact hall ⟨j, hnot⟩
  have h0mem : a ∈ E := by
    simpa using hmem_all ⟨0, by omega⟩
  have h1mem : a + d ∈ E := by
    simpa using hmem_all ⟨1, hk⟩
  obtain ⟨x0, hx0A, hx0eq⟩ := Finset.mem_image.mp h0mem
  obtain ⟨x1, hx1A, hx1eq⟩ := Finset.mem_image.mp h1mem
  have hx0_le : x0 ≤ N := (Finset.mem_Icc.mp (hA hx0A)).2
  have hx1_le : x1 ≤ N := (Finset.mem_Icc.mp (hA hx1A)).2
  have hxne : x0 ≠ x1 := by
    intro heq
    apply hd
    have h2 : a + d = a := by rw [← hx1eq, ← hx0eq, heq]
    linear_combination h2
  rcases lt_or_gt_of_ne hxne with hlt | hlt
  · let δ : ℕ := x1 - x0
    have hδpos : 0 < δ := by omega
    have hδle : δ ≤ N := by omega
    have hδcast : (δ : ZMod p) = d := by
      have hadd : x0 + δ = x1 := by omega
      have hcast : ((x0 + δ : ℕ) : ZMod p) = (x1 : ZMod p) := congrArg Nat.cast hadd
      push_cast at hcast
      rw [hx0eq, hx1eq] at hcast
      linear_combination hcast
    apply (apFree_iff hk).mp hfree
    refine ⟨x0, δ, hδpos, fun j hj => ?_⟩
    have hlt_p : x0 + j * δ < p := by
      have h1 : j * δ ≤ (k - 1) * N := Nat.mul_le_mul (by omega) hδle
      have h2 : x0 + j * δ ≤ N + (k - 1) * N := Nat.add_le_add hx0_le h1
      have h3 : N + (k - 1) * N = k * N := by
        cases k with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    have hmemE : ((x0 + j * δ : ℕ) : ZMod p) ∈ E := by
      have heq : ((x0 + j * δ : ℕ) : ZMod p) = a + (j : ZMod p) * d := by
        push_cast
        rw [hx0eq, hδcast]
      rw [heq]
      exact hmem_all ⟨j, hj⟩
    obtain ⟨y, hyA, hyeq⟩ := Finset.mem_image.mp hmemE
    have hyp : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hA hyA)).2 hNp
    have hy_eq : y = x0 + j * δ := hcast_inj hyp hlt_p hyeq
    rw [← hy_eq]
    exact hyA
  · let δ : ℕ := x0 - x1
    have hδpos : 0 < δ := by omega
    have hδle : δ ≤ N := by omega
    have hδcast : (δ : ZMod p) = -d := by
      have hadd : x1 + δ = x0 := by omega
      have hcast : ((x1 + δ : ℕ) : ZMod p) = (x0 : ZMod p) := congrArg Nat.cast hadd
      push_cast at hcast
      rw [hx0eq, hx1eq] at hcast
      linear_combination hcast
    have hlast_mem : a + ((k - 1 : ℕ) : ZMod p) * d ∈ E := hmem_all ⟨k - 1, by omega⟩
    obtain ⟨xL, hxLA, hxLeq⟩ := Finset.mem_image.mp hlast_mem
    have hxL_le : xL ≤ N := (Finset.mem_Icc.mp (hA hxLA)).2
    apply (apFree_iff hk).mp hfree
    refine ⟨xL, δ, hδpos, fun j hj => ?_⟩
    have hlt_p : xL + j * δ < p := by
      have h1 : j * δ ≤ (k - 1) * N := Nat.mul_le_mul (by omega) hδle
      have h2 : xL + j * δ ≤ N + (k - 1) * N := Nat.add_le_add hxL_le h1
      have h3 : N + (k - 1) * N = k * N := by
        cases k with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    have hmemE : ((xL + j * δ : ℕ) : ZMod p) ∈ E := by
      have hsub : ((k - 1 - j : ℕ) : ZMod p) + (j : ZMod p) = ((k - 1 : ℕ) : ZMod p) := by
        have hnat : (k - 1 - j) + j = k - 1 := by omega
        have h := congrArg (Nat.cast : ℕ → ZMod p) hnat
        push_cast at h
        exact h
      have heq : ((xL + j * δ : ℕ) : ZMod p) = a + ((k - 1 - j : ℕ) : ZMod p) * d := by
        push_cast
        rw [hxLeq, hδcast]
        linear_combination (congrArg (fun z => z * d) hsub.symm)
      rw [heq]
      exact hmem_all ⟨k - 1 - j, by omega⟩
    obtain ⟨y, hyA, hyeq⟩ := Finset.mem_image.mp hmemE
    have hyp : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hA hyA)).2 hNp
    have hy_eq : y = xL + j * δ := hcast_inj hyp hlt_p hyeq
    rw [← hy_eq]
    exact hyA

/-- Bertrand prime-modulus lift: for every `1 < k` and `1 ≤ N`, there exists a prime `p` with
`k * N < p ≤ 2 * k * N` and a `k`-AP-free subset `E : Finset (ZMod p)` with `E.card = r k N`. -/
theorem exists_cyclic_ap_free_of_r {k N : ℕ} (hk : 1 < k) (hN : 1 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ k * N < p ∧ p ≤ 2 * k * N ∧
      ∃ E : Finset (ZMod p), E.card = r k N ∧
        ∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E := by
  obtain ⟨p, hp, hlow, hhigh⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (k * N) (by nlinarith)
  obtain ⟨A, hA, hfree, hrcard⟩ := exists_maximizer hk N
  obtain ⟨hEcard, hEfree⟩ := cyclic_ap_free_embedding hk hN hp hlow hA hfree
  refine ⟨p, hp, hlow, by linarith, A.image (fun x : ℕ => (x : ZMod p)), hEcard.trans hrcard.symm, hEfree⟩

lemma two_littleO :
    (fun N : ℕ => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ)) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
      have hp : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact fun h => (div_pos (zero_lt_one.trans hp) (Real.log_pos hp)).ne' h |>.elim
    · simpa only [one_div, inv_div] using hlog
  apply IsBigO.trans_isLittleO _ hc
  apply IsBigO.of_bound 1
  exact Eventually.of_forall fun N => by
    simpa using (show (r 2 N : ℝ) ≤ 1 by exact_mod_cast (r_two_le_one N))

theorem main : H1 → H2 → type_of% @Erdos142.erdos_142.variants.lower := by
  intro h3 hge4 k hk
  by_cases hk2 : k = 2
  · subst hk2
    exact two_littleO
  · have hk3 : 3 ≤ k := by omega
    apply IsLittleO.of_bound
    intro ε hε
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let ε' : ℝ := ε / (2 * (k : ℝ))
    have hε' : 0 < ε' := by positivity
    have hP₀ : ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
        ∀ E : Finset (ZMod p),
          (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E) →
          (E.card : ℝ) ≤ ε' * ((p : ℝ) / Real.log (p : ℝ)) := by
      by_cases hkeq3 : k = 3
      · subst hkeq3
        exact h3 ε' hε'
      · exact hge4 k (by omega) ε' hε'
    obtain ⟨P₀, hbound⟩ := hP₀
    filter_upwards [eventually_ge_atTop (max P₀ 2)] with N hN
    have hN2 : 2 ≤ N := (le_max_right P₀ 2).trans hN
    have hNP0 : P₀ ≤ N := (le_max_left P₀ 2).trans hN
    obtain ⟨p, hp, hlow, hhigh, E, hEcard, hEfree⟩ := exists_cyclic_ap_free_of_r (N := N) hk (by omega)
    have hp_ge_N : N ≤ p := by nlinarith
    have hp_ge_P0 : P₀ ≤ p := hNP0.trans hp_ge_N
    have hE_le := hbound p hp hp_ge_P0 E hEfree
    rw [hEcard] at hE_le
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (zero_lt_one.trans hN_gt1) (by exact_mod_cast hp_ge_N)
    have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlogN_pos hlog_le
    have hp_le_real : (p : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) := by exact_mod_cast hhigh
    have hratio : (p : ℝ) / Real.log (p : ℝ) ≤ 2 * (k : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
      have h1 : (p : ℝ) / Real.log (p : ℝ) ≤ (p : ℝ) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg p) hlogN_pos hlog_le
      have h2 : (p : ℝ) / Real.log (N : ℝ) ≤ (2 * (k : ℝ) * (N : ℝ)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hp_le_real hlogN_pos.le
      have h3 : (2 * (k : ℝ) * (N : ℝ)) / Real.log (N : ℝ) =
          2 * (k : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by ring
      exact h1.trans (h2.trans h3.le)
    have hr_bound : (r k N : ℝ) ≤ ε * ((N : ℝ) / Real.log (N : ℝ)) := by
      have hmul := hE_le.trans (mul_le_mul_of_nonneg_left hratio hε'.le)
      have hcancel : ε' * (2 * (k : ℝ) * ((N : ℝ) / Real.log (N : ℝ))) =
          ε * ((N : ℝ) / Real.log (N : ℝ)) := by
        dsimp [ε']
        have h2kne : 2 * (k : ℝ) ≠ 0 := by positivity
        field_simp [h2kne]
      linarith
    have hdiv_nn : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := div_nonneg (Nat.cast_nonneg N) hlogN_pos.le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hdiv_nn]
    exact hr_bound

end OMA.R_Erdos142_erdos_142_variants_lower_R14
