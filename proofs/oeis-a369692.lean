import OMAStatements.S_oeis_a369692
-- Credit: @devallibus


namespace OeisA369692UB

open OMA.S_oeis_a369692

lemma grid_adj {N : ℕ} {u v : Fin N × Fin N} :
    (grid N).Adj u v ↔
      ((u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1) ∧ u.2 = v.2) ∨
      ((u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1) ∧ u.1 = v.1) := by
  simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]

def IsCDS (N : ℕ) (S : Finset (Fin N × Fin N)) : Prop :=
  (∀ v, v ∈ S ∨ ∃ u ∈ S, (grid N).Adj u v) ∧
  ((grid N).induce (S : Set (Fin N × Fin N))).Connected

lemma a_le_of_isCDS {N : ℕ} {S : Finset (Fin N × Fin N)} (h : IsCDS N S) :
    a N ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, h.1, h.2⟩

lemma induce_connected_of_potential {N : ℕ} (S : Finset (Fin N × Fin N))
    (v0 : Fin N × Fin N) (hv0 : v0 ∈ S) (μ : Fin N × Fin N → ℕ)
    (hstep : ∀ u ∈ S, u = v0 ∨ ∃ w ∈ S, (grid N).Adj w u ∧ μ w < μ u) :
    ((grid N).induce (S : Set (Fin N × Fin N))).Connected := by
  have hreach : ∀ k : ℕ, ∀ u : Fin N × Fin N, (hu : u ∈ S) → μ u ≤ k →
      ((grid N).induce (S : Set (Fin N × Fin N))).Reachable ⟨v0, hv0⟩ ⟨u, hu⟩ := by
    intro k
    induction k with
    | zero =>
      intro u hu hμ
      rcases hstep u hu with rfl | ⟨w, _, _, hlt⟩
      · exact SimpleGraph.Reachable.refl _
      · omega
    | succ k ih =>
      intro u hu hμ
      rcases hstep u hu with rfl | ⟨w, hw, hadj, hlt⟩
      · exact SimpleGraph.Reachable.refl _
      · have hrw := ih w hw (by omega)
        have hadj' : ((grid N).induce (S : Set (Fin N × Fin N))).Adj ⟨w, hw⟩ ⟨u, hu⟩ := hadj
        exact hrw.trans hadj'.reachable
  have : Nonempty (S : Set (Fin N × Fin N)) := ⟨⟨v0, hv0⟩⟩
  exact ⟨fun x y => (hreach (μ x.1) x.1 x.2 le_rfl).symm.trans (hreach (μ y.1) y.1 y.2 le_rfl)⟩

def pot11 {N : ℕ} (u : Fin N × Fin N) : ℕ :=
  (if u.1.1 = 0 then 1 else u.1.1 - 1) + (if u.2.1 = 0 then 1 else u.2.1 - 1)

def finEq (N a : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun x => x.1 = a)

@[simp] lemma mem_finEq {N a : ℕ} {x : Fin N} : x ∈ finEq N a ↔ x.1 = a := by
  simp [finEq]

lemma card_finEq {N a : ℕ} (ha : a < N) : (finEq N a).card = 1 := by
  have heq : finEq N a = {⟨a, ha⟩} := by ext x; simp [finEq, Fin.ext_iff]
  rw [heq, Finset.card_singleton]

def finGe (N a : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun x => a ≤ x.1)

@[simp] lemma mem_finGe {N a : ℕ} {x : Fin N} : x ∈ finGe N a ↔ a ≤ x.1 := by
  simp [finGe]

lemma card_finGe {N a : ℕ} (ha : a ≤ N) : (finGe N a).card = N - a := by
  let f : Fin (N - a) → Fin N := fun k => ⟨k.1 + a, by omega⟩
  have hf : Function.Injective f := fun x y h => by simp [f, Fin.ext_iff] at h; ext; omega
  have heq : finGe N a = Finset.univ.image f := by
    ext x; simp only [finGe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro hx; refine ⟨⟨x.1 - a, by have := x.2; omega⟩, ?_⟩; ext; dsimp; omega
    · rintro ⟨k, rfl⟩; dsimp; omega
  rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

def finMod3All (n : ℕ) : Finset (Fin (3 * n)) :=
  Finset.univ.filter (fun r => r.1 % 3 = 1)

@[simp] lemma mem_finMod3All {n : ℕ} {r : Fin (3 * n)} : r ∈ finMod3All n ↔ r.1 % 3 = 1 := by
  simp [finMod3All]

lemma card_finMod3All (n : ℕ) : (finMod3All n).card = n := by
  let f : Fin n → Fin (3 * n) := fun j => ⟨3 * j.1 + 1, by omega⟩
  have hf : Function.Injective f := fun a b h => by simp [f, Fin.ext_iff] at h; ext; omega
  have heq : finMod3All n = Finset.univ.image f := by
    ext r; simp only [finMod3All, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro hr; refine ⟨⟨r.1 / 3, by have := r.2; omega⟩, ?_⟩; ext; dsimp; omega
    · rintro ⟨j, rfl⟩; dsimp; omega
  rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

def finMod3Mid (N B : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun x => 4 ≤ x.1 ∧ x.1 ≤ B ∧ x.1 % 3 = 1)

@[simp] lemma mem_finMod3Mid {N B : ℕ} {x : Fin N} :
    x ∈ finMod3Mid N B ↔ 4 ≤ x.1 ∧ x.1 ≤ B ∧ x.1 % 3 = 1 := by
  simp [finMod3Mid]

lemma card_finMod3Mid {N k : ℕ} (hN : 3 * k + 1 < N) :
    (finMod3Mid N (3 * k + 1)).card = k := by
  let f : Fin k → Fin N := fun j => ⟨3 * j.1 + 4, by omega⟩
  have hf : Function.Injective f := fun a b h => by simp [f, Fin.ext_iff] at h; ext; omega
  have heq : finMod3Mid N (3 * k + 1) = Finset.univ.image f := by
    ext x; simp only [finMod3Mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨(x.1 - 4) / 3, by omega⟩, ?_⟩; ext; dsimp; omega
    · rintro ⟨j, rfl⟩; dsimp; have := j.2; omega
  rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

def setUB0 (n : ℕ) : Finset (Fin (3 * n) × Fin (3 * n)) :=
  (Finset.univ ×ˢ finEq (3 * n) 1) ∪ (finMod3All n ×ˢ finGe (3 * n) 2)

lemma ub_3n (n : ℕ) (hn : 2 ≤ n) : a (3 * n) ≤ n * (3 * n + 1) := by
  let S := setUB0 n
  have hmem : ∀ v : Fin (3 * n) × Fin (3 * n), v ∈ S ↔ v.2.1 = 1 ∨ (v.1.1 % 3 = 1 ∧ 2 ≤ v.2.1) := by
    intro v; simp [S, setUB0]
  have hcard : S.card = n * (3 * n + 1) := by
    dsimp [S, setUB0]
    have hd : Disjoint (Finset.univ ×ˢ finEq (3 * n) 1) (finMod3All n ×ˢ finGe (3 * n) 2) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_product, mem_finEq, mem_finGe] at h1 h2; omega
    rw [Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product,
        Finset.card_univ, Fintype.card_fin, card_finEq (by omega),
        card_finMod3All n, card_finGe (by omega)]
    have hge : 2 ≤ 3 * n := by omega
    simp only [mul_one]
    zify [hge]; ring
  rw [← hcard]
  apply a_le_of_isCDS
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hc : v.2.1 ≤ 2
    · by_cases hc1 : v.2.1 = 1
      · left; rw [hmem]; exact Or.inl hc1
      · right; refine ⟨(v.1, ⟨1, by omega⟩), ?_, ?_⟩
        · rw [hmem]; exact Or.inl rfl
        · rw [grid_adj]; right; exact ⟨by dsimp; omega, rfl⟩
    · by_cases hr1 : v.1.1 % 3 = 1
      · left; rw [hmem]; exact Or.inr ⟨hr1, by omega⟩
      · right
        by_cases hr0 : v.1.1 % 3 = 0
        · refine ⟨(⟨v.1.1 + 1, by have := v.1.2; omega⟩, v.2), ?_, ?_⟩
          · rw [hmem]; dsimp; exact Or.inr ⟨by omega, by omega⟩
          · rw [grid_adj]; left; exact ⟨Or.inr (by dsimp), rfl⟩
        · refine ⟨(⟨v.1.1 - 1, by have := v.1.2; omega⟩, v.2), ?_, ?_⟩
          · rw [hmem]; dsimp; exact Or.inr ⟨by omega, by omega⟩
          · rw [grid_adj]; left; exact ⟨Or.inl (by dsimp; omega), rfl⟩
  · let v0 : Fin (3 * n) × Fin (3 * n) := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have hv0 : v0 ∈ S := by rw [hmem]; exact Or.inl rfl
    refine induce_connected_of_potential S v0 hv0 pot11 (fun u hu => ?_)
    rw [hmem] at hu
    rcases hu with hc1 | ⟨hr1, hc2⟩
    · by_cases hr_eq1 : u.1.1 = 1
      · left; ext; exact hr_eq1; exact hc1
      · right
        by_cases hr0 : u.1.1 = 0
        · refine ⟨v0, hv0, ?_, ?_⟩
          · rw [grid_adj]; left; exact ⟨Or.inr (by dsimp [v0]; omega), Fin.ext (by dsimp [v0]; omega)⟩
          · unfold pot11; dsimp [v0]; simp [hr0, hc1]
        · refine ⟨(⟨u.1.1 - 1, by have := u.1.2; omega⟩, ⟨1, by omega⟩), ?_, ?_, ?_⟩
          · rw [hmem]; exact Or.inl rfl
          · rw [grid_adj]; left; exact ⟨Or.inl (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
          · unfold pot11; dsimp; have : u.1.1 - 1 ≠ 0 := by omega
            simp [hr0, hc1, this]; omega
    · right
      refine ⟨(u.1, ⟨u.2.1 - 1, by have := u.2.2; omega⟩), ?_, ?_, ?_⟩
      · rw [hmem]; dsimp
        by_cases hp : u.2.1 - 1 = 1
        · exact Or.inl hp
        · exact Or.inr ⟨hr1, by omega⟩
      · rw [grid_adj]; right; exact ⟨Or.inl (by dsimp; omega), rfl⟩
      · unfold pot11; dsimp
        have h1 : u.2.1 ≠ 0 := by omega
        have h2 : u.2.1 - 1 ≠ 0 := by omega
        simp [h1, h2]; omega

def setUB1 (n : ℕ) : Finset (Fin (3 * n - 2) × Fin (3 * n - 2)) :=
  let N := 3 * n - 2
  (((Finset.univ ×ˢ finEq N 1 ∪ (finEq N 1 ×ˢ finGe N 2)) ∪
    (finGe N 2 ×ˢ finMod3Mid N (3 * (n - 2) + 1))) ∪
   (finMod3Mid N (3 * (n - 2) + 1) ×ˢ finGe N (N - 2))) ∪
  (finEq N (N - 1) ×ˢ finEq N (N - 2))

lemma ub_3n_sub_2 (n : ℕ) (hn : 2 ≤ n) : a (3 * n - 2) ≤ (n - 1) * (3 * n + 1) := by
  let N := 3 * n - 2
  have hN : 4 ≤ N := by dsimp [N]; omega
  let S := setUB1 n
  have hmem : ∀ v : Fin N × Fin N, v ∈ S ↔
      v.2.1 = 1 ∨
      (v.1.1 = 1 ∧ 2 ≤ v.2.1) ∨
      (2 ≤ v.1.1 ∧ 4 ≤ v.2.1 ∧ v.2.1 ≤ 3 * (n - 2) + 1 ∧ v.2.1 % 3 = 1) ∨
      ((4 ≤ v.1.1 ∧ v.1.1 ≤ 3 * (n - 2) + 1 ∧ v.1.1 % 3 = 1) ∧ N - 2 ≤ v.2.1) ∨
      (v.1.1 = N - 1 ∧ v.2.1 = N - 2) := by
    intro v
    simp only [S, setUB1, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
      mem_finEq, mem_finGe, mem_finMod3Mid, true_and]
    tauto
  have hcard : S.card = (n - 1) * (3 * n + 1) := by
    let A1 : Finset (Fin N × Fin N) := Finset.univ ×ˢ finEq N 1
    let A2 : Finset (Fin N × Fin N) := finEq N 1 ×ˢ finGe N 2
    let A3 : Finset (Fin N × Fin N) := finGe N 2 ×ˢ finMod3Mid N (3 * (n - 2) + 1)
    let A4 : Finset (Fin N × Fin N) := finMod3Mid N (3 * (n - 2) + 1) ×ˢ finGe N (N - 2)
    let A5 : Finset (Fin N × Fin N) := finEq N (N - 1) ×ˢ finEq N (N - 2)
    change ((((A1 ∪ A2) ∪ A3) ∪ A4) ∪ A5).card = _
    have hd12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro v a b
      simp only [A1, A2, Finset.mem_product, mem_finEq, mem_finGe] at a b; omega
    have hd123 : Disjoint (A1 ∪ A2) A3 := by
      rw [Finset.disjoint_left]; intro v a b
      simp only [A1, A2, A3, Finset.mem_union, Finset.mem_product, mem_finEq, mem_finGe, mem_finMod3Mid] at a b; omega
    have hd1234 : Disjoint ((A1 ∪ A2) ∪ A3) A4 := by
      rw [Finset.disjoint_left]; intro v a b
      simp only [A1, A2, A3, A4, Finset.mem_union, Finset.mem_product, mem_finEq, mem_finGe, mem_finMod3Mid] at a b
      dsimp [N] at *; omega
    have hd12345 : Disjoint (((A1 ∪ A2) ∪ A3) ∪ A4) A5 := by
      rw [Finset.disjoint_left]; intro v a b
      simp only [A1, A2, A3, A4, A5, Finset.mem_union, Finset.mem_product, mem_finEq, mem_finGe, mem_finMod3Mid] at a b
      dsimp [N] at *; omega
    rw [Finset.card_union_of_disjoint hd12345, Finset.card_union_of_disjoint hd1234,
        Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    have hc1 : A1.card = N := by simp [A1, card_finEq (by omega : 1 < N), Fintype.card_fin]
    have hc2 : A2.card = N - 2 := by simp [A2, card_finEq (by omega : 1 < N), card_finGe (by omega : 2 ≤ N)]
    have hc3 : A3.card = (N - 2) * (n - 2) := by
      simp [A3, card_finGe (by omega : 2 ≤ N), card_finMod3Mid (by dsimp [N]; omega : 3 * (n - 2) + 1 < N)]
    have hc4 : A4.card = (n - 2) * (N - (N - 2)) := by
      simp [A4, card_finGe (by omega : N - 2 ≤ N), card_finMod3Mid (by dsimp [N]; omega : 3 * (n - 2) + 1 < N)]
    have hc5 : A5.card = 1 := by
      simp [A5, card_finEq (by omega : N - 1 < N), card_finEq (by omega : N - 2 < N)]
    rw [hc1, hc2, hc3, hc4, hc5]
    have hsub1 : N - (N - 2) = 2 := by omega
    have hsub2 : N - 2 = 3 * n - 4 := by dsimp [N]; omega
    rw [hsub1, hsub2]
    dsimp [N]
    have h1 : 2 ≤ 3 * n := by omega
    have h2 : 4 ≤ 3 * n := by omega
    have h3 : 1 ≤ n := by omega
    zify [h1, h2, h3, hn]; ring
  rw [← hcard]
  apply a_le_of_isCDS
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hc2 : v.2.1 ≤ 2
    · by_cases hc1 : v.2.1 = 1
      · left; rw [hmem]; exact Or.inl hc1
      · right; refine ⟨(v.1, ⟨1, by omega⟩), ?_, ?_⟩
        · rw [hmem]; exact Or.inl rfl
        · rw [grid_adj]; right; exact ⟨by dsimp; omega, rfl⟩
    · by_cases hr2 : v.1.1 ≤ 2
      · by_cases hr1 : v.1.1 = 1
        · left; rw [hmem]; exact Or.inr (Or.inl ⟨hr1, by omega⟩)
        · right; refine ⟨(⟨1, by omega⟩, v.2), ?_, ?_⟩
          · rw [hmem]; dsimp; exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · rw [grid_adj]; left; exact ⟨by dsimp; omega, rfl⟩
      · by_cases hc_mid : v.2.1 ≤ N - 2
        · by_cases hcm1 : v.2.1 % 3 = 1
          · left; rw [hmem]; right; right; left
            refine ⟨by omega, by omega, ?_, hcm1⟩
            dsimp [N] at *; omega
          · right
            by_cases hcm0 : v.2.1 % 3 = 0
            · refine ⟨(v.1, ⟨v.2.1 + 1, by dsimp [N] at *; omega⟩), ?_, ?_⟩
              · rw [hmem]; right; right; left; dsimp; refine ⟨by omega, by omega, ?_, by omega⟩
                dsimp [N] at *; omega
              · rw [grid_adj]; right; exact ⟨Or.inr (by dsimp), rfl⟩
            · refine ⟨(v.1, ⟨v.2.1 - 1, by have := v.2.2; omega⟩), ?_, ?_⟩
              · rw [hmem]; right; right; left; dsimp; refine ⟨by omega, by omega, ?_, by omega⟩
                dsimp [N] at *; omega
              · rw [grid_adj]; right; exact ⟨Or.inl (by dsimp; omega), rfl⟩
        · have hc_last : v.2.1 = N - 1 := by have := v.2.2; omega
          by_cases hr_last : v.1.1 = N - 1
          · right; refine ⟨(⟨N - 1, by omega⟩, ⟨N - 2, by omega⟩), ?_, ?_⟩
            · rw [hmem]; right; right; right; right; exact ⟨rfl, rfl⟩
            · rw [grid_adj]; right; exact ⟨Or.inl (by dsimp; omega), Fin.ext hr_last.symm⟩
          · by_cases hrm1 : v.1.1 % 3 = 1
            · left; rw [hmem]; right; right; right; left
              refine ⟨⟨by omega, ?_, hrm1⟩, by omega⟩
              have := v.1.2; dsimp [N] at *; omega
            · right
              by_cases hrm0 : v.1.1 % 3 = 0
              · refine ⟨(⟨v.1.1 + 1, by have := v.1.2; omega⟩, v.2), ?_, ?_⟩
                · rw [hmem]; right; right; right; left; dsimp
                  refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
                  have := v.1.2; dsimp [N] at *; omega
                · rw [grid_adj]; left; exact ⟨Or.inr (by dsimp), rfl⟩
              · refine ⟨(⟨v.1.1 - 1, by have := v.1.2; omega⟩, v.2), ?_, ?_⟩
                · rw [hmem]; right; right; right; left; dsimp
                  refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
                  have := v.1.2; dsimp [N] at *; omega
                · rw [grid_adj]; left; exact ⟨Or.inl (by dsimp; omega), rfl⟩
  · let v0 : Fin N × Fin N := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have hv0 : v0 ∈ S := by rw [hmem]; exact Or.inl rfl
    refine induce_connected_of_potential S v0 hv0 pot11 (fun u hu => ?_)
    rw [hmem] at hu
    rcases hu with hc1 | ⟨hr1, hc2⟩ | ⟨hr2, hc4, hcB, hcm⟩ | ⟨⟨hr4, hrB, hrm⟩, hcN2⟩ | ⟨hrN1, hcN2⟩
    · by_cases hr_eq1 : u.1.1 = 1
      · left; ext; exact hr_eq1; exact hc1
      · right
        by_cases hr0 : u.1.1 = 0
        · refine ⟨v0, hv0, ?_, ?_⟩
          · rw [grid_adj]; left; exact ⟨Or.inr (by dsimp [v0]; omega), Fin.ext (by dsimp [v0]; omega)⟩
          · unfold pot11; dsimp [v0]; simp [hr0, hc1]
        · refine ⟨(⟨u.1.1 - 1, by have := u.1.2; omega⟩, ⟨1, by omega⟩), ?_, ?_, ?_⟩
          · rw [hmem]; exact Or.inl rfl
          · rw [grid_adj]; left; exact ⟨Or.inl (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
          · unfold pot11; dsimp; have : u.1.1 - 1 ≠ 0 := by omega
            simp [hr0, hc1, this]; omega
    · right
      refine ⟨(u.1, ⟨u.2.1 - 1, by have := u.2.2; omega⟩), ?_, ?_, ?_⟩
      · rw [hmem]; dsimp
        by_cases hp : u.2.1 - 1 = 1
        · exact Or.inl hp
        · exact Or.inr (Or.inl ⟨hr1, by omega⟩)
      · rw [grid_adj]; right; exact ⟨Or.inl (by dsimp; omega), rfl⟩
      · unfold pot11; dsimp
        have h1 : u.2.1 ≠ 0 := by omega
        have h2 : u.2.1 - 1 ≠ 0 := by omega
        simp [h1, h2]; omega
    · right
      refine ⟨(⟨u.1.1 - 1, by have := u.1.2; omega⟩, u.2), ?_, ?_, ?_⟩
      · rw [hmem]; dsimp
        by_cases hp : u.1.1 - 1 = 1
        · exact Or.inr (Or.inl ⟨hp, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hc4, hcB, hcm⟩))
      · rw [grid_adj]; left; exact ⟨Or.inl (by dsimp; omega), rfl⟩
      · unfold pot11; dsimp
        have h1 : u.1.1 ≠ 0 := by omega
        have h2 : u.1.1 - 1 ≠ 0 := by omega
        simp [h1, h2]; omega
    · right
      refine ⟨(u.1, ⟨u.2.1 - 1, by have := u.2.2; omega⟩), ?_, ?_, ?_⟩
      · rw [hmem]; dsimp
        by_cases hp : u.2.1 - 1 = N - 3
        · right; right; left
          refine ⟨by omega, ?_, ?_, ?_⟩ <;> (dsimp [N] at *; omega)
        · right; right; right; left
          exact ⟨⟨hr4, hrB, hrm⟩, by omega⟩
      · rw [grid_adj]; right; exact ⟨Or.inl (by dsimp; omega), rfl⟩
      · unfold pot11; dsimp
        have h1 : u.2.1 ≠ 0 := by omega
        have h2 : u.2.1 - 1 ≠ 0 := by omega
        simp [h1, h2]; omega
    · right
      refine ⟨(u.1, ⟨N - 3, by omega⟩), ?_, ?_, ?_⟩
      · rw [hmem]; dsimp
        by_cases hn2 : n = 2
        · left; dsimp [N]; omega
        · right; right; left
          refine ⟨by omega, ?_, ?_, ?_⟩ <;> (dsimp [N]; omega)
      · rw [grid_adj]; right; exact ⟨Or.inl (by dsimp; omega), rfl⟩
      · unfold pot11; dsimp
        have h1 : u.2.1 ≠ 0 := by omega
        have h2 : N - 3 ≠ 0 := by omega
        simp [h1, h2]; omega

def setUB2 (n : ℕ) : Finset (Fin (3 * n - 1) × Fin (3 * n - 1)) :=
  let N := 3 * n - 1
  (((Finset.univ ×ˢ finEq N 1 ∪ (finEq N 1 ×ˢ finGe N 2)) ∪
    (finGe N 2 ×ˢ finMod3Mid N (3 * (n - 2) + 1))) ∪
   (finMod3Mid N (3 * (n - 2) + 1) ×ˢ finGe N (N - 3))) ∪
  (finEq N (N - 1) ×ˢ finGe N (N - 3))

lemma ub_3n_sub_1 (n : ℕ) (hn : 2 ≤ n) : a (3 * n - 1) ≤ 3 * n ^ 2 - 1 := by
  let N := 3 * n - 1
  have hN : 5 ≤ N := by dsimp [N]; omega
  let S := setUB2 n
  have hmem : ∀ v : Fin N × Fin N, v ∈ S ↔
      v.2.1 = 1 ∨
      (v.1.1 = 1 ∧ 2 ≤ v.2.1) ∨
      (2 ≤ v.1.1 ∧ 4 ≤ v.2.1 ∧ v.2.1 ≤ 3 * (n - 2) + 1 ∧ v.2.1 % 3 = 1) ∨
      ((4 ≤ v.1.1 ∧ v.1.1 ≤ 3 * (n - 2) + 1 ∧ v.1.1 % 3 = 1) ∧ N - 3 ≤ v.2.1) ∨
      (v.1.1 = N - 1 ∧ N - 3 ≤ v.2.1) := by
    intro v
    simp only [S, setUB2, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
      mem_finEq, mem_finGe, mem_finMod3Mid, true_and]
    tauto
  have hcard : S.card = 3 * n ^ 2 - 1 := by
    let A1 : Finset (Fin N × Fin N) := Finset.univ ×ˢ finEq N 1
    let A2 : Finset (Fin N × Fin N) := finEq N 1 ×ˢ finGe N 2
    let A3 : Finset (Fin N × Fin N) := finGe N 2 ×ˢ finMod3Mid N (3 * (n - 2) + 1)
    let A4 : Finset (Fin N × Fin N) := finMod3Mid N (3 * (n - 2) + 1) ×ˢ finGe N (N - 3)
    let A5 : Finset (Fin N × Fin N) := finEq N (N - 1) ×ˢ finGe N (N - 3)
    change ((((A1 ∪ A2) ∪ A3) ∪ A4) ∪ A5).card = _
    have hd12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro v a b
      simp only [A1, A2, Finset.mem_product, mem_finEq, mem_finGe] at a b; omega
    have hd123 : Disjoint (A1 ∪ A2) A3 := by
      rw [Finset.disjoint_left]; intro v a b
      simp only [A1, A2, A3, Finset.mem_union, Finset.mem_product, mem_finEq, mem_finGe, mem_finMod3Mid] at a b; omega
    have hd1234 : Disjoint ((A1 ∪ A2) ∪ A3) A4 := by
      rw [Finset.disjoint_left]; intro v a b
      simp only [A1, A2, A3, A4, Finset.mem_union, Finset.mem_product, mem_finEq, mem_finGe, mem_finMod3Mid] at a b
      dsimp [N] at *; omega
    have hd12345 : Disjoint (((A1 ∪ A2) ∪ A3) ∪ A4) A5 := by
      rw [Finset.disjoint_left]; intro v a b
      simp only [A1, A2, A3, A4, A5, Finset.mem_union, Finset.mem_product, mem_finEq, mem_finGe, mem_finMod3Mid] at a b
      dsimp [N] at *; omega
    rw [Finset.card_union_of_disjoint hd12345, Finset.card_union_of_disjoint hd1234,
        Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    have hc1 : A1.card = N := by simp [A1, card_finEq (by omega : 1 < N), Fintype.card_fin]
    have hc2 : A2.card = N - 2 := by simp [A2, card_finEq (by omega : 1 < N), card_finGe (by omega : 2 ≤ N)]
    have hc3 : A3.card = (N - 2) * (n - 2) := by
      simp [A3, card_finGe (by omega : 2 ≤ N), card_finMod3Mid (by dsimp [N]; omega : 3 * (n - 2) + 1 < N)]
    have hc4 : A4.card = (n - 2) * (N - (N - 3)) := by
      simp [A4, card_finGe (by omega : N - 3 ≤ N), card_finMod3Mid (by dsimp [N]; omega : 3 * (n - 2) + 1 < N)]
    have hc5 : A5.card = N - (N - 3) := by
      simp [A5, card_finEq (by omega : N - 1 < N), card_finGe (by omega : N - 3 ≤ N)]
    rw [hc1, hc2, hc3, hc4, hc5]
    have hsub1 : N - (N - 3) = 3 := by omega
    have hsub2 : N - 2 = 3 * n - 3 := by dsimp [N]; omega
    rw [hsub1, hsub2]
    dsimp [N]
    have h1 : 1 ≤ 3 * n := by omega
    have h2 : 3 ≤ 3 * n := by omega
    have h3 : 1 ≤ 3 * n ^ 2 := by nlinarith
    zify [h1, h2, h3, hn]; ring
  rw [← hcard]
  apply a_le_of_isCDS
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hc2 : v.2.1 ≤ 2
    · by_cases hc1 : v.2.1 = 1
      · left; rw [hmem]; exact Or.inl hc1
      · right; refine ⟨(v.1, ⟨1, by omega⟩), ?_, ?_⟩
        · rw [hmem]; exact Or.inl rfl
        · rw [grid_adj]; right; exact ⟨by dsimp; omega, rfl⟩
    · by_cases hr2 : v.1.1 ≤ 2
      · by_cases hr1 : v.1.1 = 1
        · left; rw [hmem]; exact Or.inr (Or.inl ⟨hr1, by omega⟩)
        · right; refine ⟨(⟨1, by omega⟩, v.2), ?_, ?_⟩
          · rw [hmem]; dsimp; exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · rw [grid_adj]; left; exact ⟨by dsimp; omega, rfl⟩
      · by_cases hc_mid : v.2.1 ≤ N - 3
        · by_cases hcm1 : v.2.1 % 3 = 1
          · left; rw [hmem]; right; right; left
            refine ⟨by omega, by omega, ?_, hcm1⟩
            dsimp [N] at *; omega
          · right
            by_cases hcm0 : v.2.1 % 3 = 0
            · refine ⟨(v.1, ⟨v.2.1 + 1, by dsimp [N] at *; omega⟩), ?_, ?_⟩
              · rw [hmem]; right; right; left; dsimp; refine ⟨by omega, by omega, ?_, by omega⟩
                dsimp [N] at *; omega
              · rw [grid_adj]; right; exact ⟨Or.inr (by dsimp), rfl⟩
            · refine ⟨(v.1, ⟨v.2.1 - 1, by have := v.2.2; omega⟩), ?_, ?_⟩
              · rw [hmem]; right; right; left; dsimp; refine ⟨by omega, by omega, ?_, by omega⟩
                dsimp [N] at *; omega
              · rw [grid_adj]; right; exact ⟨Or.inl (by dsimp; omega), rfl⟩
        · by_cases hr_end : N - 2 ≤ v.1.1
          · by_cases hr_last : v.1.1 = N - 1
            · left; rw [hmem]; right; right; right; right; exact ⟨hr_last, by omega⟩
            · right; refine ⟨(⟨N - 1, by omega⟩, v.2), ?_, ?_⟩
              · rw [hmem]; dsimp; right; right; right; right; exact ⟨rfl, by omega⟩
              · rw [grid_adj]; left; exact ⟨Or.inr (by dsimp; have := v.1.2; omega), rfl⟩
          · by_cases hrm1 : v.1.1 % 3 = 1
            · left; rw [hmem]; right; right; right; left
              refine ⟨⟨by omega, ?_, hrm1⟩, by omega⟩
              dsimp [N] at *; omega
            · right
              by_cases hrm0 : v.1.1 % 3 = 0
              · refine ⟨(⟨v.1.1 + 1, by have := v.1.2; omega⟩, v.2), ?_, ?_⟩
                · rw [hmem]; right; right; right; left; dsimp
                  refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
                  dsimp [N] at *; omega
                · rw [grid_adj]; left; exact ⟨Or.inr (by dsimp), rfl⟩
              · refine ⟨(⟨v.1.1 - 1, by have := v.1.2; omega⟩, v.2), ?_, ?_⟩
                · rw [hmem]; right; right; right; left; dsimp
                  refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
                  dsimp [N] at *; omega
                · rw [grid_adj]; left; exact ⟨Or.inl (by dsimp; omega), rfl⟩
  · let v0 : Fin N × Fin N := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have hv0 : v0 ∈ S := by rw [hmem]; exact Or.inl rfl
    refine induce_connected_of_potential S v0 hv0 pot11 (fun u hu => ?_)
    rw [hmem] at hu
    rcases hu with hc1 | ⟨hr1, hc2⟩ | ⟨hr2, hc4, hcB, hcm⟩ | ⟨⟨hr4, hrB, hrm⟩, hcN3⟩ | ⟨hrN1, hcN3⟩
    · by_cases hr_eq1 : u.1.1 = 1
      · left; ext; exact hr_eq1; exact hc1
      · right
        by_cases hr0 : u.1.1 = 0
        · refine ⟨v0, hv0, ?_, ?_⟩
          · rw [grid_adj]; left; exact ⟨Or.inr (by dsimp [v0]; omega), Fin.ext (by dsimp [v0]; omega)⟩
          · unfold pot11; dsimp [v0]; simp [hr0, hc1]
        · refine ⟨(⟨u.1.1 - 1, by have := u.1.2; omega⟩, ⟨1, by omega⟩), ?_, ?_, ?_⟩
          · rw [hmem]; exact Or.inl rfl
          · rw [grid_adj]; left; exact ⟨Or.inl (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
          · unfold pot11; dsimp; have : u.1.1 - 1 ≠ 0 := by omega
            simp [hr0, hc1, this]; omega
    · right
      refine ⟨(u.1, ⟨u.2.1 - 1, by have := u.2.2; omega⟩), ?_, ?_, ?_⟩
      · rw [hmem]; dsimp
        by_cases hp : u.2.1 - 1 = 1
        · exact Or.inl hp
        · exact Or.inr (Or.inl ⟨hr1, by omega⟩)
      · rw [grid_adj]; right; exact ⟨Or.inl (by dsimp; omega), rfl⟩
      · unfold pot11; dsimp
        have h1 : u.2.1 ≠ 0 := by omega
        have h2 : u.2.1 - 1 ≠ 0 := by omega
        simp [h1, h2]; omega
    · right
      refine ⟨(⟨u.1.1 - 1, by have := u.1.2; omega⟩, u.2), ?_, ?_, ?_⟩
      · rw [hmem]; dsimp
        by_cases hp : u.1.1 - 1 = 1
        · exact Or.inr (Or.inl ⟨hp, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hc4, hcB, hcm⟩))
      · rw [grid_adj]; left; exact ⟨Or.inl (by dsimp; omega), rfl⟩
      · unfold pot11; dsimp
        have h1 : u.1.1 ≠ 0 := by omega
        have h2 : u.1.1 - 1 ≠ 0 := by omega
        simp [h1, h2]; omega
    · right
      refine ⟨(u.1, ⟨u.2.1 - 1, by have := u.2.2; omega⟩), ?_, ?_, ?_⟩
      · rw [hmem]; dsimp
        by_cases hp : u.2.1 - 1 = N - 4
        · right; right; left
          refine ⟨by omega, ?_, ?_, ?_⟩ <;> (dsimp [N] at *; omega)
        · right; right; right; left
          exact ⟨⟨hr4, hrB, hrm⟩, by omega⟩
      · rw [grid_adj]; right; exact ⟨Or.inl (by dsimp; omega), rfl⟩
      · unfold pot11; dsimp
        have h1 : u.2.1 ≠ 0 := by omega
        have h2 : u.2.1 - 1 ≠ 0 := by omega
        simp [h1, h2]; omega
    · right
      refine ⟨(u.1, ⟨u.2.1 - 1, by have := u.2.2; omega⟩), ?_, ?_, ?_⟩
      · rw [hmem]; dsimp
        by_cases hp : u.2.1 - 1 = N - 4
        · by_cases hn2 : n = 2
          · left; dsimp [N] at *; omega
          · right; right; left
            refine ⟨by omega, ?_, ?_, ?_⟩ <;> (dsimp [N] at *; omega)
        · right; right; right; right
          exact ⟨hrN1, by omega⟩
      · rw [grid_adj]; right; exact ⟨Or.inl (by dsimp; omega), rfl⟩
      · unfold pot11; dsimp
        have h1 : u.2.1 ≠ 0 := by omega
        have h2 : u.2.1 - 1 ≠ 0 := by omega
        simp [h1, h2]; omega

end OeisA369692UB


namespace OeisA369692Rect

open OMA.S_oeis_a369692

def InGrid (M N : ℕ) (z : ℕ × ℕ) : Prop :=
  1 ≤ z.1 ∧ z.1 ≤ M ∧ 1 ≤ z.2 ∧ z.2 ≤ N

instance instDecidableInGrid (M N : ℕ) : DecidablePred (InGrid M N) := by
  intro z; unfold InGrid; infer_instance

def Adj1 (u v : ℕ × ℕ) : Prop :=
  (u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
  (u.2 + 1 = v.2 ∧ u.1 = v.1) ∨ (v.2 + 1 = u.2 ∧ u.1 = v.1)

instance instDecidableAdj1 : DecidableRel Adj1 := by
  intro u v; unfold Adj1; infer_instance

lemma adj1_irrefl (u : ℕ × ℕ) : ¬ Adj1 u u := by
  unfold Adj1; omega

lemma adj1_ne {u v : ℕ × ℕ} (h : Adj1 u v) : u ≠ v := by
  rintro rfl; exact adj1_irrefl u h

lemma adj1_symm {u v : ℕ × ℕ} (h : Adj1 u v) : Adj1 v u := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr (Or.inl ⟨a, b.symm⟩)
  · exact Or.inl ⟨a, b.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨a, b.symm⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨a, b.symm⟩))

def AdjG (gplus : Bool) (u v : ℕ × ℕ) : Prop :=
  Adj1 u v ∨ (gplus = true ∧ ((u = (1, 2) ∧ v = (1, 5)) ∨ (u = (1, 5) ∧ v = (1, 2))))

instance instDecidableAdjG (gplus : Bool) : DecidableRel (AdjG gplus) := by
  intro u v; unfold AdjG; infer_instance

@[simp] lemma adjG_false {u v : ℕ × ℕ} : AdjG false u v ↔ Adj1 u v := by
  simp [AdjG]

lemma adjG_of_adj1 {gplus : Bool} {u v : ℕ × ℕ} (h : Adj1 u v) : AdjG gplus u v :=
  Or.inl h

lemma adjG_irrefl (gplus : Bool) (u : ℕ × ℕ) : ¬ AdjG gplus u u := by
  rintro (h | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
  · exact adj1_irrefl u h
  · rw [h1] at h2; injection h2; omega
  · rw [h1] at h2; injection h2; omega

lemma adjG_ne {gplus : Bool} {u v : ℕ × ℕ} (h : AdjG gplus u v) : u ≠ v := by
  rintro rfl; exact adjG_irrefl gplus u h

lemma adjG_symm {gplus : Bool} {u v : ℕ × ℕ} (h : AdjG gplus u v) : AdjG gplus v u := by
  rcases h with h1 | ⟨hg, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · exact Or.inl (adj1_symm h1)
  · exact Or.inr ⟨hg, Or.inr ⟨hv, hu⟩⟩
  · exact Or.inr ⟨hg, Or.inl ⟨hv, hu⟩⟩

def Dom1 (M N : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ z, InGrid M N z → z ∈ D ∨ ∃ u ∈ D, Adj1 u z

inductive ReachG (gplus : Bool) (D : Finset (ℕ × ℕ)) : ℕ × ℕ → ℕ × ℕ → Prop
  | refl {u} : u ∈ D → ReachG gplus D u u
  | step {u v w} : u ∈ D → AdjG gplus u v → ReachG gplus D v w → ReachG gplus D u w

lemma reachG_left_mem {gplus : Bool} {D : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (h : ReachG gplus D u v) : u ∈ D := by
  cases h with
  | refl hu => exact hu
  | step hu _ _ => exact hu

lemma reachG_right_mem {gplus : Bool} {D : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (h : ReachG gplus D u v) : v ∈ D := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

lemma reachG_trans {gplus : Bool} {D : Finset (ℕ × ℕ)} {u v w : ℕ × ℕ}
    (h1 : ReachG gplus D u v) (h2 : ReachG gplus D v w) : ReachG gplus D u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu hadj _ ih => exact ReachG.step hu hadj (ih h2)

lemma reachG_of_adj {gplus : Bool} {D : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (hu : u ∈ D) (hv : v ∈ D) (h : AdjG gplus u v) : ReachG gplus D u v :=
  ReachG.step hu h (ReachG.refl hv)

lemma reachG_symm {gplus : Bool} {D : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (h : ReachG gplus D u v) : ReachG gplus D v u := by
  induction h with
  | refl hu => exact ReachG.refl hu
  | step hu hadj hvw ih =>
    exact reachG_trans ih (reachG_of_adj (reachG_left_mem hvw) hu (adjG_symm hadj))

lemma reachG_mono {gplus : Bool} {D D' : Finset (ℕ × ℕ)} (hsub : D ⊆ D') {u v : ℕ × ℕ}
    (h : ReachG gplus D u v) : ReachG gplus D' u v := by
  induction h with
  | refl hu => exact ReachG.refl (hsub hu)
  | step hu hadj _ ih => exact ReachG.step (hsub hu) hadj ih

lemma reachG_of_false {gplus : Bool} {D : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (h : ReachG false D u v) : ReachG gplus D u v := by
  induction h with
  | refl hu => exact ReachG.refl hu
  | step hu hadj _ ih => exact ReachG.step hu (adjG_of_adj1 (adjG_false.mp hadj)) ih

def ConnG (gplus : Bool) (D : Finset (ℕ × ℕ)) : Prop :=
  D.Nonempty ∧ ∀ u ∈ D, ∀ v ∈ D, ReachG gplus D u v

lemma connG_of_anchor {gplus : Bool} {D : Finset (ℕ × ℕ)} {a : ℕ × ℕ} (ha : a ∈ D)
    (h : ∀ x ∈ D, ReachG gplus D x a) : ConnG gplus D :=
  ⟨⟨a, ha⟩, fun u hu v hv => reachG_trans (h u hu) (reachG_symm (h v hv))⟩

def CDSG (M N : ℕ) (gplus : Bool) (D : Finset (ℕ × ℕ)) : Prop :=
  (∀ z ∈ D, InGrid M N z) ∧ Dom1 M N D ∧ ConnG gplus D

def MCDSG (M N : ℕ) (gplus : Bool) (Side : Finset (ℕ × ℕ) → Prop) (D : Finset (ℕ × ℕ)) : Prop :=
  CDSG M N gplus D ∧ Side D ∧ ∀ D', CDSG M N gplus D' → Side D' → D.card ≤ D'.card

abbrev CDS1 (M N : ℕ) (D : Finset (ℕ × ℕ)) : Prop := CDSG M N false D
abbrev MCDS1 (M N : ℕ) (D : Finset (ℕ × ℕ)) : Prop := MCDSG M N false (fun _ => True) D

def toNat1 {N : ℕ} (v : Fin N × Fin N) : ℕ × ℕ := (v.1.1 + 1, v.2.1 + 1)

lemma toNat1_inj {N : ℕ} : Function.Injective (@toNat1 N) := by
  intro u v h
  simp only [toNat1, Prod.mk.injEq] at h
  ext <;> omega

lemma toNat1_inGrid {N : ℕ} (v : Fin N × Fin N) : InGrid N N (toNat1 v) := by
  unfold InGrid toNat1; dsimp
  have := v.1.2; have := v.2.2; omega

lemma grid_adj_iff_adj1 {N : ℕ} {u v : Fin N × Fin N} :
    (grid N).Adj u v ↔ Adj1 (toNat1 u) (toNat1 v) := by
  have := u.1.2; have := v.1.2; have := u.2.2; have := v.2.2
  simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Adj1, toNat1, Fin.ext_iff]
  constructor
  · rintro (⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨Or.inl (by omega), by omega⟩
    · exact Or.inl ⟨Or.inr (by omega), by omega⟩
    · exact Or.inr ⟨Or.inl (by omega), by omega⟩
    · exact Or.inr ⟨Or.inr (by omega), by omega⟩

lemma cds1_of_finset {N : ℕ} {S : Finset (Fin N × Fin N)}
    (hdom : ∀ v, v ∈ S ∨ ∃ u ∈ S, (grid N).Adj u v)
    (hconn : ((grid N).induce (S : Set (Fin N × Fin N))).Connected) :
    CDS1 N N (S.image toNat1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    exact toNat1_inGrid v
  · intro z hz
    let vf : Fin N × Fin N := (⟨z.1 - 1, by unfold InGrid at hz; omega⟩,
                               ⟨z.2 - 1, by unfold InGrid at hz; omega⟩)
    have hvf : toNat1 vf = z := by unfold toNat1; dsimp [vf]; unfold InGrid at hz; ext <;> omega
    rcases hdom vf with hmem | ⟨u, hu, hadj⟩
    · left; rw [← hvf]; exact Finset.mem_image_of_mem _ hmem
    · right; refine ⟨toNat1 u, Finset.mem_image_of_mem _ hu, ?_⟩
      rw [← hvf, ← grid_adj_iff_adj1]; exact hadj
  · obtain ⟨⟨v0, hv0⟩⟩ := hconn.nonempty
    refine ⟨⟨toNat1 v0, Finset.mem_image_of_mem _ hv0⟩, ?_⟩
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hwalk : ∀ (a b : (S : Set (Fin N × Fin N))),
        ((grid N).induce (S : Set (Fin N × Fin N))).Walk a b →
        ReachG false (S.image toNat1) (toNat1 a.1) (toNat1 b.1) := by
      intro a b w
      induction w with
      | @nil x1 => exact ReachG.refl (Finset.mem_image_of_mem _ x1.2)
      | @cons x1 x2 x3 hadj _ ih =>
        exact ReachG.step (Finset.mem_image_of_mem _ x1.2) (Or.inl (grid_adj_iff_adj1.mp hadj)) ih
    obtain ⟨w⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    exact hwalk ⟨u, hu⟩ ⟨v, hv⟩ w

lemma exists_mcds_le_a (N : ℕ) (hN : 1 ≤ N) :
    ∃ D : Finset (ℕ × ℕ), MCDS1 N N D ∧ D.card ≤ a N := by
  let U : Finset (Fin N × Fin N) := Finset.univ
  have hU_conn : ((grid N).induce (U : Set (Fin N × Fin N))).Connected := by
    let v0 : Fin N × Fin N := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hv0 : v0 ∈ U := Finset.mem_univ _
    have hreach : ∀ k : ℕ, ∀ u : Fin N × Fin N, u.1.1 + u.2.1 ≤ k →
        ((grid N).induce (U : Set (Fin N × Fin N))).Reachable ⟨v0, hv0⟩ ⟨u, Finset.mem_univ u⟩ := by
      intro k
      induction k with
      | zero =>
        intro u hk
        have heq : u = v0 := by ext <;> (dsimp [v0]; omega)
        subst heq; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro u hk
        by_cases h0 : u.1.1 + u.2.1 = 0
        · have heq : u = v0 := by ext <;> (dsimp [v0]; omega)
          subst heq; exact SimpleGraph.Reachable.refl _
        · by_cases hr : 0 < u.1.1
          · let w : Fin N × Fin N := (⟨u.1.1 - 1, by have := u.1.2; omega⟩, u.2)
            have hw := ih w (by dsimp [w]; omega)
            have hadj : ((grid N).induce (U : Set (Fin N × Fin N))).Adj ⟨w, Finset.mem_univ w⟩ ⟨u, Finset.mem_univ u⟩ := by
              change (grid N).Adj w u
              rw [grid_adj_iff_adj1]; unfold Adj1 toNat1; dsimp [w]; omega
            exact hw.trans hadj.reachable
          · let w : Fin N × Fin N := (u.1, ⟨u.2.1 - 1, by have := u.2.2; omega⟩)
            have hw := ih w (by dsimp [w]; omega)
            have hadj : ((grid N).induce (U : Set (Fin N × Fin N))).Adj ⟨w, Finset.mem_univ w⟩ ⟨u, Finset.mem_univ u⟩ := by
              change (grid N).Adj w u
              rw [grid_adj_iff_adj1]; unfold Adj1 toNat1; dsimp [w]; omega
            exact hw.trans hadj.reachable
    have : Nonempty (U : Set (Fin N × Fin N)) := ⟨⟨v0, hv0⟩⟩
    exact ⟨fun x y => (hreach _ x.1 le_rfl).symm.trans (hreach _ y.1 le_rfl)⟩
  have hne_a : {k : ℕ | ∃ S : Finset (Fin N × Fin N), S.card = k ∧
      (∀ v, v ∈ S ∨ ∃ u ∈ S, (grid N).Adj u v) ∧
      ((grid N).induce (S : Set (Fin N × Fin N))).Connected}.Nonempty :=
    ⟨U.card, U, rfl, fun v => Or.inl (Finset.mem_univ v), hU_conn⟩
  obtain ⟨S0, hS0_card, hS0_dom, hS0_conn⟩ := Nat.sInf_mem hne_a
  have hD0 : CDS1 N N (S0.image toNat1) := cds1_of_finset hS0_dom hS0_conn
  have hD0_card : (S0.image toNat1).card = a N := by
    rw [Finset.card_image_of_injective _ toNat1_inj]; exact hS0_card
  let P (k : ℕ) : Prop := ∃ D, CDS1 N N D ∧ D.card = k
  have hexP : ∃ k, P k := ⟨(S0.image toNat1).card, S0.image toNat1, hD0, rfl⟩
  classical
  obtain ⟨D_min, hDm_cds, hDm_card⟩ := Nat.find_spec hexP
  refine ⟨D_min, ⟨hDm_cds, trivial, ?_⟩, ?_⟩
  · intro D' hD' _
    rw [hDm_card]
    exact Nat.find_min' hexP ⟨D', hD', rfl⟩
  · rw [hDm_card, ← hD0_card]
    exact Nat.find_min' hexP ⟨S0.image toNat1, hD0, rfl⟩

lemma exists_min_cdsG {M N : ℕ} {gplus : Bool} {Side : Finset (ℕ × ℕ) → Prop}
    {D0 : Finset (ℕ × ℕ)} (h0 : CDSG M N gplus D0) (hs0 : Side D0) :
    ∃ D, MCDSG M N gplus Side D ∧ D.card ≤ D0.card := by
  let P (k : ℕ) : Prop := ∃ D, CDSG M N gplus D ∧ Side D ∧ D.card = k
  have hexP : ∃ k, P k := ⟨D0.card, D0, h0, hs0, rfl⟩
  classical
  obtain ⟨Dm, hcds, hs, hcard⟩ := Nat.find_spec hexP
  refine ⟨Dm, ⟨hcds, hs, fun D' hc' hs' => ?_⟩, ?_⟩
  · rw [hcard]; exact Nat.find_min' hexP ⟨D', hc', hs', rfl⟩
  · rw [hcard]; exact Nat.find_min' hexP ⟨D0, h0, hs0, rfl⟩

lemma reachG_detour {gplus : Bool} {D D' U : Finset (ℕ × ℕ)} {a : ℕ × ℕ}
    (hsub : D \ U ⊆ D')
    (hbdry : ∀ w ∈ D \ U, (∃ u ∈ U, AdjG gplus w u) → ReachG gplus D' w a)
    {x y : ℕ × ℕ} (hr : ReachG gplus D x y) (hx : x ∈ D \ U)
    (hy : y ∈ D \ U → ReachG gplus D' y a) :
    ReachG gplus D' x a := by
  induction hr with
  | refl _ => exact hy hx
  | @step u v w _ hadj hrest ih =>
    by_cases hv : v ∈ U
    · exact hbdry u hx ⟨v, hv, hadj⟩
    · have hvD : v ∈ D \ U := Finset.mem_sdiff.mpr ⟨reachG_left_mem hrest, hv⟩
      exact ReachG.step (hsub hx) hadj (ih hvD hy)

lemma mcdsG_swap {M N : ℕ} {gplus : Bool} {Side : Finset (ℕ × ℕ) → Prop}
    {D U U' : Finset (ℕ × ℕ)} {b a : ℕ × ℕ}
    (hm : MCDSG M N gplus Side D)
    (hU : U ⊆ D)
    (hcard : U'.card ≤ U.card)
    (hgrid : ∀ z ∈ U', InGrid M N z)
    (hside : Side ((D \ U) ∪ U'))
    (hdom : Dom1 M N ((D \ U) ∪ U'))
    (hb : b ∈ D \ U)
    (ha : a ∈ (D \ U) ∪ U')
    (hba : ReachG gplus ((D \ U) ∪ U') b a)
    (hU' : ∀ z ∈ U', ReachG gplus ((D \ U) ∪ U') z a)
    (hbdry : ∀ w ∈ D \ U, (∃ u ∈ U, AdjG gplus w u) → ReachG gplus ((D \ U) ∪ U') w a) :
    MCDSG M N gplus Side ((D \ U) ∪ U') ∧ ((D \ U) ∪ U').card = D.card := by
  let D' := (D \ U) ∪ U'
  have hcds' : CDSG M N gplus D' := by
    refine ⟨?_, hdom, connG_of_anchor ha ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact hm.1.1 z (Finset.sdiff_subset h1)
      · exact hgrid z h2
    · intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · have hzb : ReachG gplus D z b :=
          hm.1.2.2.2 z (Finset.sdiff_subset h1) b (Finset.sdiff_subset hb)
        exact reachG_detour Finset.subset_union_left hbdry hzb h1 (fun _ => hba)
      · exact hU' z h2
  have hle1 : D.card ≤ D'.card := hm.2.2 D' hcds' hside
  have hle2 : D'.card ≤ D.card := by
    calc D'.card ≤ (D \ U).card + U'.card := Finset.card_union_le _ _
      _ = D.card - U.card + U'.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU]
      _ ≤ D.card := by have := Finset.card_le_card hU; omega
  have heq : D'.card = D.card := by omega
  exact ⟨⟨hcds', hside, fun D'' hc'' hs'' => by rw [heq]; exact hm.2.2 D'' hc'' hs''⟩, heq⟩

lemma mcdsG_not_mem {M N : ℕ} {gplus : Bool} {Side : Finset (ℕ × ℕ) → Prop}
    {D : Finset (ℕ × ℕ)} {v b : ℕ × ℕ}
    (hm : MCDSG M N gplus Side D) (hv : v ∈ D) (hb : b ∈ D.erase v)
    (hside : Side (D.erase v))
    (hdom : Dom1 M N (D.erase v))
    (hbdry : ∀ w ∈ D.erase v, AdjG gplus w v → ReachG gplus (D.erase v) w b) :
    False := by
  have heq : D.erase v = D \ {v} := (Finset.sdiff_singleton_eq_erase v D).symm
  have hcds' : CDSG M N gplus (D.erase v) := by
    refine ⟨fun z hz => hm.1.1 z (Finset.mem_of_mem_erase hz), hdom, connG_of_anchor hb ?_⟩
    intro z hz
    have hzb : ReachG gplus D z b :=
      hm.1.2.2.2 z (Finset.mem_of_mem_erase hz) b (Finset.mem_of_mem_erase hb)
    rw [heq] at hz hb ⊢
    refine reachG_detour (fun _ h => h) (fun w hw ⟨u, hu, hadj⟩ => ?_) hzb hz (fun h => ReachG.refl h)
    rw [Finset.mem_singleton] at hu; subst hu
    rw [← heq] at hw ⊢
    exact hbdry w hw hadj
  have hle := hm.2.2 (D.erase v) hcds' hside
  have hcard := Finset.card_erase_of_mem hv
  have hpos := Finset.card_pos.mpr ⟨v, hv⟩
  omega

def swap1 (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := D.image Prod.swap

@[simp] lemma mem_swap1 {D : Finset (ℕ × ℕ)} {z : ℕ × ℕ} :
    z ∈ swap1 D ↔ (z.2, z.1) ∈ D := by
  simp only [swap1, Finset.mem_image, Prod.swap]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩; exact h
  · intro h; exact ⟨(z.2, z.1), h, by simp⟩

lemma card_swap1 (D : Finset (ℕ × ℕ)) : (swap1 D).card = D.card :=
  Finset.card_image_of_injective _ Prod.swap_injective

lemma swap1_swap1 (D : Finset (ℕ × ℕ)) : swap1 (swap1 D) = D := by
  ext ⟨x, y⟩; simp

lemma adj1_swap {u v : ℕ × ℕ} (h : Adj1 u v) : Adj1 u.swap v.swap := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr (Or.inl ⟨a, b⟩)

lemma reach1_swap1 {D : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} (h : ReachG false D u v) :
    ReachG false (swap1 D) u.swap v.swap := by
  induction h with
  | refl hu => exact ReachG.refl (Finset.mem_image_of_mem _ hu)
  | @step u1 v1 _ hu hadj _ ih =>
    exact ReachG.step (Finset.mem_image_of_mem _ hu) (Or.inl (adj1_swap (adjG_false.mp hadj))) ih

lemma cds1_swap1 {M N : ℕ} {D : Finset (ℕ × ℕ)} (h : CDS1 M N D) : CDS1 N M (swap1 D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz; have := h.1 (z.2, z.1) (mem_swap1.mp hz); unfold InGrid at *; omega
  · intro z hz
    have hz' : InGrid M N (z.2, z.1) := by unfold InGrid at *; omega
    rcases h.2.1 (z.2, z.1) hz' with hm | ⟨u, hu, hadj⟩
    · left; exact mem_swap1.mpr hm
    · right; exact ⟨u.swap, Finset.mem_image_of_mem _ hu, adj1_swap hadj⟩
  · obtain ⟨v0, hv0⟩ := h.2.2.1
    refine ⟨⟨v0.swap, Finset.mem_image_of_mem _ hv0⟩, ?_⟩
    intro x hx y hy
    have hr := h.2.2.2 (x.2, x.1) (mem_swap1.mp hx) (y.2, y.1) (mem_swap1.mp hy)
    simpa [Prod.swap] using reach1_swap1 hr

lemma mcds1_swap1 {M N : ℕ} {D : Finset (ℕ × ℕ)} (h : MCDS1 M N D) : MCDS1 N M (swap1 D) := by
  refine ⟨cds1_swap1 h.1, trivial, fun D' hD' _ => ?_⟩
  rw [card_swap1, ← card_swap1 D']
  exact h.2.2 (swap1 D') (cds1_swap1 hD') trivial

def flipPt (M : ℕ) (z : ℕ × ℕ) : ℕ × ℕ := (M + 1 - z.1, z.2)

def flip1 (M : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := D.image (flipPt M)

lemma flipPt_inv {M N : ℕ} {z : ℕ × ℕ} (hz : InGrid M N z) : flipPt M (flipPt M z) = z := by
  unfold flipPt InGrid at *; ext <;> omega

lemma mem_flip1_of_grid {M N : ℕ} {D : Finset (ℕ × ℕ)} (hD : ∀ w ∈ D, InGrid M N w)
    {z : ℕ × ℕ} (hz : InGrid M N z) :
    z ∈ flip1 M D ↔ flipPt M z ∈ D := by
  simp only [flip1, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [flipPt_inv (hD w hw)]; exact hw
  · intro hm; exact ⟨flipPt M z, hm, flipPt_inv hz⟩

lemma card_flip1 {M N : ℕ} {D : Finset (ℕ × ℕ)} (hD : ∀ w ∈ D, InGrid M N w) :
    (flip1 M D).card = D.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have := congr_arg (flipPt M) hab
  rwa [flipPt_inv (hD a ha), flipPt_inv (hD b hb)] at this

lemma adj1_flipPt {M N : ℕ} {a b : ℕ × ℕ} (ha : InGrid M N a) (hb : InGrid M N b) (h : Adj1 a b) :
    Adj1 (flipPt M a) (flipPt M b) := by
  unfold flipPt InGrid at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨by omega, h2⟩)
  · exact Or.inl ⟨by omega, h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩))

lemma reach1_flip1 {M N : ℕ} {D : Finset (ℕ × ℕ)} (hD : ∀ w ∈ D, InGrid M N w)
    {u v : ℕ × ℕ} (h : ReachG false D u v) :
    ReachG false (flip1 M D) (flipPt M u) (flipPt M v) := by
  induction h with
  | refl hu => exact ReachG.refl (Finset.mem_image_of_mem _ hu)
  | @step a b _ ha hadj hrest ih =>
    exact ReachG.step (Finset.mem_image_of_mem _ ha)
      (Or.inl (adj1_flipPt (hD a ha) (hD b (reachG_left_mem hrest)) (adjG_false.mp hadj))) ih

lemma cds1_flip1 {M N : ℕ} {D : Finset (ℕ × ℕ)} (h : CDS1 M N D) : CDS1 M N (flip1 M D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have := h.1 w hw; unfold InGrid flipPt at *; omega
  · intro z hz
    have hzf : InGrid M N (flipPt M z) := by unfold InGrid flipPt at *; omega
    rcases h.2.1 (flipPt M z) hzf with hm | ⟨u, hu, hadj⟩
    · left; exact (mem_flip1_of_grid h.1 hz).mpr hm
    · right; refine ⟨flipPt M u, Finset.mem_image_of_mem _ hu, ?_⟩
      have := adj1_flipPt (h.1 u hu) hzf hadj
      rwa [flipPt_inv hz] at this
  · obtain ⟨v0, hv0⟩ := h.2.2.1
    refine ⟨⟨flipPt M v0, Finset.mem_image_of_mem _ hv0⟩, ?_⟩
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact reach1_flip1 h.1 (h.2.2.2 u hu v hv)

lemma mcds1_flip1 {M N : ℕ} {D : Finset (ℕ × ℕ)} (h : MCDS1 M N D) : MCDS1 M N (flip1 M D) := by
  refine ⟨cds1_flip1 h.1, trivial, fun D' hD' _ => ?_⟩
  rw [card_flip1 h.1.1, ← card_flip1 hD'.1]
  exact h.2.2 (flip1 M D') (cds1_flip1 hD') trivial

def IsWalkG (gplus : Bool) (D : Finset (ℕ × ℕ)) (L : List (ℕ × ℕ)) (u v : ℕ × ℕ) : Prop :=
  L ≠ [] ∧ L.head? = some u ∧ L.getLast? = some v ∧ (∀ z ∈ L, z ∈ D) ∧ L.IsChain (AdjG gplus)

def IsPathG (gplus : Bool) (D : Finset (ℕ × ℕ)) (L : List (ℕ × ℕ)) (u v : ℕ × ℕ) : Prop :=
  IsWalkG gplus D L u v ∧ L.Nodup

lemma walkG_to_reachG {gplus : Bool} {D : Finset (ℕ × ℕ)} {L : List (ℕ × ℕ)} {u v : ℕ × ℕ}
    (hw : IsWalkG gplus D L u v) : ReachG gplus D u v := by
  obtain ⟨hne, hhead, hlast, hmem, hchain⟩ := hw
  induction L generalizing u with
  | nil => contradiction
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst a
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst v
      exact ReachG.refl (hmem u List.mem_cons_self)
    | cons b t' =>
      have hadj : AdjG gplus u b := by cases hchain with | cons_cons h _ => exact h
      have hchain' : (b :: t').IsChain (AdjG gplus) := by cases hchain with | cons_cons _ hc => exact hc
      have hlast' : (b :: t').getLast? = some v := by simpa using hlast
      exact ReachG.step (hmem u List.mem_cons_self) hadj
        (ih (by simp) rfl hlast' (fun z hz => hmem z (List.mem_cons_of_mem u hz)) hchain')

lemma reachG_to_walkG {gplus : Bool} {D : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (hr : ReachG gplus D u v) : ∃ L, IsWalkG gplus D L u v := by
  induction hr with
  | @refl a ha =>
    exact ⟨[a], by simp [IsWalkG, ha]⟩
  | @step a b c ha hadj _ ih =>
    obtain ⟨L, hne, hhead, hlast, hmem, hchain⟩ := ih
    cases L with
    | nil => contradiction
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst x
      refine ⟨a :: b :: t, by simp, rfl, by simpa using hlast, ?_, List.IsChain.cons_cons hadj hchain⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hrest
      · exact ha
      · exact hmem z hrest

lemma walkG_shorten {gplus : Bool} {D : Finset (ℕ × ℕ)} {L : List (ℕ × ℕ)} {u v : ℕ × ℕ}
    (hw : IsWalkG gplus D L u v) :
    ∃ P, IsPathG gplus D P u v ∧ P.Sublist L := by
  obtain ⟨hne, hhead, hlast, hmem, hchain⟩ := hw
  induction hlen : L.length using Nat.strong_induction_on generalizing L u with
  | h k ih =>
    subst hlen
    cases L with
    | nil => contradiction
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst a
      by_cases hat : u ∈ t
      · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem hat
        have hsub : (u :: t2).Sublist (u :: (t1 ++ u :: t2)) :=
          List.Sublist.cons u (List.sublist_append_right t1 (u :: t2))
        have hlen_lt : (u :: t2).length < (u :: (t1 ++ u :: t2)).length := by simp
        have hlast' : (u :: t2).getLast? = some v := by
          have heq : (u :: (t1 ++ u :: t2)).getLast? = (u :: t2).getLast? := by
            rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
          rwa [← heq]
        have hchain' : (u :: t2).IsChain (AdjG gplus) :=
          List.IsChain.right_of_append (List.IsChain.tail hchain)
        have hw' : IsWalkG gplus D (u :: t2) u v :=
          ⟨by simp, rfl, hlast', fun z hz => hmem z (hsub.subset hz), hchain'⟩
        obtain ⟨P, hp, hpsub⟩ := ih (u :: t2).length hlen_lt hw'.1 hw'.2.1 hw'.2.2.1 hw'.2.2.2.1 hw'.2.2.2.2 rfl
        exact ⟨P, hp, hpsub.trans hsub⟩
      · cases t with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst v
          exact ⟨[u], ⟨⟨by simp, rfl, rfl, hmem, hchain⟩, by simp⟩, List.Sublist.refl _⟩
        | cons b t' =>
          have hadj : AdjG gplus u b := by cases hchain with | cons_cons h _ => exact h
          have hchain_t : (b :: t').IsChain (AdjG gplus) := by cases hchain with | cons_cons _ hc => exact hc
          have hlast_t : (b :: t').getLast? = some v := by simpa using hlast
          have hw_t : IsWalkG gplus D (b :: t') b v :=
            ⟨by simp, rfl, hlast_t, fun z hz => hmem z (List.mem_cons_of_mem u hz), hchain_t⟩
          obtain ⟨P', ⟨hwP', hndP'⟩, hsubP'⟩ :=
            ih (b :: t').length (by simp) hw_t.1 hw_t.2.1 hw_t.2.2.1 hw_t.2.2.2.1 hw_t.2.2.2.2 rfl
          have huP' : u ∉ P' := fun hm => hat (hsubP'.subset hm)
          cases P' with
          | nil => exact absurd rfl hwP'.1
          | cons b0 rest =>
            have hb0 : b0 = b := by have := hwP'.2.1; simp at this; exact this
            rw [hb0] at hwP' hndP' hsubP' huP'
            have hw_full : IsWalkG gplus D (u :: b :: rest) u v :=
              ⟨by simp, rfl, by simpa using hwP'.2.2.1,
               fun z hz => by
                 rcases List.mem_cons.mp hz with rfl | hr
                 · exact hmem z List.mem_cons_self
                 · exact hwP'.2.2.2.1 z hr,
               List.IsChain.cons_cons hadj hwP'.2.2.2.2⟩
            exact ⟨u :: b :: rest, ⟨hw_full, List.nodup_cons.mpr ⟨huP', hndP'⟩⟩,
                   List.Sublist.cons_cons u hsubP'⟩

def irregCount (R : Finset (ℕ × ℕ)) (L : List (ℕ × ℕ)) : ℕ :=
  (L.filter (fun z => decide (z ∉ R))).length

lemma irregCount_sublist (R : Finset (ℕ × ℕ)) {L1 L2 : List (ℕ × ℕ)} (h : L1.Sublist L2) :
    irregCount R L1 ≤ irregCount R L2 :=
  (h.filter _).length_le

lemma irregCount_append (R : Finset (ℕ × ℕ)) (L1 L2 : List (ℕ × ℕ)) :
    irregCount R (L1 ++ L2) = irregCount R L1 + irregCount R L2 := by
  simp [irregCount, List.filter_append]

lemma irregCount_eq_zero_of_subset {R : Finset (ℕ × ℕ)} {L : List (ℕ × ℕ)}
    (h : ∀ z ∈ L, z ∈ R) : irregCount R L = 0 := by
  unfold irregCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro z hz; simp [h z hz]

lemma exists_min_irreg_pathG (R : Finset (ℕ × ℕ)) (gplus : Bool) (D : Finset (ℕ × ℕ))
    {u v : ℕ × ℕ} (hr : ReachG gplus D u v) :
    ∃ P, IsPathG gplus D P u v ∧ ∀ Q, IsWalkG gplus D Q u v → irregCount R P ≤ irregCount R Q := by
  obtain ⟨L0, hw0⟩ := reachG_to_walkG hr
  obtain ⟨P0, hp0, _⟩ := walkG_shorten hw0
  let Pred (k : ℕ) : Prop := ∃ P, IsPathG gplus D P u v ∧ irregCount R P = k
  have hex : ∃ k, Pred k := ⟨irregCount R P0, P0, hp0, rfl⟩
  classical
  obtain ⟨P, hp, hP_eq⟩ := Nat.find_spec hex
  refine ⟨P, hp, fun Q hwQ => ?_⟩
  obtain ⟨Q', hpQ', hsubQ'⟩ := walkG_shorten hwQ
  rw [hP_eq]
  exact le_trans (Nat.find_min' hex ⟨Q', hpQ', rfl⟩) (irregCount_sublist R hsubQ')

-- ============================================================================
-- Projection & Connected Component Bounds (for M x 4, M x 5, M x 6 detached L6)
-- ============================================================================

lemma reach1_step_outside {K S : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (hr : ReachG false K u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∈ K \ S, Adj1 a b := by
  induction hr with
  | refl _ => exact absurd hu hv
  | @step x y z _ hadj hrest ih =>
    by_cases hy : y ∈ S
    · exact ih hy hv
    · exact ⟨x, hu, y, Finset.mem_sdiff.mpr ⟨reachG_left_mem hrest, hy⟩, adjG_false.mp hadj⟩

lemma card_proj_le_card_add_one {K : Finset (ℕ × ℕ)} (hc : ConnG false K) :
    (K.image Prod.fst).card + (K.image Prod.snd).card ≤ K.card + 1 := by
  obtain ⟨v0, hv0⟩ := hc.1
  suffices hstep : ∀ d : ℕ, ∀ S : Finset (ℕ × ℕ), S ⊆ K → v0 ∈ S → K.card - S.card = d →
      (S.image Prod.fst).card + (S.image Prod.snd).card ≤ S.card + 1 →
      (K.image Prod.fst).card + (K.image Prod.snd).card ≤ K.card + 1 by
    apply hstep (K.card - ({v0} : Finset (ℕ × ℕ)).card) {v0}
      (Finset.singleton_subset_iff.mpr hv0) (Finset.mem_singleton_self v0) rfl
    simp
  intro d
  induction d with
  | zero =>
    intro S hSK _ hd hbound
    have heq : S = K := Finset.eq_of_subset_of_card_le hSK (by have := Finset.card_le_card hSK; omega)
    rwa [← heq]
  | succ d ih =>
    intro S hSK hv0S hd hbound
    have hlt : S.card < K.card := by omega
    obtain ⟨w, hwK, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨a, haS, b, hbKS, hadj⟩ := reach1_step_outside (hc.2 v0 (hSK hv0S) w hwK) hv0S hwS
    obtain ⟨hbK, hbS⟩ := Finset.mem_sdiff.mp hbKS
    let S' := insert b S
    have hS'K : S' ⊆ K := Finset.insert_subset_iff.mpr ⟨hbK, hSK⟩
    have hcardS' : S'.card = S.card + 1 := Finset.card_insert_of_notMem hbS
    have hproj : (S'.image Prod.fst).card + (S'.image Prod.snd).card ≤
        (S.image Prod.fst).card + (S.image Prod.snd).card + 1 := by
      simp only [S', Finset.image_insert]
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hm2 : b.2 ∈ S.image Prod.snd := by rw [← h2]; exact Finset.mem_image_of_mem _ haS
        rw [Finset.insert_eq_of_mem hm2]
        have := Finset.card_insert_le b.1 (S.image Prod.fst); omega
      · have hm2 : b.2 ∈ S.image Prod.snd := by rw [← h2]; exact Finset.mem_image_of_mem _ haS
        rw [Finset.insert_eq_of_mem hm2]
        have := Finset.card_insert_le b.1 (S.image Prod.fst); omega
      · have hm1 : b.1 ∈ S.image Prod.fst := by rw [← h2]; exact Finset.mem_image_of_mem _ haS
        rw [Finset.insert_eq_of_mem hm1]
        have := Finset.card_insert_le b.2 (S.image Prod.snd); omega
      · have hm1 : b.1 ∈ S.image Prod.fst := by rw [← h2]; exact Finset.mem_image_of_mem _ haS
        rw [Finset.insert_eq_of_mem hm1]
        have := Finset.card_insert_le b.2 (S.image Prod.snd); omega
    exact ih S' hS'K (Finset.mem_insert_of_mem hv0S) (by omega) (by omega)

lemma reach1_fst_between {K : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} (hr : ReachG false K u v)
    {x : ℕ} (h1 : u.1 ≤ x) (h2 : x ≤ v.1) : x ∈ K.image Prod.fst := by
  induction hr with
  | @refl a ha =>
    have : x = a.1 := by omega
    rw [this]; exact Finset.mem_image_of_mem _ ha
  | @step a b c ha hadj _ ih =>
    by_cases hxa : x = a.1
    · rw [hxa]; exact Finset.mem_image_of_mem _ ha
    · apply ih _ h2
      have hadj1 := adjG_false.mp hadj
      unfold Adj1 at hadj1; omega

lemma reach1_snd_between {K : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} (hr : ReachG false K u v)
    {y : ℕ} (h1 : u.2 ≤ y) (h2 : y ≤ v.2) : y ∈ K.image Prod.snd := by
  induction hr with
  | @refl a ha =>
    have : y = a.2 := by omega
    rw [this]; exact Finset.mem_image_of_mem _ ha
  | @step a b c ha hadj _ ih =>
    by_cases hya : y = a.2
    · rw [hya]; exact Finset.mem_image_of_mem _ ha
    · apply ih _ h2
      have hadj1 := adjG_false.mp hadj
      unfold Adj1 at hadj1; omega

lemma conn1_fst_interval {K : Finset (ℕ × ℕ)} (hc : ConnG false K)
    {a b x : ℕ} (ha : a ∈ K.image Prod.fst) (hb : b ∈ K.image Prod.fst)
    (h1 : a ≤ x) (h2 : x ≤ b) : x ∈ K.image Prod.fst := by
  obtain ⟨ua, hua, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ub, hub, rfl⟩ := Finset.mem_image.mp hb
  exact reach1_fst_between (hc.2 ua hua ub hub) h1 h2

lemma conn1_snd_interval {K : Finset (ℕ × ℕ)} (hc : ConnG false K)
    {a b y : ℕ} (ha : a ∈ K.image Prod.snd) (hb : b ∈ K.image Prod.snd)
    (h1 : a ≤ y) (h2 : y ≤ b) : y ∈ K.image Prod.snd := by
  obtain ⟨ua, hua, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ub, hub, rfl⟩ := Finset.mem_image.mp hb
  exact reach1_snd_between (hc.2 ua hua ub hub) h1 h2

lemma exists_conn_decomp (H : Finset (ℕ × ℕ)) :
    ∃ comps : List (Finset (ℕ × ℕ)),
      comps.Nodup ∧
      (∀ K ∈ comps, ConnG false K ∧ K ⊆ H) ∧
      (∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2) ∧
      (∀ z ∈ H, ∃ K ∈ comps, z ∈ K) ∧
      (∀ K ∈ comps, ∀ a ∈ K, ∀ b ∈ H, Adj1 a b → b ∈ K) ∧
      H.card = (comps.map Finset.card).sum := by
  classical
  induction hcard : H.card using Nat.strong_induction_on generalizing H with
  | h n ih =>
    subst hcard
    by_cases hne : H.Nonempty
    · obtain ⟨v0, hv0⟩ := hne
      let K0 := H.filter (fun z => ReachG false H v0 z)
      have hv0K : v0 ∈ K0 := Finset.mem_filter.mpr ⟨hv0, ReachG.refl hv0⟩
      have hK0_sub : K0 ⊆ H := Finset.filter_subset _ _
      have hK0_closed : ∀ a ∈ K0, ∀ b ∈ H, Adj1 a b → b ∈ K0 := by
        intro a ha b hb hadj
        obtain ⟨haH, hr⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hb, reachG_trans hr (reachG_of_adj haH hb (Or.inl hadj))⟩
      have hreach_K0 : ∀ x y, ReachG false H x y → x ∈ K0 → ReachG false K0 x y := by
        intro x y hr
        induction hr with
        | refl _ => intro hx; exact ReachG.refl hx
        | @step a b c _ hadj hbc ih_r =>
          intro ha
          have hb : b ∈ K0 := hK0_closed a ha b (reachG_left_mem hbc) (adjG_false.mp hadj)
          exact ReachG.step ha hadj (ih_r hb)
      have hK0_conn : ConnG false K0 := by
        refine connG_of_anchor hv0K (fun x hx => ?_)
        obtain ⟨_, hrx⟩ := Finset.mem_filter.mp hx
        exact reachG_symm (hreach_K0 v0 x hrx hv0K)
      let H' := H \ K0
      have hlt : H'.card < H.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hK0_sub]
        have : 0 < K0.card := Finset.card_pos.mpr ⟨v0, hv0K⟩
        have := Finset.card_le_card hK0_sub
        omega
      obtain ⟨cs, hnd, hconn_cs, hdisj_cs, hcov_cs, hcl_cs, hsum_cs⟩ := ih H'.card hlt H' rfl
      have hK0_not_cs : K0 ∉ cs := by
        intro hm
        have hsub' := (hconn_cs K0 hm).2 hv0K
        exact (Finset.mem_sdiff.mp hsub').2 hv0K
      refine ⟨K0 :: cs, List.nodup_cons.mpr ⟨hK0_not_cs, hnd⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro K hK
        rcases List.mem_cons.mp hK with rfl | hm
        · exact ⟨hK0_conn, hK0_sub⟩
        · exact ⟨(hconn_cs K hm).1, (hconn_cs K hm).2.trans Finset.sdiff_subset⟩
      · intro K1 h1 K2 h2 hne12
        rcases List.mem_cons.mp h1 with rfl | hm1 <;> rcases List.mem_cons.mp h2 with rfl | hm2
        · exact absurd rfl hne12
        · rw [Finset.disjoint_left]; intro z hz0 hz2
          exact (Finset.mem_sdiff.mp ((hconn_cs K2 hm2).2 hz2)).2 hz0
        · rw [Finset.disjoint_left]; intro z hz1 hz0
          exact (Finset.mem_sdiff.mp ((hconn_cs K1 hm1).2 hz1)).2 hz0
        · exact hdisj_cs K1 hm1 K2 hm2 hne12
      · intro z hz
        by_cases hz0 : z ∈ K0
        · exact ⟨K0, List.mem_cons_self, hz0⟩
        · obtain ⟨K, hK, hzK⟩ := hcov_cs z (Finset.mem_sdiff.mpr ⟨hz, hz0⟩)
          exact ⟨K, List.mem_cons_of_mem _ hK, hzK⟩
      · intro K hK a ha b hb hadj
        rcases List.mem_cons.mp hK with rfl | hm
        · exact hK0_closed a ha b hb hadj
        · have ha' : a ∈ H' := (hconn_cs K hm).2 ha
          have hb0 : b ∉ K0 := fun hbK0 =>
            (Finset.mem_sdiff.mp ha').2 (hK0_closed b hbK0 a (Finset.sdiff_subset ha') (adj1_symm hadj))
          exact hcl_cs K hm a ha b (Finset.mem_sdiff.mpr ⟨hb, hb0⟩) hadj
      · simp only [List.map_cons, List.sum_cons, ← hsum_cs]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hK0_sub]
        have := Finset.card_le_card hK0_sub; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨[], by simp, by simp, by simp, by simp, by simp, by simp⟩

lemma detached_col2_end_has_5 {M N : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hcds : CDS1 M N D)
    (hcol2 : ∀ x, 1 ≤ x → x ≤ M → (x, 2) ∈ D)
    (h13 : (1, 3) ∉ D) (h24 : (2, 4) ∉ D) :
    5 ≤ N ∧ (1, 5) ∈ D := by
  have h14_grid : InGrid M N (1, 4) := ⟨by omega, by omega, by omega, by omega⟩
  rcases hcds.2.1 (1, 4) h14_grid with h14D | ⟨u, huD, hadj⟩
  · have h12D : (1, 2) ∈ D := hcol2 1 (by omega) (by omega)
    have hr := hcds.2.2.2 (1, 4) h14D (1, 2) h12D
    cases hr with
    | @step _ v _ _ hadj1 hrest =>
      have hvD : v ∈ D := reachG_left_mem hrest
      have hv_grid : InGrid M N v := hcds.1 v hvD
      have hadj' := adjG_false.mp hadj1
      unfold Adj1 at hadj'
      unfold InGrid at hv_grid
      have hv_eq : v = (1, 3) ∨ v = (2, 4) ∨ v = (1, 5) := by
        rcases v with ⟨vx, vy⟩; simp only [Prod.mk.injEq] at hadj' hv_grid ⊢; omega
      rcases hv_eq with rfl | rfl | rfl
      · exact absurd hvD h13
      · exact absurd hvD h24
      · exact ⟨by omega, hvD⟩
  · have hu_grid : InGrid M N u := hcds.1 u huD
    unfold Adj1 at hadj
    unfold InGrid at hu_grid
    have hu_eq : u = (1, 3) ∨ u = (2, 4) ∨ u = (1, 5) := by
      rcases u with ⟨ux, uy⟩; simp only [Prod.mk.injEq] at hadj hu_grid ⊢; omega
    rcases hu_eq with rfl | rfl | rfl
    · exact absurd huD h13
    · exact absurd huD h24
    · exact ⟨by omega, huD⟩

lemma detached_col2_N4_false {M : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hcds : CDS1 M 4 D)
    (hcol2 : ∀ x, 1 ≤ x → x ≤ M → (x, 2) ∈ D)
    (h13 : (1, 3) ∉ D) (h24 : (2, 4) ∉ D) : False := by
  obtain ⟨h5, _⟩ := detached_col2_end_has_5 hM (le_refl 4) hcds hcol2 h13 h24
  omega

lemma detached_col2_N56_lb {M N : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : N = 5 ∨ N = 6) (hcds : CDS1 M N D)
    (hcol2 : ∀ x, 1 ≤ x → x ≤ M → (x, 2) ∈ D)
    (hcol1 : ∀ x, 1 ≤ x → x ≤ M → (x, 1) ∉ D)
    (h13 : (1, 3) ∉ D) (_h23 : (2, 3) ∉ D) (h24 : (2, 4) ∉ D)
    (hM3 : (M, 3) ∉ D) (_hM13 : (M - 1, 3) ∉ D) (hM14 : (M - 1, 4) ∉ D) :
    2 * M + 2 ≤ D.card := by
  have hN4 : 4 ≤ N := by omega
  have hN5 : 5 ≤ N := by omega
  obtain ⟨_, h15⟩ := detached_col2_end_has_5 hM hN4 hcds hcol2 h13 h24
  have hfl_cds : CDS1 M N (flip1 M D) := cds1_flip1 hcds
  have hfl_col2 : ∀ x, 1 ≤ x → x ≤ M → (x, 2) ∈ flip1 M D := by
    intro x hx1 hx2
    rw [mem_flip1_of_grid hcds.1 ⟨hx1, hx2, by omega, by omega⟩]
    exact hcol2 (M + 1 - x) (by omega) (by omega)
  have hfl_13 : (1, 3) ∉ flip1 M D := by
    rw [mem_flip1_of_grid hcds.1 ⟨by omega, by omega, by omega, by omega⟩]
    unfold flipPt; dsimp; exact hM3
  have hfl_24 : (2, 4) ∉ flip1 M D := by
    rw [mem_flip1_of_grid hcds.1 ⟨by omega, by omega, by omega, by omega⟩]
    unfold flipPt; dsimp; rwa [show M + 1 - 2 = M - 1 by omega]
  obtain ⟨_, h15_fl⟩ := detached_col2_end_has_5 hM hN4 hfl_cds hfl_col2 hfl_13 hfl_24
  have hM5 : (M, 5) ∈ D := by
    rw [mem_flip1_of_grid hcds.1 ⟨by omega, by omega, by omega, by omega⟩] at h15_fl
    unfold flipPt at h15_fl; dsimp at h15_fl
    exact h15_fl
  let C2 : Finset (ℕ × ℕ) := (Finset.Icc 1 M).image (fun x => (x, 2))
  have hC2_sub : C2 ⊆ D := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hx
    exact hcol2 x hx.1 hx.2
  have hC2_card : C2.card = M := by
    rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Nat.card_Icc]; omega
  let H := D \ C2
  have hH_ge3 : ∀ z ∈ H, 3 ≤ z.2 ∧ z.2 ≤ N ∧ 1 ≤ z.1 ∧ z.1 ≤ M := by
    intro z hz
    obtain ⟨hzD, hzC2⟩ := Finset.mem_sdiff.mp hz
    have hzg := hcds.1 z hzD
    unfold InGrid at hzg
    have hy1 : z.2 ≠ 1 := by
      intro hy; apply hcol1 z.1 hzg.1 hzg.2.1; rwa [← hy]
    have hy2 : z.2 ≠ 2 := by
      intro hy; apply hzC2
      exact Finset.mem_image.mpr ⟨z.1, Finset.mem_Icc.mpr ⟨hzg.1, hzg.2.1⟩, Prod.ext rfl hy.symm⟩
    omega
  have hD_card : D.card = M + H.card := by
    have := Finset.card_sdiff_add_card_eq_card hC2_sub
    dsimp [H]; omega
  suffices hH_card : M + 2 ≤ H.card by omega
  obtain ⟨comps, hnd, hconn_cs, hdisj_cs, hcov_cs, hcl_cs, hsum_cs⟩ := exists_conn_decomp H
  have htouch3 : ∀ K ∈ comps, 3 ∈ K.image Prod.snd := by
    intro K hK
    obtain ⟨⟨v, hvK⟩, _⟩ := (hconn_cs K hK).1
    have hvH : v ∈ H := (hconn_cs K hK).2 hvK
    have hvD : v ∈ D := Finset.sdiff_subset hvH
    have h12D : (1, 2) ∈ D := hcol2 1 (by omega) (by omega)
    have h12_not_K : (1, 2) ∉ K := fun hm => by
      have := hH_ge3 (1, 2) ((hconn_cs K hK).2 hm); omega
    obtain ⟨a, haK, b, hbDK, hadj⟩ := reach1_step_outside (hcds.2.2.2 v hvD (1, 2) h12D) hvK h12_not_K
    obtain ⟨hbD, hbK⟩ := Finset.mem_sdiff.mp hbDK
    have hbC2 : b ∈ C2 := by
      by_contra hnb
      exact hbK (hcl_cs K hK a haK b (Finset.mem_sdiff.mpr ⟨hbD, hnb⟩) hadj)
    obtain ⟨xb, _, rfl⟩ := Finset.mem_image.mp hbC2
    have haH := hH_ge3 a ((hconn_cs K hK).2 haK)
    have ha3 : a.2 = 3 := by unfold Adj1 at hadj; omega
    rw [← ha3]; exact Finset.mem_image_of_mem _ haK
  have h15H : (1, 5) ∈ H := Finset.mem_sdiff.mpr ⟨h15, fun hm => by
    obtain ⟨x, _, h⟩ := Finset.mem_image.mp hm; injection h; omega⟩
  have hM5H : (M, 5) ∈ H := Finset.mem_sdiff.mpr ⟨hM5, fun hm => by
    obtain ⟨x, _, h⟩ := Finset.mem_image.mp hm; injection h; omega⟩
  obtain ⟨K1, hK1_mem, h15K1⟩ := hcov_cs (1, 5) h15H
  obtain ⟨K2, hK2_mem, hM5K2⟩ := hcov_cs (M, 5) hM5H
  have hsurp0 : ∀ K ∈ comps, (K.image Prod.fst).card ≤ K.card :=
    fun _ _ => Finset.card_image_le
  have hsurp2 : ∀ K ∈ comps, (∃ z ∈ K, 5 ≤ z.2) → (K.image Prod.fst).card + 2 ≤ K.card := by
    intro K hK ⟨z, hzK, hz5⟩
    have hcK := (hconn_cs K hK).1
    have h3 : 3 ∈ K.image Prod.snd := htouch3 K hK
    have hzY : z.2 ∈ K.image Prod.snd := Finset.mem_image_of_mem _ hzK
    have h4 : 4 ∈ K.image Prod.snd := conn1_snd_interval hcK h3 hzY (by omega) (by omega)
    have h5 : 5 ∈ K.image Prod.snd := conn1_snd_interval hcK h3 hzY (by omega) hz5
    have hsub345 : ({3, 4, 5} : Finset ℕ) ⊆ K.image Prod.snd := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcY : 3 ≤ (K.image Prod.snd).card := le_trans (by decide) (Finset.card_le_card hsub345)
    have hproj := card_proj_le_card_add_one hcK
    omega
  classical
  let EmptyRows := (Finset.Icc 1 M).filter (fun x => x ∉ H.image Prod.fst)
  have hX_sub : H.image Prod.fst ⊆ Finset.Icc 1 M := by
    intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have := hH_ge3 z hz; exact Finset.mem_Icc.mpr ⟨this.2.2.1, this.2.2.2⟩
  have hEmpty_compl : (H.image Prod.fst).card + EmptyRows.card = M := by
    have hd : Disjoint (H.image Prod.fst) EmptyRows := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 hx1
    have hu : H.image Prod.fst ∪ EmptyRows = Finset.Icc 1 M := by
      ext x; simp only [EmptyRows, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | ⟨h, _⟩); exact hX_sub h; exact h
      · intro h; by_cases hx : x ∈ H.image Prod.fst
        · exact Or.inl hx
        · exact Or.inr ⟨h, hx⟩
    have hcard_u := Finset.card_union_of_disjoint hd
    rw [hu, Nat.card_Icc] at hcard_u; omega
  have hsum_foldr : ∀ (f : Finset (ℕ × ℕ) → Finset ℕ) (L : List (Finset (ℕ × ℕ))),
      (L.foldr (fun K acc => f K ∪ acc) ∅).card ≤ (L.map (fun K => (f K).card)).sum := by
    intro f L
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)
  have hbiu_X : H.image Prod.fst ⊆ comps.foldr (fun K acc => K.image Prod.fst ∪ acc) ∅ := by
    intro x hx
    obtain ⟨z, hzH, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨K, hK, hzK⟩ := hcov_cs z hzH
    clear * - hK hzK
    induction comps with
    | nil => contradiction
    | cons hd tl ih =>
      simp only [List.foldr_cons, Finset.mem_union]
      rcases List.mem_cons.mp hK with rfl | hm
      · exact Or.inl (Finset.mem_image_of_mem _ hzK)
      · exact Or.inr (ih hm)
  have hX_le : (H.image Prod.fst).card ≤ (comps.map (fun K => (K.image Prod.fst).card)).sum :=
    le_trans (Finset.card_le_card hbiu_X) (hsum_foldr (fun K => K.image Prod.fst) comps)
  by_cases hE_empty : EmptyRows.card = 0
  · have hXH : (H.image Prod.fst).card = M := by omega
    have hdiff : ∀ (L : List (Finset (ℕ × ℕ))),
        K1 ∈ L → (∀ K ∈ L, (K.image Prod.fst).card ≤ K.card) →
        (K1.image Prod.fst).card + 2 ≤ K1.card →
        (L.map (fun K => (K.image Prod.fst).card)).sum + 2 ≤ (L.map Finset.card).sum := by
      intro L hK1L hs0 hk12
      induction L with
      | nil => contradiction
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hK1L with hhd | hm
        · subst hd
          have htl : ∀ (T : List (Finset (ℕ × ℕ))),
              (∀ K ∈ T, (K.image Prod.fst).card ≤ K.card) →
              (T.map (fun K => (K.image Prod.fst).card)).sum ≤ (T.map Finset.card).sum := by
            intro T hT
            induction T with
            | nil => simp
            | cons a b ih2 =>
              simp only [List.map_cons, List.sum_cons]
              have := hT a List.mem_cons_self
              have := ih2 (fun K hK => hT K (List.mem_cons_of_mem _ hK))
              omega
          have := htl tl (fun K hK => hs0 K (List.mem_cons_of_mem _ hK))
          omega
        · have := hs0 hd List.mem_cons_self
          have := ih hm (fun K hK => hs0 K (List.mem_cons_of_mem _ hK))
          omega
    have := hdiff comps hK1_mem hsurp0 (hsurp2 K1 hK1_mem ⟨(1, 5), h15K1, by omega⟩)
    omega
  · obtain ⟨x_gap, hx_gap⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hE_empty)
    obtain ⟨hx_Icc, hx_notX⟩ := Finset.mem_filter.mp hx_gap
    rw [Finset.mem_Icc] at hx_Icc
    have hK1_ne_K2 : K1 ≠ K2 := by
      rintro rfl
      have h1X : 1 ∈ K1.image Prod.fst := Finset.mem_image_of_mem _ h15K1
      have hMX : M ∈ K1.image Prod.fst := Finset.mem_image_of_mem _ hM5K2
      have hxgK1 := conn1_fst_interval (hconn_cs K1 hK1_mem).1 h1X hMX hx_Icc.1 hx_Icc.2
      exact hx_notX (Finset.image_subset_iff.mpr (fun z hz => Finset.mem_image_of_mem _ ((hconn_cs K1 hK1_mem).2 hz)) hxgK1)
    let DomRows (K : Finset (ℕ × ℕ)) : Finset ℕ :=
      EmptyRows.filter (fun x => ∃ u ∈ K, Adj1 u (x, N))
    have hcov_E : EmptyRows ⊆ comps.foldr (fun K acc => DomRows K ∪ acc) ∅ := by
      intro x hxE
      obtain ⟨hx_in, hx_nH⟩ := Finset.mem_filter.mp hxE
      rw [Finset.mem_Icc] at hx_in
      have hxN_grid : InGrid M N (x, N) := ⟨hx_in.1, hx_in.2, by omega, le_rfl⟩
      have hxN_notD : (x, N) ∉ D := by
        intro hm
        have hmH : (x, N) ∈ H := Finset.mem_sdiff.mpr ⟨hm, fun hc => by
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp hc; injection h; omega⟩
        exact hx_nH (Finset.mem_image_of_mem Prod.fst hmH)
      rcases hcds.2.1 (x, N) hxN_grid with hm | ⟨u, huD, hadj⟩
      · exact absurd hm hxN_notD
      · have huH : u ∈ H := Finset.mem_sdiff.mpr ⟨huD, fun hc => by
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp hc
          have hu2 : u.2 = 2 := by rw [← h]
          unfold Adj1 at hadj; omega⟩
        obtain ⟨K, hK, huK⟩ := hcov_cs u huH
        have hxDom : x ∈ DomRows K := Finset.mem_filter.mpr ⟨hxE, u, huK, hadj⟩
        clear * - hK hxDom
        induction comps with
        | nil => contradiction
        | cons hd tl ih =>
          simp only [List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp hK with rfl | hm
          · exact Or.inl hxDom
          · exact Or.inr (ih hm)
    have hDom_bound : ∀ K ∈ comps,
        (DomRows K).card + (if K = K1 ∨ K = K2 then 1 else 0) ≤
          K.card - (K.image Prod.fst).card := by
      intro K hK
      by_cases hdom_ne : (DomRows K).Nonempty
      · obtain ⟨x0, hx0⟩ := hdom_ne
        obtain ⟨hx0E, u0, hu0K, hadj0⟩ := Finset.mem_filter.mp hx0
        have hu0_nx : u0.1 ≠ x0 := fun heq =>
          (Finset.mem_filter.mp hx0E).2 (heq ▸ Finset.mem_image_of_mem Prod.fst ((hconn_cs K hK).2 hu0K))
        have hu0_5 : 5 ≤ u0.2 := by unfold Adj1 at hadj0; omega
        have hsur2 : (K.image Prod.fst).card + 2 ≤ K.card := hsurp2 K hK ⟨u0, hu0K, hu0_5⟩
        have hXK_ne : (K.image Prod.fst).Nonempty := ⟨u0.1, Finset.mem_image_of_mem _ hu0K⟩
        let l := (K.image Prod.fst).min' hXK_ne
        let r := (K.image Prod.fst).max' hXK_ne
        have hl_mem : l ∈ K.image Prod.fst := Finset.min'_mem _ hXK_ne
        have hr_mem : r ∈ K.image Prod.fst := Finset.max'_mem _ hXK_ne
        have hDom_sub : DomRows K ⊆ {l - 1, r + 1} := by
          intro x hxD
          obtain ⟨hxE, u, huK, hadj⟩ := Finset.mem_filter.mp hxD
          have hx_not_XK : x ∉ K.image Prod.fst := fun hm =>
            (Finset.mem_filter.mp hxE).2 (Finset.image_subset_iff.mpr
              (fun z hz => Finset.mem_image_of_mem _ ((hconn_cs K hK).2 hz)) hm)
          have hlu : l ≤ u.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ huK)
          have hur : u.1 ≤ r := Finset.le_max' _ _ (Finset.mem_image_of_mem _ huK)
          have hx_out : x < l ∨ r < x := by
            by_contra hmid
            have hmid' : l ≤ x ∧ x ≤ r := ⟨by omega, by omega⟩
            exact hx_not_XK (conn1_fst_interval (hconn_cs K hK).1 hl_mem hr_mem hmid'.1 hmid'.2)
          unfold Adj1 at hadj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        by_cases hK12 : K = K1 ∨ K = K2
        · rcases hK12 with hKK1 | hKK2
          · subst K
            have hl1 : l = 1 := by
              have hle1 : l ≤ 1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst h15K1)
              obtain ⟨z, hz, hzl⟩ := Finset.mem_image.mp hl_mem
              have := (hH_ge3 z ((hconn_cs K1 hK1_mem).2 hz)).2.2.1; omega
            have h0_not : l - 1 ∉ DomRows K1 := by
              rw [hl1]; intro hm
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1; omega
            have hsub1 : DomRows K1 ⊆ {r + 1} := by
              intro x hx; have := hDom_sub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | h; exact absurd hx h0_not; exact h
            have hc1 : (DomRows K1).card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
            simp only [true_or, ↓reduceIte]; omega
          · subst K
            have hrM : r = M := by
              have hgeM : M ≤ r := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hM5K2)
              obtain ⟨z, hz, hzr⟩ := Finset.mem_image.mp hr_mem
              have := (hH_ge3 z ((hconn_cs K2 hK2_mem).2 hz)).2.2.2; omega
            have hM1_not : r + 1 ∉ DomRows K2 := by
              rw [hrM]; intro hm
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2; omega
            have hsub2 : DomRows K2 ⊆ {l - 1} := by
              intro x hx; have := hDom_sub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with h | rfl; exact h; exact absurd hx hM1_not
            have hc2 : (DomRows K2).card ≤ 1 := le_trans (Finset.card_le_card hsub2) (by simp)
            simp only [or_true, ↓reduceIte]; omega
        · simp only [hK12, ↓reduceIte, add_zero]
          have hc2 : (DomRows K).card ≤ 2 :=
            le_trans (Finset.card_le_card hDom_sub) (Finset.card_insert_le _ _)
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hdom_ne
        rw [hdom_ne, Finset.card_empty, zero_add]
        by_cases hK12 : K = K1 ∨ K = K2
        · simp only [hK12, ↓reduceIte]
          rcases hK12 with hKK1 | hKK2
          · subst K; have := hsurp2 K1 hK1_mem ⟨(1, 5), h15K1, by omega⟩; omega
          · subst K; have := hsurp2 K2 hK2_mem ⟨(M, 5), hM5K2, by omega⟩; omega
        · simp only [hK12, ↓reduceIte]; omega
    have hE_le : EmptyRows.card ≤ (comps.map (fun K => (DomRows K).card)).sum :=
      le_trans (Finset.card_le_card hcov_E) (hsum_foldr DomRows comps)
    have h12_sum : 2 ≤ (comps.map (fun K => if K = K1 ∨ K = K2 then 1 else 0)).sum := by
      have hsub12 : ∀ L : List (Finset (ℕ × ℕ)), L.Nodup →
          (if K1 ∈ L then 1 else 0) + (if K2 ∈ L then 1 else 0) ≤
            (L.map (fun K => if K = K1 ∨ K = K2 then 1 else 0)).sum := by
        intro L hLnd
        induction L with
        | nil => simp
        | cons a b ih =>
          obtain ⟨ha_nb, hb_nd⟩ := List.nodup_cons.mp hLnd
          have ihb := ih hb_nd
          simp only [List.mem_cons, List.map_cons, List.sum_cons]
          by_cases ha1 : K1 = a
          · subst a
            have ha2 : K2 ≠ K1 := hK1_ne_K2.symm
            have hne12 : K1 ≠ K2 := hK1_ne_K2
            simp only [true_or, ↓reduceIte, ha2, false_or, ha_nb] at ihb ⊢; omega
          · by_cases ha2 : K2 = a
            · subst a
              have ha1' : K2 ≠ K1 := hK1_ne_K2.symm
              simp only [ha1, false_or, true_or, ↓reduceIte, ha1', or_true, ha_nb] at ihb ⊢; omega
            · have ha1' : a ≠ K1 := Ne.symm ha1
              have ha2' : a ≠ K2 := Ne.symm ha2
              simp only [ha1, ha2, ha1', ha2', false_or, ↓reduceIte] at ihb ⊢; omega
      have := hsub12 comps hnd
      simp only [hK1_mem, hK2_mem, ↓reduceIte] at this
      omega
    have hsum_all : ∀ (L : List (Finset (ℕ × ℕ))),
        (∀ K ∈ L, (DomRows K).card + (if K = K1 ∨ K = K2 then 1 else 0) ≤
          K.card - (K.image Prod.fst).card) →
        (∀ K ∈ L, (K.image Prod.fst).card ≤ K.card) →
        (L.map (fun K => (K.image Prod.fst).card)).sum +
        (L.map (fun K => (DomRows K).card)).sum +
        (L.map (fun K => if K = K1 ∨ K = K2 then 1 else 0)).sum ≤
        (L.map Finset.card).sum := by
      intro L hdb hs0
      induction L with
      | nil => simp
      | cons a b ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha1 := hdb a List.mem_cons_self
        have ha2 := hs0 a List.mem_cons_self
        have hb := ih (fun K hK => hdb K (List.mem_cons_of_mem _ hK))
          (fun K hK => hs0 K (List.mem_cons_of_mem _ hK))
        omega
    have := hsum_all comps hDom_bound hsurp0
    omega

end OeisA369692Rect


namespace OeisA369692Rect

def K_rect (M N a b : ℕ) : ℕ :=
  (a + 1) * N + (b + 1) * M - (3 * a * b + 2 * (a + b + 1))

lemma K_rect_symm (M N a b : ℕ) : K_rect M N a b = K_rect N M b a := by
  unfold K_rect
  have h1 : (a + 1) * N + (b + 1) * M = (b + 1) * M + (a + 1) * N := Nat.add_comm _ _
  have h2 : 3 * a * b = 3 * b * a := by ac_rfl
  have h3 : a + b + 1 = b + a + 1 := by omega
  rw [h1, h2, h3]

lemma K_rect_zero_zero {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    K_rect M N 0 0 = M + N - 2 := by
  unfold K_rect; omega

lemma K_rect_step_b {M N a b : ℕ} (ha : 3 * a + 2 ≤ M) (hb : 3 * (b + 1) + 2 ≤ N) :
    K_rect M N a (b + 1) = K_rect M N a b + (M - (3 * a + 2)) := by
  unfold K_rect
  have h1 : 3 * a * b + 2 * (a + b + 1) ≤ (a + 1) * N + (b + 1) * M := by nlinarith
  have h2 : 3 * a * (b + 1) + 2 * (a + (b + 1) + 1) ≤ (a + 1) * N + (b + 1 + 1) * M := by nlinarith
  zify [ha, h1, h2]; ring

def gamma_rect (M N : ℕ) : ℕ :=
  if M % 3 = 0 ∧ N % 3 = 0 then min ((M / 3) * (N + 1)) ((N / 3) * (M + 1))
  else if M % 3 = 0 then (M / 3) * (N + 1)
  else if N % 3 = 0 then (N / 3) * (M + 1)
  else
    let a := (M - 1) / 3 - 1
    let b := (N - 1) / 3 - 1
    let irr := if M % 3 = 1 ∧ N % 3 = 1 then 1 else if M % 3 = 2 ∧ N % 3 = 2 then 3 else 2
    K_rect M N a b + irr

lemma gamma_rect_symm (M N : ℕ) : gamma_rect M N = gamma_rect N M := by
  unfold gamma_rect
  by_cases hm0 : M % 3 = 0 <;> by_cases hn0 : N % 3 = 0
  · simp [hm0, hn0, min_comm]
  · simp [hm0, hn0]
  · simp [hm0, hn0]
  · simp only [hm0, hn0, and_self, ↓reduceIte]
    rw [K_rect_symm]
    congr 1
    by_cases h1 : M % 3 = 1 ∧ N % 3 = 1
    · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩]
    · by_cases h2 : M % 3 = 2 ∧ N % 3 = 2
      · have hn1 : ¬ (N % 3 = 1 ∧ M % 3 = 1) := fun h => h1 ⟨h.2, h.1⟩
        rw [if_neg h1, if_pos h2, if_neg hn1, if_pos ⟨h2.2, h2.1⟩]
      · have hn1 : ¬ (N % 3 = 1 ∧ M % 3 = 1) := fun h => h1 ⟨h.2, h.1⟩
        have hn2 : ¬ (N % 3 = 2 ∧ M % 3 = 2) := fun h => h2 ⟨h.2, h.1⟩
        rw [if_neg h1, if_neg h2, if_neg hn1, if_neg hn2]

lemma gamma_rect_3n (n : ℕ) (_hn : 2 ≤ n) :
    gamma_rect (3 * n) (3 * n) = n * (3 * n + 1) := by
  unfold gamma_rect
  have hm : (3 * n) % 3 = 0 := by omega
  have hd : (3 * n) / 3 = n := by omega
  simp [hm, hd]

lemma gamma_rect_3n_sub_2 (n : ℕ) (hn : 2 ≤ n) :
    gamma_rect (3 * n - 2) (3 * n - 2) = (n - 1) * (3 * n + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  have h1 : 3 * (d + 2) - 2 = 3 * d + 4 := by omega
  have h2 : d + 2 - 1 = d + 1 := by omega
  have h3 : 3 * (d + 2) + 1 = 3 * d + 7 := by omega
  rw [h1, h2, h3]
  unfold gamma_rect K_rect
  have hm1 : (3 * d + 4) % 3 = 1 := by omega
  have ha : (3 * d + 4 - 1) / 3 - 1 = d := by omega
  rw [ha]; simp [hm1]
  have hsub : 3 * d * d + 2 * (d + d + 1) ≤ (d + 1) * (3 * d + 4) + (d + 1) * (3 * d + 4) := by nlinarith
  zify [hsub]; ring

lemma gamma_rect_3n_sub_1 (n : ℕ) (hn : 2 ≤ n) :
    gamma_rect (3 * n - 1) (3 * n - 1) = 3 * n ^ 2 - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  have h1 : 3 * (d + 2) - 1 = 3 * d + 5 := by omega
  rw [h1]
  unfold gamma_rect K_rect
  have hm2 : (3 * d + 5) % 3 = 2 := by omega
  have ha : (3 * d + 5 - 1) / 3 - 1 = d := by omega
  rw [ha]; simp [hm2]
  have hsub : 3 * d * d + 2 * (d + d + 1) ≤ (d + 1) * (3 * d + 5) + (d + 1) * (3 * d + 5) := by nlinarith
  have hsq : 1 ≤ 3 * (d + 2) ^ 2 := by nlinarith
  zify [hsub, hsq]; ring

lemma gamma_rect_le_2M_add_2 {M N : ℕ} (hM : 4 ≤ M) (hN : N = 5 ∨ N = 6) :
    gamma_rect M N ≤ 2 * M + 2 := by
  rcases hN with rfl | rfl
  · unfold gamma_rect K_rect
    by_cases hm0 : M % 3 = 0
    · simp only [hm0, show ¬ (5 % 3 = 0) by decide, and_false, ↓reduceIte]
      omega
    · simp only [hm0, show ¬ (5 % 3 = 0) by decide, and_self, ↓reduceIte,
        show (5 - 1) / 3 - 1 = 0 by decide]
      let a := (M - 1) / 3 - 1
      have haM : 3 * a + 4 ≤ M := by dsimp [a]; omega
      change (a + 1) * 5 + (0 + 1) * M - (3 * a * 0 + 2 * (a + 0 + 1)) + _ ≤ 2 * M + 2
      split_ifs <;> omega
  · unfold gamma_rect
    by_cases hm0 : M % 3 = 0
    · simp only [hm0, show 6 % 3 = 0 by decide, and_self, ↓reduceIte, show 6 / 3 = 2 by decide]
      exact le_trans (min_le_right _ _) (by omega)
    · simp only [hm0, show 6 % 3 = 0 by decide, false_and, ↓reduceIte, show 6 / 3 = 2 by decide]
      omega

lemma gamma_rect_ind_step {M N : ℕ} (hM : 4 ≤ M) (hN : 7 ≤ N) :
    gamma_rect M N ≤ gamma_rect M (N - 3) + M + 1 := by
  have hmod : (N - 3) % 3 = N % 3 := by omega
  unfold gamma_rect
  rw [hmod]
  by_cases hm0 : M % 3 = 0
  · by_cases hn0 : N % 3 = 0
    · simp only [hm0, hn0, and_self, ↓reduceIte]
      have hdN : (N - 3) / 3 + 1 = N / 3 := by omega
      rcases le_total ((M / 3) * (N - 3 + 1)) (((N - 3) / 3) * (M + 1)) with hle | hle
      · rw [min_eq_left hle]
        refine le_trans (min_le_left _ _) ?_
        have heq : (M / 3) * (N + 1) = (M / 3) * (N - 3 + 1) + M := by
          calc (M / 3) * (N + 1) = (M / 3) * ((N - 3 + 1) + 3) := by congr 1; omega
            _ = (M / 3) * (N - 3 + 1) + (M / 3) * 3 := mul_add _ _ _
            _ = (M / 3) * (N - 3 + 1) + M := by omega
        omega
      · rw [min_eq_right hle]
        refine le_trans (min_le_right _ _) ?_
        have heq : (N / 3) * (M + 1) = ((N - 3) / 3) * (M + 1) + (M + 1) := by
          rw [← hdN, add_mul, one_mul]
        omega
    · simp only [hm0, hn0, and_false, ↓reduceIte]
      have heq : (M / 3) * (N + 1) = (M / 3) * (N - 3 + 1) + M := by
        calc (M / 3) * (N + 1) = (M / 3) * ((N - 3 + 1) + 3) := by congr 1; omega
          _ = (M / 3) * (N - 3 + 1) + (M / 3) * 3 := mul_add _ _ _
          _ = (M / 3) * (N - 3 + 1) + M := by omega
      omega
  · by_cases hn0 : N % 3 = 0
    · simp only [hm0, hn0, false_and, ↓reduceIte]
      have hdN : (N - 3) / 3 + 1 = N / 3 := by omega
      have heq : (N / 3) * (M + 1) = ((N - 3) / 3) * (M + 1) + (M + 1) := by
        rw [← hdN, add_mul, one_mul]
      omega
    · simp only [hm0, hn0, and_self, ↓reduceIte]
      let a := (M - 1) / 3 - 1
      let b0 := (N - 3 - 1) / 3 - 1
      have hb : (N - 1) / 3 - 1 = b0 + 1 := by dsimp [b0]; omega
      have ha_le : 3 * a + 2 ≤ M := by dsimp [a]; omega
      have hb0_le : 3 * b0 + 2 ≤ N - 3 := by dsimp [b0]; omega
      have hb_le : 3 * (b0 + 1) + 2 ≤ N := by omega
      have hK : K_rect M N a (b0 + 1) ≤ K_rect M (N - 3) a b0 + M + 1 := by
        unfold K_rect
        have hs1 : 3 * a * b0 + 2 * (a + b0 + 1) ≤ (a + 1) * (N - 3) + (b0 + 1) * M := by nlinarith
        have hs2 : 3 * a * (b0 + 1) + 2 * (a + (b0 + 1) + 1) ≤ (a + 1) * N + (b0 + 1 + 1) * M := by nlinarith
        have hN3 : 3 ≤ N := by omega
        zify [hs1, hs2, hN3]; linarith
      change K_rect M N a ((N - 1) / 3 - 1) + _ ≤ K_rect M (N - 3) a b0 + _ + M + 1
      rw [hb]; omega

lemma gamma_rect_le_of_q_last {M N a b : ℕ} (hM : 4 ≤ M) (hN : 4 ≤ N)
    (ha : 3 * a + 2 ≤ M - 1) (hb : 3 * b + 2 = N - 1) :
    gamma_rect M N ≤ K_rect M N a b := by
  have hn0 : N % 3 = 0 := by omega
  have hdN : N / 3 = b + 1 := by omega
  have haM : 3 * a + 3 ≤ M := by omega
  have hK : (b + 1) * (M + 1) ≤ K_rect M N a b := by
    unfold K_rect
    have hN_eq : N = 3 * b + 3 := by omega
    rw [hN_eq]
    have hs : 3 * a * b + 2 * (a + b + 1) ≤ (a + 1) * (3 * b + 3) + (b + 1) * M := by nlinarith
    zify [hs]; nlinarith
  unfold gamma_rect
  by_cases hm0 : M % 3 = 0
  · simp only [hm0, hn0, and_self, ↓reduceIte, hdN]
    exact le_trans (min_le_right _ _) hK
  · simp only [hm0, hn0, false_and, ↓reduceIte, hdN]
    exact hK

lemma gamma_rect_le_of_p'_last {M N a b : ℕ} (hM : 4 ≤ M) (hN : 4 ≤ N)
    (ha : 3 * a + 2 = M - 1) (hb : 3 * b + 2 ≤ N - 1) :
    gamma_rect M N ≤ K_rect M N a b := by
  rw [gamma_rect_symm, K_rect_symm]
  exact gamma_rect_le_of_q_last hN hM hb ha

lemma gamma_rect_le_of_corner {M N a b : ℕ} (hM : 4 ≤ M) (hN : 4 ≤ N)
    (ha1 : M - 3 ≤ 3 * a + 2) (ha2 : 3 * a + 2 ≤ M - 2)
    (hb1 : N - 3 ≤ 3 * b + 2) (hb2 : 3 * b + 2 ≤ N - 2) :
    gamma_rect M N ≤ K_rect M N a b +
      (if M - (3 * a + 2) = 2 ∧ N - (3 * b + 2) = 2 then 1
       else if M - (3 * a + 2) = 3 ∧ N - (3 * b + 2) = 3 then 3 else 2) := by
  have hm0 : M % 3 ≠ 0 := by omega
  have hn0 : N % 3 ≠ 0 := by omega
  have ha_eq : (M - 1) / 3 - 1 = a := by omega
  have hb_eq : (N - 1) / 3 - 1 = b := by omega
  unfold gamma_rect
  simp only [hm0, hn0, and_self, ↓reduceIte, ha_eq, hb_eq]
  have hc1 : (M % 3 = 1 ∧ N % 3 = 1) ↔ (M - (3 * a + 2) = 2 ∧ N - (3 * b + 2) = 2) := by omega
  have hc2 : (M % 3 = 2 ∧ N % 3 = 2) ↔ (M - (3 * a + 2) = 3 ∧ N - (3 * b + 2) = 3) := by omega
  by_cases h1 : M % 3 = 1 ∧ N % 3 = 1
  · rw [if_pos h1, if_pos (hc1.mp h1)]
  · have h1' : ¬ (M - (3 * a + 2) = 2 ∧ N - (3 * b + 2) = 2) := fun h => h1 (hc1.mpr h)
    by_cases h2 : M % 3 = 2 ∧ N % 3 = 2
    · rw [if_neg h1, if_pos h2, if_neg h1', if_pos (hc2.mp h2)]
    · have h2' : ¬ (M - (3 * a + 2) = 3 ∧ N - (3 * b + 2) = 3) := fun h => h2 (hc2.mpr h)
      rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']

-- ============================================================================
-- Zones & Regularity Invariants
-- ============================================================================

def CornerZone (M N p' q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 N)).filter (fun z => z.1 ≤ p' ∨ z.2 ≤ q)

@[simp] lemma mem_CornerZone {M N p' q : ℕ} {z : ℕ × ℕ} :
    z ∈ CornerZone M N p' q ↔ InGrid M N z ∧ (z.1 ≤ p' ∨ z.2 ≤ q) := by
  simp [CornerZone, InGrid, and_assoc]

structure CornerReg (M N p' q : ℕ) (D : Finset (ℕ × ℕ)) : Prop where
  hp'_lo : 2 ≤ p'
  hp'_hi : p' ≤ M - 1
  hp'_mod : (p' - 2) % 3 = 0
  hq_lo : 2 ≤ q
  hq_hi : q ≤ N - 1
  hq_mod : (q - 2) % 3 = 0
  c1 : ∀ x, p' ≤ x → x ≤ M → (x, q) ∈ D
  c2 : ∀ y, q ≤ y → y ≤ N → (p', y) ∈ D
  c3 : ∀ x, p' + 1 ≤ x → x ≤ M → (x, q - 1) ∉ D
  c4 : ∀ y, q + 1 ≤ y → y ≤ N → (p' - 1, y) ∉ D
  c5 : (D.filter (fun z => z.1 ≤ p' ∨ z.2 ≤ q)).card = K_rect M N ((p' - 2) / 3) ((q - 2) / 3)

lemma cornerReg_swap {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hc : CornerReg M N p' q D) : CornerReg N M q p' (swap1 D) := by
  refine ⟨hc.hq_lo, hc.hq_hi, hc.hq_mod, hc.hp'_lo, hc.hp'_hi, hc.hp'_mod,
    fun x hx1 hx2 => mem_swap1.mpr (hc.c2 x hx1 hx2),
    fun y hy1 hy2 => mem_swap1.mpr (hc.c1 y hy1 hy2),
    fun x hx1 hx2 => by rw [mem_swap1]; exact hc.c4 x hx1 hx2,
    fun y hy1 hy2 => by rw [mem_swap1]; exact hc.c3 y hy1 hy2, ?_⟩
  rw [← K_rect_symm, ← hc.c5]
  have heq : (swap1 D).filter (fun z => z.1 ≤ q ∨ z.2 ≤ p') =
      (D.filter (fun z => z.1 ≤ p' ∨ z.2 ≤ q)).image Prod.swap := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, mem_swap1, Finset.mem_image, Prod.swap]
    constructor
    · rintro ⟨hD, hcond⟩
      exact ⟨(y, x), ⟨hD, hcond.symm⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hD, hcond⟩, hpair⟩
      injection hpair with ha hb; subst ha; subst hb
      exact ⟨hD, hcond.symm⟩
  rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]

def RegZonePred (M N p' q p : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1 ≤ p' ∨
  z.2 + 3 ≤ q ∨
  (z.1 ≤ p ∧ z.2 = q) ∨
  (2 ≤ q ∧ z.1 < p ∧ z.2 + 1 = q) ∨
  (2 ≤ q ∧ p = M ∧ z.1 = M ∧ z.2 + 1 = q) ∨
  (3 ≤ q ∧ z.1 ≤ p ∧ z.2 + 2 = q) ∨
  (q + 1 = N ∧ z.1 < p ∧ z.2 = N)

instance instDecidableRegZonePred (M N p' q p : ℕ) : DecidablePred (RegZonePred M N p' q p) := by
  intro z; unfold RegZonePred; infer_instance

def RegZone (M N p' q p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 N)).filter (RegZonePred M N p' q p)

@[simp] lemma mem_RegZone {M N p' q p : ℕ} {z : ℕ × ℕ} :
    z ∈ RegZone M N p' q p ↔ InGrid M N z ∧ RegZonePred M N p' q p z := by
  simp [RegZone, InGrid, and_assoc]

lemma regZone_mono_p {M N p' q p : ℕ} (hp : p < M) :
    RegZone M N p' q p ⊆ RegZone M N p' q (p + 1) := by
  intro z hz
  rw [mem_RegZone] at hz ⊢
  refine ⟨hz.1, ?_⟩
  unfold RegZonePred at *
  omega

def GPlusSide (M : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  (∀ x, 1 ≤ x → x ≤ M → (x, 2) ∈ D ∧ (x, 1) ∉ D) ∧ (1, 5) ∈ D ∧ (1, 3) ∉ D

def SideFor (M : ℕ) (gplus : Bool) (D : Finset (ℕ × ℕ)) : Prop :=
  if gplus = true then GPlusSide M D else True

lemma sideFor_preserved_of_agree {M N : ℕ} {gplus : Bool} {D D' : Finset (ℕ × ℕ)}
    (hM : 1 ≤ M) (hN : 5 ≤ N) (hs : SideFor M gplus D)
    (hagree : ∀ z ∈ RegZone M N 0 5 1, (z ∈ D' ↔ z ∈ D)) :
    SideFor M gplus D' := by
  unfold SideFor at hs ⊢
  by_cases hg : gplus = true
  · rw [if_pos hg] at hs ⊢
    refine ⟨fun x hx1 hx2 => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hagree (x, 2) (mem_RegZone.mpr ⟨⟨hx1, hx2, by omega, by omega⟩, by unfold RegZonePred; omega⟩)]
      exact (hs.1 x hx1 hx2).1
    · rw [hagree (x, 1) (mem_RegZone.mpr ⟨⟨hx1, hx2, by omega, by omega⟩, by unfold RegZonePred; omega⟩)]
      exact (hs.1 x hx1 hx2).2
    · rw [hagree (1, 5) (mem_RegZone.mpr ⟨⟨by omega, hM, by omega, hN⟩, by unfold RegZonePred; omega⟩)]
      exact hs.2.1
    · rw [hagree (1, 3) (mem_RegZone.mpr ⟨⟨by omega, hM, by omega, by omega⟩, by unfold RegZonePred; omega⟩)]
      exact hs.2.2
  · rw [if_neg hg]; trivial

def ValidPass (M N : ℕ) (gplus : Bool) (p' q p : ℕ) : Prop :=
  4 ≤ M ∧ 4 ≤ N ∧ p' + 1 ≤ p ∧ p ≤ M ∧
  ((gplus = false ∧ p' = 0 ∧ q = 2) ∨
   (gplus = true ∧ p' = 0 ∧ q = 5 ∧ 7 ≤ N) ∨
   (gplus = false ∧ p' = 2 ∧ q = 2 ∧ 3 ≤ p) ∨
   (gplus = false ∧ 2 ≤ p' ∧ p' ≤ M - 1 ∧ (p' - 2) % 3 = 0 ∧ 5 ≤ q ∧ q ≤ N ∧ (q - 2) % 3 = 0))

structure QReg (M N : ℕ) (gplus : Bool) (p' q p : ℕ) (D : Finset (ℕ × ℕ)) : Prop where
  vp : ValidPass M N gplus p' q p
  q1 : ∀ x, p' + 1 ≤ x → x ≤ p → (x, q) ∈ D
  q2 : ∀ x, p' + 1 ≤ x → x < p → (x, q - 1) ∉ D
  q3 : p = M → (M, q - 1) ∉ D
  q4 : 5 ≤ q → ∀ x, p' + 1 ≤ x → x ≤ p → (x, q - 2) ∉ D
  q5 : 5 ≤ q → ∀ x, p' + 1 ≤ x → x ≤ M → (x, q - 3) ∈ D
  q6 : 2 ≤ p' → ∀ y, (if 5 ≤ q then q - 3 else q) ≤ y → y ≤ N → (p', y) ∈ D
  q7 : 2 ≤ p' → ∀ y, (if 5 ≤ q then q - 2 else q + 1) ≤ y → y ≤ N → (p' - 1, y) ∉ D
  q8 : 5 ≤ q → ∀ x, p' + 1 ≤ x → x ≤ M → (x, q - 4) ∉ D
  q9 : q + 1 = N → ∀ x, p' + 1 ≤ x → x < p → (x, N) ∉ D
  q_card : 2 ≤ p' →
    (if 5 ≤ q then
      (D.filter (fun z => z.1 ≤ p' ∨ z.2 ≤ q - 3)).card = K_rect M N ((p' - 2) / 3) ((q - 5) / 3)
     else
      (∀ y, 1 ≤ y → y ≤ N → (2, y) ∈ D ∧ (1, y) ∉ D))

lemma qreg_q_cases {M N : ℕ} {gplus : Bool} {p' q p : ℕ} (hv : ValidPass M N gplus p' q p) :
    q = 2 ∨ 5 ≤ q := by
  unfold ValidPass at hv; omega

lemma qreg_p'_cases {M N : ℕ} {gplus : Bool} {p' q p : ℕ} (hv : ValidPass M N gplus p' q p) :
    p' = 0 ∨ 2 ≤ p' := by
  unfold ValidPass at hv; omega

lemma qreg_to_cornerReg {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hD_grid : ∀ z ∈ D, InGrid M N z)
    (hq : QReg M N false p' q M D) (hp'2 : 2 ≤ p') (hq_lt : q ≤ N - 1) :
    CornerReg M N p' q D := by
  have hv := hq.vp
  unfold ValidPass at hv
  rcases hv.2.2.2.2 with ⟨_, hp'0, _⟩ | ⟨hg, _⟩ | ⟨_, rfl, rfl, _⟩ | ⟨_, _, hp'hi, hp'm, hq5, _, hqm⟩
  · omega
  · nomatch hg
  · refine ⟨by omega, by omega, by decide, by omega, hq_lt, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx1 hx2
      by_cases hx2' : x = 2
      · subst hx2'; exact (hq.q_card (le_refl 2) 2 (by omega) (by omega)).1
      · exact hq.q1 x (by omega) hx2
    · intro y hy1 hy2; exact (hq.q_card (le_refl 2) y (by omega) hy2).1
    · intro x hx1 hx2
      by_cases hxM : x = M
      · subst hxM; exact hq.q3 rfl
      · exact hq.q2 x hx1 (by omega)
    · intro y hy1 hy2; exact (hq.q_card (le_refl 2) y (by omega) hy2).2
    · have hc := hq.q_card (le_refl 2)
      simp only [show ¬ (5 ≤ 2) by decide, ↓reduceIte] at hc
      let S1 : Finset (ℕ × ℕ) := (Finset.Icc 1 N).image (fun y => (2, y))
      let S2 : Finset (ℕ × ℕ) := (Finset.Icc 3 M).image (fun x => (x, 2))
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro z h1 h2
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h2
        rw [Finset.mem_Icc] at hx; injection heq; omega
      have heq : D.filter (fun z => z.1 ≤ 2 ∨ z.2 ≤ 2) = S1 ∪ S2 := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_union, S1, S2, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨hD, hle⟩
          have hg := hD_grid (x, y) hD; unfold InGrid at hg
          by_cases hx2 : x ≤ 2
          · by_cases hx1 : x = 1
            · subst hx1; exact absurd hD (hc y hg.2.2.1 hg.2.2.2).2
            · have : x = 2 := by omega
              subst this; exact Or.inl ⟨y, ⟨hg.2.2.1, hg.2.2.2⟩, rfl⟩
          · have hy2 : y ≤ 2 := by omega
            by_cases hy1 : y = 1
            · subst hy1
              by_cases hxM : x = M
              · subst hxM; exact absurd hD (hq.q3 rfl)
              · exact absurd hD (hq.q2 x (by omega) (by omega))
            · have : y = 2 := by omega
              subst this; exact Or.inr ⟨x, ⟨by omega, hg.2.1⟩, rfl⟩
        · rintro (⟨y', ⟨hy1, hy2⟩, hpair⟩ | ⟨x', ⟨hx1, hx2⟩, hpair⟩)
          · injection hpair with hx hy; subst hx; subst hy
            exact ⟨(hc y' hy1 hy2).1, Or.inl (le_refl 2)⟩
          · injection hpair with hx hy; subst hx; subst hy
            exact ⟨hq.q1 x' hx1 hx2, Or.inr (le_refl 2)⟩
      rw [heq, Finset.card_union_of_disjoint hdisj]
      have hc1 : S1.card = N := by
        rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Nat.card_Icc]; omega
      have hc2 : S2.card = M - 2 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Nat.card_Icc]; omega
      rw [hc1, hc2]
      show N + (M - 2) = K_rect M N 0 0
      rw [K_rect_zero_zero (by omega) (by omega)]; omega
  · refine ⟨hp'2, hp'hi, hp'm, by omega, hq_lt, hqm, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx1 hx2
      by_cases hxp : x = p'
      · subst hxp
        exact hq.q6 hp'2 q (by simp [hq5]) (by omega)
      · exact hq.q1 x (by omega) hx2
    · intro y hy1 hy2
      exact hq.q6 hp'2 y (by simp [hq5]; omega) hy2
    · intro x hx1 hx2
      by_cases hxM : x = M
      · subst hxM; exact hq.q3 rfl
      · exact hq.q2 x hx1 (by omega)
    · intro y hy1 hy2
      exact hq.q7 hp'2 y (by simp [hq5]; omega) hy2
    · have hc := hq.q_card hp'2
      simp only [hq5, ↓reduceIte] at hc
      let S_prev := D.filter (fun z => z.1 ≤ p' ∨ z.2 ≤ q - 3)
      let S_add : Finset (ℕ × ℕ) := (Finset.Icc (p' + 1) M).image (fun x => (x, q))
      have hdisj : Disjoint S_prev S_add := by
        rw [Finset.disjoint_left]; intro z h1 h2
        obtain ⟨_, hle⟩ := Finset.mem_filter.mp h1
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
        rw [Finset.mem_Icc] at hx; omega
      have heq : D.filter (fun z => z.1 ≤ p' ∨ z.2 ≤ q) = S_prev ∪ S_add := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_union, S_prev, S_add, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨hD, hle⟩
          have hg := hD_grid (x, y) hD; unfold InGrid at hg
          by_cases hprev : x ≤ p' ∨ y ≤ q - 3
          · exact Or.inl ⟨hD, hprev⟩
          · have hxp : p' + 1 ≤ x := by omega
            have hy_range : y = q - 2 ∨ y = q - 1 ∨ y = q := by omega
            rcases hy_range with rfl | rfl | rfl
            · exact absurd hD (hq.q4 hq5 x hxp hg.2.1)
            · by_cases hxM : x = M
              · subst hxM; exact absurd hD (hq.q3 rfl)
              · exact absurd hD (hq.q2 x hxp (by omega))
            · exact Or.inr ⟨x, ⟨hxp, hg.2.1⟩, rfl⟩
        · rintro (⟨hD, hprev⟩ | ⟨x', ⟨hx1, hx2⟩, hpair⟩)
          · exact ⟨hD, by omega⟩
          · injection hpair with hx hy; subst hx; subst hy
            exact ⟨hq.q1 x' hx1 hx2, Or.inr (le_refl q)⟩
      rw [heq, Finset.card_union_of_disjoint hdisj, hc]
      have hc_add : S_add.card = M - p' := by
        rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Nat.card_Icc]; omega
      rw [hc_add]
      let a := (p' - 2) / 3
      let b0 := (q - 5) / 3
      have hp'_eq : p' = 3 * a + 2 := by dsimp [a]; omega
      have hqb : (q - 2) / 3 = b0 + 1 := by dsimp [b0]; omega
      have ha_M : 3 * a + 2 ≤ M := by omega
      have hb0_N : 3 * (b0 + 1) + 2 ≤ N := by dsimp [b0]; omega
      have ha_id : (3 * a + 2 - 2) / 3 = a := by omega
      rw [hqb, hp'_eq, ha_id]
      exact (K_rect_step_b ha_M hb0_N).symm

lemma cornerReg_to_qreg_if_mem {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D)
    (hc : CornerReg M N p' q D) (hq3 : q + 3 ≤ N) (hmem : (p' + 1, q + 3) ∈ D) :
    QReg M N false p' (q + 3) (p' + 1) D := by
  have hp'2 : 2 ≤ p' := hc.hp'_lo
  have hp'hi : p' ≤ M - 1 := hc.hp'_hi
  have hq2 : 2 ≤ q := hc.hq_lo
  have hnot_q4 : (p' + 1, q + 1) ∉ D := by
    intro hv
    let v := (p' + 1, q + 1)
    let anc := (p', q + 1)
    have hanc_mem : anc ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hc.c2 (q + 1) (by omega) (by omega)⟩
    apply mcdsG_not_mem hm hv hanc_mem trivial
    · intro z hz
      by_cases hzv : z = v
      · subst hzv; right
        exact ⟨anc, hanc_mem, by unfold Adj1; dsimp [anc, v]; omega⟩
      · rcases hm.1.2.1 z hz with hzD | ⟨u, huD, hadj⟩
        · left; exact Finset.mem_erase.mpr ⟨hzv, hzD⟩
        · by_cases huv : u = v
          · subst huv
            unfold InGrid at hz
            have hcases : z = (p', q + 1) ∨ z = (p' + 2, q + 1) ∨ z = (p' + 1, q) ∨ z = (p' + 1, q + 2) := by
              unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; simp only [v, Prod.mk.injEq] at hadj ⊢; omega
            rcases hcases with rfl | rfl | rfl | rfl
            · left; exact hanc_mem
            · right; refine ⟨(p' + 2, q), Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hc.c1 (p' + 2) (by omega) hz.2.1⟩, ?_⟩
              unfold Adj1; dsimp; omega
            · right; refine ⟨(p', q), Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hc.c1 p' (le_refl _) (by omega)⟩, ?_⟩
              unfold Adj1; dsimp; omega
            · right; refine ⟨(p' + 1, q + 3), Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hmem⟩, ?_⟩
              unfold Adj1; dsimp; omega
          · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD⟩, hadj⟩
    · intro w hw hadj
      have hadj1 := adjG_false.mp hadj
      have hw_grid := hm.1.1 w (Finset.mem_of_mem_erase hw)
      unfold InGrid at hw_grid
      have hw_cases : w = (p', q + 1) ∨ w = (p' + 2, q + 1) ∨ w = (p' + 1, q) ∨ w = (p' + 1, q + 2) := by
        unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; dsimp [v] at hadj1; simp only [Prod.mk.injEq] at hadj1 ⊢; omega
      have hp'q : (p', q) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hc.c1 p' (le_refl _) (by omega)⟩
      have hp'1q : (p' + 1, q) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hc.c1 (p' + 1) (by omega) (by omega)⟩
      rcases hw_cases with rfl | rfl | rfl | rfl
      · exact ReachG.refl hanc_mem
      · have hp'2q : (p' + 2, q) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hc.c1 (p' + 2) (by omega) hw_grid.2.1⟩
        exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
          (ReachG.step hp'2q (Or.inl (by unfold Adj1; dsimp; omega))
            (ReachG.step hp'1q (Or.inl (by unfold Adj1; dsimp; omega))
              (ReachG.step hp'q (Or.inl (by unfold Adj1; dsimp [anc]; omega)) (ReachG.refl hanc_mem))))
      · exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
          (ReachG.step hp'q (Or.inl (by unfold Adj1; dsimp [anc]; omega)) (ReachG.refl hanc_mem))
      · have hp'1q3 : (p' + 1, q + 3) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hmem⟩
        have hp'q3 : (p', q + 3) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hc.c2 (q + 3) (by omega) hq3⟩
        have hp'q2 : (p', q + 2) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hc.c2 (q + 2) (by omega) (by omega)⟩
        exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
          (ReachG.step hp'1q3 (Or.inl (by unfold Adj1; dsimp; omega))
            (ReachG.step hp'q3 (Or.inl (by unfold Adj1; dsimp; omega))
              (ReachG.step hp'q2 (Or.inl (by unfold Adj1; dsimp [anc]; omega)) (ReachG.refl hanc_mem))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hM, hN, le_rfl, by omega, Or.inr (Or.inr (Or.inr ⟨rfl, hp'2, hp'hi, hc.hp'_mod, by omega, hq3, ?_⟩))⟩
    have := hc.hq_mod; omega
  · intro x hx1 hx2; have : x = p' + 1 := by omega
    subst this; exact hmem
  · intro x hx1 hx2; omega
  · intro hpM hMq2
    let v := (M, q + 2)
    let anc := (M, q + 3)
    have hMv : (M, q + 3) ∈ D := by rw [← hpM]; exact hmem
    have hanc_mem : anc ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hMv⟩
    apply mcdsG_not_mem hm hMq2 hanc_mem trivial
    · intro z hz
      by_cases hzv : z = v
      · subst hzv; right; exact ⟨anc, hanc_mem, by unfold Adj1; dsimp [anc, v]; omega⟩
      · rcases hm.1.2.1 z hz with hzD | ⟨u, huD, hadj⟩
        · left; exact Finset.mem_erase.mpr ⟨hzv, hzD⟩
        · by_cases huv : u = v
          · subst huv
            unfold InGrid at hz
            have hcases : z = (M - 1, q + 2) ∨ z = (M, q + 1) ∨ z = (M, q + 3) := by
              unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; simp only [v, Prod.mk.injEq] at hadj hz ⊢; omega
            rcases hcases with rfl | rfl | rfl
            · left; refine Finset.mem_erase.mpr ⟨by intro h; injection h; omega, ?_⟩
              have hp'M1 : p' = M - 1 := by omega
              rw [← hp'M1]; exact hc.c2 (q + 2) (by omega) (by omega)
            · right; refine ⟨(M - 1, q + 1), Finset.mem_erase.mpr ⟨by intro h; injection h; omega, ?_⟩, by unfold Adj1; dsimp; omega⟩
              have hp'M1 : p' = M - 1 := by omega
              rw [← hp'M1]; exact hc.c2 (q + 1) (by omega) (by omega)
            · left; exact hanc_mem
          · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD⟩, hadj⟩
    · intro w hw hadj
      have hadj1 := adjG_false.mp hadj
      have hw_grid := hm.1.1 w (Finset.mem_of_mem_erase hw)
      unfold InGrid at hw_grid
      have hw_cases : w = (M - 1, q + 2) ∨ w = (M, q + 1) ∨ w = (M, q + 3) := by
        unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; dsimp [v] at hadj1; simp only [Prod.mk.injEq] at hadj1 hw_grid ⊢; omega
      rcases hw_cases with rfl | rfl | rfl
      · have hp'M1 : p' = M - 1 := by omega
        have hp'q3 : (M - 1, q + 3) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, by rw [← hp'M1]; exact hc.c2 (q + 3) (by omega) hq3⟩
        exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
          (ReachG.step hp'q3 (Or.inl (by unfold Adj1; dsimp [anc]; omega)) (ReachG.refl hanc_mem))
      · have hM_eq : M = p' + 1 := hpM.symm
        rw [hM_eq] at hw
        exact absurd (Finset.mem_of_mem_erase hw) hnot_q4
      · exact ReachG.refl hanc_mem
  · intro _ x hx1 hx2; have : x = p' + 1 := by omega
    subst this; exact hnot_q4
  · intro _ x hx1 hx2; rw [show q + 3 - 3 = q by omega]; exact hc.c1 x (by omega) hx2
  · intro _; simp only [show 5 ≤ q + 3 by omega, ↓reduceIte, show q + 3 - 3 = q by omega]
    exact hc.c2
  · intro _; simp only [show 5 ≤ q + 3 by omega, ↓reduceIte, show q + 3 - 2 = q + 1 by omega]
    exact hc.c4
  · intro _ x hx1 hx2; rw [show q + 3 - 4 = q - 1 by omega]; exact hc.c3 x hx1 hx2
  · intro _ x hx1 hx2; omega
  · intro _; simp only [show 5 ≤ q + 3 by omega, ↓reduceIte, show q + 3 - 3 = q by omega,
      show q + 3 - 5 = q - 2 by omega]
    exact hc.c5

-- ============================================================================
-- Path Splitting, MobilePair, L2, and MV
-- ============================================================================

lemma split_last_in_R {gplus : Bool} {S R : Finset (ℕ × ℕ)} {P : List (ℕ × ℕ)} {u v : ℕ × ℕ}
    (hp : IsPathG gplus S P u v) (hu : u ∈ R) (hv : v ∉ R) :
    ∃ (P_pre : List (ℕ × ℕ)) (w_r v_mob : ℕ × ℕ) (P_post : List (ℕ × ℕ)),
      P = P_pre ++ w_r :: v_mob :: P_post ∧
      w_r ∈ R ∧ v_mob ∉ R ∧ (∀ z ∈ P_post, z ∉ R) ∧
      AdjG gplus w_r v_mob ∧
      ReachG gplus (S.erase v_mob) u w_r ∧
      ((P_post = [] ∧ v_mob = v) ∨
       ∃ v_next P_post', P_post = v_next :: P_post' ∧
         AdjG gplus v_mob v_next ∧ v_next ∈ S.erase v_mob ∧
         ReachG gplus (S.erase v_mob) v_next v) := by
  obtain ⟨⟨hne, hhead, hlast, hmem, hchain⟩, hnd⟩ := hp
  have hex_split : ∀ L : List (ℕ × ℕ), L ≠ [] → L.getLast? = some v → (∃ z ∈ L, z ∈ R) →
      ∃ P1 w_r v_mob P2, L = P1 ++ w_r :: v_mob :: P2 ∧ w_r ∈ R ∧ v_mob ∉ R ∧ (∀ z ∈ P2, z ∉ R) := by
    intro L
    induction L with
    | nil => intro h; contradiction
    | cons a t ih =>
      intro _ hl hexR
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
        obtain ⟨z, hz, hzR⟩ := hexR
        simp only [List.mem_singleton] at hz; subst hz
        exact absurd hzR hv
      | cons b t' =>
        by_cases hex_t : ∃ z ∈ b :: t', z ∈ R
        · obtain ⟨P1, w_r, v_mob, P2, heq, hwr, hvm, hp2⟩ := ih (by simp) (by simpa using hl) hex_t
          exact ⟨a :: P1, w_r, v_mob, P2, by rw [heq]; rfl, hwr, hvm, hp2⟩
        · have hall_not : ∀ z ∈ b :: t', z ∉ R := fun z hz hzR => hex_t ⟨z, hz, hzR⟩
          have haR : a ∈ R := by
            obtain ⟨z, hz, hzR⟩ := hexR
            rcases List.mem_cons.mp hz with rfl | ht
            · exact hzR
            · exact absurd hzR (hall_not z ht)
          exact ⟨[], a, b, t', rfl, haR, hall_not b List.mem_cons_self,
            fun z hz => hall_not z (List.mem_cons_of_mem b hz)⟩
  have hu_memP : u ∈ P := by
    cases P with
    | nil => contradiction
    | cons a _ => simp at hhead; subst hhead; exact List.mem_cons_self
  obtain ⟨P1, w_r, v_mob, P2, rfl, hwr, hvm, hp2⟩ := hex_split P hne hlast ⟨u, hu_memP, hu⟩
  -- Extract adjacency w_r -- v_mob, prefix walk, and suffix walk:
  have hnd_sub := List.nodup_append.mp hnd
  have hv_not_P1 : v_mob ∉ P1 := fun hm => (hnd_sub.2.2 _ hm _ (List.mem_cons_of_mem w_r List.mem_cons_self)) rfl
  have hnd_tail : (w_r :: v_mob :: P2).Nodup := hnd_sub.2.1
  obtain ⟨hwr_not, hnd_v2⟩ := List.nodup_cons.mp hnd_tail
  obtain ⟨hvm_not_P2, _⟩ := List.nodup_cons.mp hnd_v2
  have hwr_ne_vm : w_r ≠ v_mob := fun h => hwr_not (h ▸ List.mem_cons_self)
  have hchain_tail : (w_r :: v_mob :: P2).IsChain (AdjG gplus) := List.IsChain.right_of_append hchain
  have hadj_wv : AdjG gplus w_r v_mob := by cases hchain_tail with | cons_cons h _ => exact h
  have hpre_walk : IsWalkG gplus (S.erase v_mob) (P1 ++ [w_r]) u w_r := by
    refine ⟨by simp, ?_, by simp, ?_, ?_⟩
    · cases P1 with
      | nil => simpa using hhead
      | cons x xs => simpa using hhead
    · intro z hz
      rw [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz1 | rfl
      · exact Finset.mem_erase.mpr ⟨fun h => hv_not_P1 (h ▸ hz1), hmem z (by simp [hz1])⟩
      · exact Finset.mem_erase.mpr ⟨hwr_ne_vm, hmem z (by simp)⟩
    · have heq_app : P1 ++ w_r :: v_mob :: P2 = (P1 ++ [w_r]) ++ (v_mob :: P2) := by simp
      rw [heq_app] at hchain
      exact List.IsChain.left_of_append hchain
  refine ⟨P1, w_r, v_mob, P2, rfl, hwr, hvm, hp2, hadj_wv, walkG_to_reachG hpre_walk, ?_⟩
  cases P2 with
  | nil =>
    left
    have hlast_eq : (P1 ++ [w_r, v_mob]).getLast? = some v_mob := by
      rw [show P1 ++ [w_r, v_mob] = (P1 ++ [w_r]) ++ [v_mob] by simp,
          List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
    rw [hlast_eq, Option.some.injEq] at hlast
    exact ⟨rfl, hlast⟩
  | cons v_next P2' =>
    right
    have hchain_v2 : (v_mob :: v_next :: P2').IsChain (AdjG gplus) := by
      cases hchain_tail with | cons_cons _ hc => exact hc
    have hadj_vn : AdjG gplus v_mob v_next := by cases hchain_v2 with | cons_cons h _ => exact h
    have hchain_p2' : (v_next :: P2').IsChain (AdjG gplus) := by cases hchain_v2 with | cons_cons _ hc => exact hc
    have hvn_mem : v_next ∈ S.erase v_mob := Finset.mem_erase.mpr
      ⟨fun h => hvm_not_P2 (h ▸ List.mem_cons_self), hmem v_next (by simp)⟩
    have hlast_p2' : (v_next :: P2').getLast? = some v := by
      have heq_l : (P1 ++ w_r :: v_mob :: v_next :: P2').getLast? = (v_next :: P2').getLast? := by
        rw [show P1 ++ w_r :: v_mob :: v_next :: P2' = (P1 ++ [w_r, v_mob]) ++ (v_next :: P2') by simp,
            List.getLast?_append_of_ne_nil _ (by simp)]
      rwa [← heq_l]
    have hsuf_walk : IsWalkG gplus (S.erase v_mob) (v_next :: P2') v_next v := by
      refine ⟨by simp, rfl, hlast_p2', ?_, hchain_p2'⟩
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun h => hvm_not_P2 (h ▸ hz), hmem z (by simp [hz])⟩
    exact ⟨v_next, P2', rfl, hadj_vn, hvn_mem, walkG_to_reachG hsuf_walk⟩

lemma not_adj_reg_of_min_irreg {gplus : Bool} {S R : Finset (ℕ × ℕ)}
    {P1 : List (ℕ × ℕ)} {w_r v_mob v_next : ℕ × ℕ} {P2' : List (ℕ × ℕ)} {u v : ℕ × ℕ}
    (hwalkP : IsWalkG gplus S (P1 ++ w_r :: v_mob :: v_next :: P2') u v)
    (hmin : ∀ Q, IsWalkG gplus S Q u v → irregCount R (P1 ++ w_r :: v_mob :: v_next :: P2') ≤ irregCount R Q)
    (hvm : v_mob ∉ R)
    {w'_r : ℕ × ℕ} (hreach : ReachG gplus (R ∩ S) u w'_r) :
    ¬ AdjG gplus w'_r v_next := by
  intro hadj
  obtain ⟨W, hwW⟩ := reachG_to_walkG hreach
  let Q := W ++ v_next :: P2'
  have hwalkQ : IsWalkG gplus S Q u v := by
    refine ⟨by simp [Q], ?_, ?_, ?_, ?_⟩
    · cases W with
      | nil => exact absurd rfl hwW.1
      | cons a _ => simpa [Q] using hwW.2.1
    · have heqQ : (W ++ v_next :: P2').getLast? = (v_next :: P2').getLast? :=
        List.getLast?_append_of_ne_nil _ (by simp)
      have heqP : (P1 ++ w_r :: v_mob :: v_next :: P2').getLast? = (v_next :: P2').getLast? := by
        rw [show P1 ++ w_r :: v_mob :: v_next :: P2' = (P1 ++ [w_r, v_mob]) ++ (v_next :: P2') by simp,
            List.getLast?_append_of_ne_nil _ (by simp)]
      rw [heqQ, ← heqP]; exact hwalkP.2.2.1
    · intro z hz
      rw [List.mem_append] at hz
      rcases hz with hzW | hz2
      · exact (Finset.mem_inter.mp (hwW.2.2.2.1 z hzW)).2
      · exact hwalkP.2.2.2.1 z (by simp [hz2])
    · have hchain2 : (v_next :: P2').IsChain (AdjG gplus) := by
        have hc := List.IsChain.right_of_append hwalkP.2.2.2.2
        cases hc with | cons_cons _ hc1 => cases hc1 with | cons_cons _ hc2 => exact hc2
      exact List.IsChain.append hwW.2.2.2.2 hchain2 (fun x hx y hy => by
        rw [hwW.2.2.1, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy; exact hadj)
  have hirrW : irregCount R W = 0 :=
    irregCount_eq_zero_of_subset (fun z hz => (Finset.mem_inter.mp (hwW.2.2.2.1 z hz)).1)
  have hirrQ : irregCount R Q = irregCount R (v_next :: P2') := by
    simp [Q, irregCount_append, hirrW]
  have hirrP : irregCount R (v_next :: P2') + 1 ≤ irregCount R (P1 ++ w_r :: v_mob :: v_next :: P2') := by
    rw [irregCount_append]
    have : irregCount R (w_r :: v_mob :: v_next :: P2') ≥ 1 + irregCount R (v_next :: P2') := by
      unfold irregCount
      simp only [List.filter_cons, hvm]
      by_cases hwr_in : w_r ∉ R <;> simp [hwr_in] <;> omega
    omega
  have := hmin Q hwalkQ
  omega

def MobilePair (M N : ℕ) (gplus : Bool) (R D : Finset (ℕ × ℕ)) (v b_v f_v : ℕ × ℕ) : Prop :=
  v ∈ D ∧ v ∉ R ∧ b_v ∈ D.erase v ∧ f_v ∈ D.erase v ∧
  Dom1 M N (D.erase v) ∧
  ∀ w ∈ D.erase v, AdjG gplus w v →
    ReachG gplus (D.erase v) w b_v ∨ ReachG gplus (D.erase v) w f_v

lemma mobilePair_horizT {M N : ℕ} {gplus : Bool} {R D : Finset (ℕ × ℕ)} {x y : ℕ}
    (hg_not : gplus = true → (x, y) ≠ (1, 2) ∧ (x, y) ≠ (1, 5))
    (hdomD : Dom1 M N D) (hvD : (x, y) ∈ D) (hvR : (x, y) ∉ R)
    (hx1 : 2 ≤ x) (_hx2 : x ≤ M - 1) (hy1 : 2 ≤ y) (_hy2 : y ≤ N - 1)
    (h_up : (x - 1, y) ∈ D) (h_dn : (x + 1, y) ∈ D)
    (h_ul : (x - 1, y - 1) ∈ D) (h_ur : (x - 1, y + 1) ∈ D) :
    MobilePair M N gplus R D (x, y) (x - 1, y) (x + 1, y) := by
  let v := (x, y)
  have hb : (x - 1, y) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_up⟩
  have hf : (x + 1, y) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_dn⟩
  have hul : (x - 1, y - 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_ul⟩
  have hur : (x - 1, y + 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_ur⟩
  refine ⟨hvD, hvR, hb, hf, ?_, ?_⟩
  · intro z hz
    by_cases hzv : z = v
    · subst hzv; right; exact ⟨(x - 1, y), hb, by unfold Adj1; dsimp [v]; omega⟩
    · rcases hdomD z hz with hzD | ⟨u, huD, hadj⟩
      · left; exact Finset.mem_erase.mpr ⟨hzv, hzD⟩
      · by_cases huv : u = v
        · subst huv
          have hcases : z = (x - 1, y) ∨ z = (x + 1, y) ∨ z = (x, y - 1) ∨ z = (x, y + 1) := by
            unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; simp only [v, Prod.mk.injEq] at hadj ⊢; omega
          rcases hcases with rfl | rfl | rfl | rfl
          · left; exact hb
          · left; exact hf
          · right; exact ⟨(x - 1, y - 1), hul, by unfold Adj1; dsimp; omega⟩
          · right; exact ⟨(x - 1, y + 1), hur, by unfold Adj1; dsimp; omega⟩
        · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD⟩, hadj⟩
  · intro w hw hadj
    have hadj1 : Adj1 w v := by
      rcases hadj with h1 | ⟨hg, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
      · exact h1
      · exact absurd hv1 (hg_not hg).2
      · exact absurd hv1 (hg_not hg).1
    have hcases : w = (x - 1, y) ∨ w = (x + 1, y) ∨ w = (x, y - 1) ∨ w = (x, y + 1) := by
      unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; simp only [v, Prod.mk.injEq] at hadj1 ⊢; omega
    rcases hcases with rfl | rfl | rfl | rfl
    · left; exact ReachG.refl hb
    · right; exact ReachG.refl hf
    · left
      exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hul (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hb))
    · left
      exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hur (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hb))

lemma mobilePair_horizT_right {M N : ℕ} {gplus : Bool} {R D : Finset (ℕ × ℕ)} {x : ℕ}
    (hN : 4 ≤ N) (hgridD : ∀ z ∈ D, InGrid M N z)
    (hg_not : gplus = true → (x, N) ≠ (1, 2) ∧ (x, N) ≠ (1, 5))
    (hdomD : Dom1 M N D) (hvD : (x, N) ∈ D) (hvR : (x, N) ∉ R)
    (hx1 : 2 ≤ x) (_hx2 : x ≤ M - 1)
    (h_up : (x - 1, N) ∈ D) (h_dn : (x + 1, N) ∈ D) (h_ul : (x - 1, N - 1) ∈ D) :
    MobilePair M N gplus R D (x, N) (x - 1, N) (x + 1, N) := by
  let v := (x, N)
  have hb : (x - 1, N) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_up⟩
  have hf : (x + 1, N) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_dn⟩
  have hul : (x - 1, N - 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_ul⟩
  refine ⟨hvD, hvR, hb, hf, ?_, ?_⟩
  · intro z hz
    by_cases hzv : z = v
    · subst hzv; right; exact ⟨(x - 1, N), hb, by unfold Adj1; dsimp [v]; omega⟩
    · rcases hdomD z hz with hzD | ⟨u, huD, hadj⟩
      · left; exact Finset.mem_erase.mpr ⟨hzv, hzD⟩
      · by_cases huv : u = v
        · subst huv
          unfold InGrid at hz
          have hcases : z = (x - 1, N) ∨ z = (x + 1, N) ∨ z = (x, N - 1) := by
            unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; simp only [v, Prod.mk.injEq] at hadj hz ⊢; omega
          rcases hcases with rfl | rfl | rfl
          · left; exact hb
          · left; exact hf
          · right; exact ⟨(x - 1, N - 1), hul, by unfold Adj1; dsimp; omega⟩
        · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD⟩, hadj⟩
  · intro w hw hadj
    have hwg := hgridD w (Finset.mem_of_mem_erase hw)
    unfold InGrid at hwg
    have hadj1 : Adj1 w v := by
      rcases hadj with h1 | ⟨hg, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
      · exact h1
      · exact absurd hv1 (hg_not hg).2
      · exact absurd hv1 (hg_not hg).1
    have hcases : w = (x - 1, N) ∨ w = (x + 1, N) ∨ w = (x, N - 1) := by
      unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; simp only [v, Prod.mk.injEq] at hadj1 hwg ⊢; omega
    rcases hcases with rfl | rfl | rfl
    · left; exact ReachG.refl hb
    · right; exact ReachG.refl hf
    · left
      exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hul (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hb))

lemma mobilePair_vertT {M N : ℕ} {gplus : Bool} {R D : Finset (ℕ × ℕ)} {x y : ℕ}
    (hg_not : gplus = true → (x, y) ≠ (1, 2) ∧ (x, y) ≠ (1, 5))
    (hdomD : Dom1 M N D) (hvD : (x, y) ∈ D) (hvR : (x, y) ∉ R)
    (hx1 : 2 ≤ x) (_hx2 : x ≤ M - 1) (hy1 : 2 ≤ y) (_hy2 : y ≤ N - 1)
    (h_lf : (x, y - 1) ∈ D) (h_rt : (x, y + 1) ∈ D)
    (h_ul : (x - 1, y - 1) ∈ D) (h_dl : (x + 1, y - 1) ∈ D) :
    MobilePair M N gplus R D (x, y) (x, y - 1) (x, y + 1) := by
  let v := (x, y)
  have hb : (x, y - 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_lf⟩
  have hf : (x, y + 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_rt⟩
  have hul : (x - 1, y - 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_ul⟩
  have hdl : (x + 1, y - 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_dl⟩
  refine ⟨hvD, hvR, hb, hf, ?_, ?_⟩
  · intro z hz
    by_cases hzv : z = v
    · subst hzv; right; exact ⟨(x, y - 1), hb, by unfold Adj1; dsimp [v]; omega⟩
    · rcases hdomD z hz with hzD | ⟨u, huD, hadj⟩
      · left; exact Finset.mem_erase.mpr ⟨hzv, hzD⟩
      · by_cases huv : u = v
        · subst huv
          have hcases : z = (x - 1, y) ∨ z = (x + 1, y) ∨ z = (x, y - 1) ∨ z = (x, y + 1) := by
            unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; simp only [v, Prod.mk.injEq] at hadj ⊢; omega
          rcases hcases with rfl | rfl | rfl | rfl
          · right; exact ⟨(x - 1, y - 1), hul, by unfold Adj1; dsimp; omega⟩
          · right; exact ⟨(x + 1, y - 1), hdl, by unfold Adj1; dsimp; omega⟩
          · left; exact hb
          · left; exact hf
        · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD⟩, hadj⟩
  · intro w hw hadj
    have hadj1 : Adj1 w v := by
      rcases hadj with h1 | ⟨hg, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
      · exact h1
      · exact absurd hv1 (hg_not hg).2
      · exact absurd hv1 (hg_not hg).1
    have hcases : w = (x - 1, y) ∨ w = (x + 1, y) ∨ w = (x, y - 1) ∨ w = (x, y + 1) := by
      unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; simp only [v, Prod.mk.injEq] at hadj1 ⊢; omega
    rcases hcases with rfl | rfl | rfl | rfl
    · left
      exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hul (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hb))
    · left
      exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hdl (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hb))
    · left; exact ReachG.refl hb
    · right; exact ReachG.refl hf

lemma mobilePair_vertT_bot {M N : ℕ} {gplus : Bool} {R D : Finset (ℕ × ℕ)} {y : ℕ}
    (hM : 4 ≤ M) (hgridD : ∀ z ∈ D, InGrid M N z)
    (hg_not : gplus = true → (M, y) ≠ (1, 2) ∧ (M, y) ≠ (1, 5))
    (hdomD : Dom1 M N D) (hvD : (M, y) ∈ D) (hvR : (M, y) ∉ R)
    (hy1 : 2 ≤ y) (_hy2 : y ≤ N - 1)
    (h_lf : (M, y - 1) ∈ D) (h_rt : (M, y + 1) ∈ D) (h_ul : (M - 1, y - 1) ∈ D) :
    MobilePair M N gplus R D (M, y) (M, y - 1) (M, y + 1) := by
  let v := (M, y)
  have hb : (M, y - 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_lf⟩
  have hf : (M, y + 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_rt⟩
  have hul : (M - 1, y - 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_ul⟩
  refine ⟨hvD, hvR, hb, hf, ?_, ?_⟩
  · intro z hz
    by_cases hzv : z = v
    · subst hzv; right; exact ⟨(M, y - 1), hb, by unfold Adj1; dsimp [v]; omega⟩
    · rcases hdomD z hz with hzD | ⟨u, huD, hadj⟩
      · left; exact Finset.mem_erase.mpr ⟨hzv, hzD⟩
      · by_cases huv : u = v
        · subst huv
          unfold InGrid at hz
          have hcases : z = (M - 1, y) ∨ z = (M, y - 1) ∨ z = (M, y + 1) := by
            unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; simp only [v, Prod.mk.injEq] at hadj hz ⊢; omega
          rcases hcases with rfl | rfl | rfl
          · right; exact ⟨(M - 1, y - 1), hul, by unfold Adj1; dsimp; omega⟩
          · left; exact hb
          · left; exact hf
        · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD⟩, hadj⟩
  · intro w hw hadj
    have hwg := hgridD w (Finset.mem_of_mem_erase hw)
    unfold InGrid at hwg
    have hadj1 : Adj1 w v := by
      rcases hadj with h1 | ⟨hg, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
      · exact h1
      · exact absurd hv1 (hg_not hg).2
      · exact absurd hv1 (hg_not hg).1
    have hcases : w = (M - 1, y) ∨ w = (M, y - 1) ∨ w = (M, y + 1) := by
      unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; simp only [v, Prod.mk.injEq] at hadj1 hwg ⊢; omega
    rcases hcases with rfl | rfl | rfl
    · left
      exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hul (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hb))
    · left; exact ReachG.refl hb
    · right; exact ReachG.refl hf

lemma mobilePair_vertT_top {M N : ℕ} {gplus : Bool} {R D : Finset (ℕ × ℕ)} {y : ℕ}
    (hgridD : ∀ z ∈ D, InGrid M N z)
    (hg_not : gplus = true → (1, y) ≠ (1, 2) ∧ (1, y) ≠ (1, 5))
    (hdomD : Dom1 M N D) (hvD : (1, y) ∈ D) (hvR : (1, y) ∉ R)
    (hy1 : 2 ≤ y) (_hy2 : y ≤ N - 1)
    (h_lf : (1, y - 1) ∈ D) (h_rt : (1, y + 1) ∈ D) (h_dl : (2, y - 1) ∈ D) :
    MobilePair M N gplus R D (1, y) (1, y - 1) (1, y + 1) := by
  let v := (1, y)
  have hb : (1, y - 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_lf⟩
  have hf : (1, y + 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_rt⟩
  have hdl : (2, y - 1) ∈ D.erase v := Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h_dl⟩
  refine ⟨hvD, hvR, hb, hf, ?_, ?_⟩
  · intro z hz
    by_cases hzv : z = v
    · subst hzv; right; exact ⟨(1, y - 1), hb, by unfold Adj1; dsimp [v]; omega⟩
    · rcases hdomD z hz with hzD | ⟨u, huD, hadj⟩
      · left; exact Finset.mem_erase.mpr ⟨hzv, hzD⟩
      · by_cases huv : u = v
        · subst huv
          unfold InGrid at hz
          have hcases : z = (2, y) ∨ z = (1, y - 1) ∨ z = (1, y + 1) := by
            unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; simp only [v, Prod.mk.injEq] at hadj hz ⊢; omega
          rcases hcases with rfl | rfl | rfl
          · right; exact ⟨(2, y - 1), hdl, by unfold Adj1; dsimp; omega⟩
          · left; exact hb
          · left; exact hf
        · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD⟩, hadj⟩
  · intro w hw hadj
    have hwg := hgridD w (Finset.mem_of_mem_erase hw)
    unfold InGrid at hwg
    have hadj1 : Adj1 w v := by
      rcases hadj with h1 | ⟨hg, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
      · exact h1
      · exact absurd hv1 (hg_not hg).2
      · exact absurd hv1 (hg_not hg).1
    have hcases : w = (2, y) ∨ w = (1, y - 1) ∨ w = (1, y + 1) := by
      unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; simp only [v, Prod.mk.injEq] at hadj1 hwg ⊢; omega
    rcases hcases with rfl | rfl | rfl
    · left
      exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hdl (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hb))
    · left; exact ReachG.refl hb
    · right; exact ReachG.refl hf

lemma apply_MV_pair {M N : ℕ} {gplus : Bool} {Side : Finset (ℕ × ℕ) → Prop}
    {R D : Finset (ℕ × ℕ)} {v_mob b_v f_v a_mid b_mid mid : ℕ × ℕ}
    (hm : MCDSG M N gplus Side D)
    (hmob : MobilePair M N gplus R D v_mob b_v f_v)
    (hmid_grid : InGrid M N mid) (hmid_notR : mid ∉ R)
    (hside : Side ((D \ {v_mob}) ∪ {mid}))
    (ha_mem : a_mid ∈ D.erase v_mob) (hb_mem : b_mid ∈ D.erase v_mob)
    (hr_bv : ReachG gplus (D.erase v_mob) b_v a_mid)
    (hr_fv : ReachG gplus (D.erase v_mob) f_v b_mid)
    (hadj_a : Adj1 mid a_mid) (hadj_b : Adj1 mid b_mid) :
    MCDSG M N gplus Side ((D \ {v_mob}) ∪ {mid}) ∧
    ((D \ {v_mob}) ∪ {mid}).card = D.card ∧
    ∀ z ∈ R, (z ∈ (D \ {v_mob}) ∪ {mid} ↔ z ∈ D) := by
  let D' := (D \ {v_mob}) ∪ {mid}
  have herase_sub : D.erase v_mob ⊆ D' := by
    intro z hz
    dsimp [D']
    rw [Finset.sdiff_singleton_eq_erase]
    exact Finset.mem_union_left _ hz
  have hmid_mem : mid ∈ D' := Finset.mem_union_right _ (Finset.mem_singleton_self mid)
  have ha_D' : a_mid ∈ D' := herase_sub ha_mem
  have hb_D' : b_mid ∈ D' := herase_sub hb_mem
  have hmid_to_a : ReachG gplus D' mid a_mid := reachG_of_adj hmid_mem ha_D' (Or.inl hadj_a)
  have hb_to_a : ReachG gplus D' b_mid a_mid :=
    ReachG.step hb_D' (Or.inl (adj1_symm hadj_b)) hmid_to_a
  have hswap := mcdsG_swap hm (Finset.singleton_subset_iff.mpr hmob.1) (by simp)
    (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hmid_grid)
    hside
    (fun z hz => by
      rcases hmob.2.2.2.2.1 z hz with hzE | ⟨u, huE, hadj⟩
      · left; exact herase_sub hzE
      · right; exact ⟨u, herase_sub huE, hadj⟩)
    (by rwa [Finset.sdiff_singleton_eq_erase])
    ha_D'
    (ReachG.refl ha_D')
    (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hmid_to_a)
    (fun w hw ⟨u, hu, hadj⟩ => by
      rw [Finset.mem_singleton] at hu; subst hu
      rw [Finset.sdiff_singleton_eq_erase] at hw
      rcases hmob.2.2.2.2.2 w hw hadj with hrb | hrf
      · exact reachG_trans (reachG_mono herase_sub hrb) (reachG_mono herase_sub hr_bv)
      · exact reachG_trans (reachG_mono herase_sub hrf)
          (reachG_trans (reachG_mono herase_sub hr_fv) hb_to_a))
  refine ⟨hswap.1, hswap.2, fun z hzR => ?_⟩
  have hzne_v : z ≠ v_mob := fun h => hmob.2.1 (h ▸ hzR)
  have hzne_m : z ≠ mid := fun h => hmid_notR (h ▸ hzR)
  simp [Finset.mem_sdiff, Finset.mem_singleton, hzne_v, hzne_m]

-- Helper: reachability along horizontal and vertical segments inside a Finset S
lemma reachG_vert_up {gplus : Bool} {S : Finset (ℕ × ℕ)} {x1 x2 y : ℕ}
    (hle : x1 ≤ x2) (hmem : ∀ x, x1 ≤ x → x ≤ x2 → (x, y) ∈ S) :
    ReachG gplus S (x1, y) (x2, y) := by
  induction x2 with
  | zero =>
    have : x1 = 0 := by omega
    subst this; exact ReachG.refl (hmem 0 le_rfl le_rfl)
  | succ k ih =>
    by_cases heq : x1 = k + 1
    · subst heq; exact ReachG.refl (hmem (k + 1) le_rfl le_rfl)
    · have hr1 := ih (by omega) (fun x hx1 hx2 => hmem x hx1 (by omega))
      exact reachG_trans hr1 (reachG_of_adj (hmem k (by omega) (by omega))
        (hmem (k + 1) (by omega) le_rfl) (Or.inl (Or.inl ⟨rfl, rfl⟩)))

lemma reachG_vert {gplus : Bool} {S : Finset (ℕ × ℕ)} {x1 x2 y : ℕ}
    (hmem : ∀ x, min x1 x2 ≤ x → x ≤ max x1 x2 → (x, y) ∈ S) :
    ReachG gplus S (x1, y) (x2, y) := by
  rcases le_total x1 x2 with h | h
  · exact reachG_vert_up h (fun x hx1 hx2 => hmem x (by omega) (by omega))
  · exact reachG_symm (reachG_vert_up h (fun x hx1 hx2 => hmem x (by omega) (by omega)))

lemma reachG_horiz_rt {gplus : Bool} {S : Finset (ℕ × ℕ)} {x y1 y2 : ℕ}
    (hle : y1 ≤ y2) (hmem : ∀ y, y1 ≤ y → y ≤ y2 → (x, y) ∈ S) :
    ReachG gplus S (x, y1) (x, y2) := by
  induction y2 with
  | zero =>
    have : y1 = 0 := by omega
    subst this; exact ReachG.refl (hmem 0 le_rfl le_rfl)
  | succ k ih =>
    by_cases heq : y1 = k + 1
    · subst heq; exact ReachG.refl (hmem (k + 1) le_rfl le_rfl)
    · have hr1 := ih (by omega) (fun y hy1 hy2 => hmem y hy1 (by omega))
      exact reachG_trans hr1 (reachG_of_adj (hmem k (by omega) (by omega))
        (hmem (k + 1) (by omega) le_rfl) (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

lemma reachG_horiz {gplus : Bool} {S : Finset (ℕ × ℕ)} {x y1 y2 : ℕ}
    (hmem : ∀ y, min y1 y2 ≤ y → y ≤ max y1 y2 → (x, y) ∈ S) :
    ReachG gplus S (x, y1) (x, y2) := by
  rcases le_total y1 y2 with h | h
  · exact reachG_horiz_rt h (fun y hy1 hy2 => hmem y (by omega) (by omega))
  · exact reachG_symm (reachG_horiz_rt h (fun y hy1 hy2 => hmem y (by omega) (by omega)))

-- L2 for L6: QReg M N false 0 2 M D with u_reg = (2, 2), v_irreg = (2, 4)
lemma mobile_on_L6 {M N : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hcds : CDS1 M N D)
    (hq : QReg M N false 0 2 M D) (hv_irr : (2, 4) ∈ D) :
    ∃ v_mob b_v f_v,
      MobilePair M N false (RegZone M N 0 2 M) D v_mob b_v f_v ∧
      ReachG false (D.erase v_mob) b_v (2, 2) ∧
      ReachG false (D.erase v_mob) f_v (2, 4) := by
  let R := RegZone M N 0 2 M
  have h22R : (2, 2) ∈ R := mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, by unfold RegZonePred; omega⟩
  have h24nR : (2, 4) ∉ R := by rw [mem_RegZone]; rintro ⟨_, hr⟩; unfold RegZonePred at hr; omega
  have h22D : (2, 2) ∈ D := hq.q1 2 (by omega) (by omega)
  obtain ⟨P, hpP, hminP⟩ := exists_min_irreg_pathG R false D (hcds.2.2.2 (2, 2) h22D (2, 4) hv_irr)
  obtain ⟨P1, w_r, v_mob, P2, rfl, hwrR, hvmR, hp2R, hadj_wv, hr_u_wr, hpost⟩ :=
    split_last_in_R hpP h22R h24nR
  have hwrD : w_r ∈ D := hpP.1.2.2.2.1 w_r (by simp)
  have hvmD : v_mob ∈ D := hpP.1.2.2.2.1 v_mob (by simp)
  obtain ⟨hwr_grid, hwr_pred⟩ := mem_RegZone.mp hwrR
  -- w_r in R cap D must have w_r.2 = 2 and 1 <= w_r.1 <= M:
  have hwr_y2 : w_r.2 = 2 := by
    unfold InGrid at hwr_grid; unfold RegZonePred at hwr_pred
    rcases w_r with ⟨wx, wy⟩
    dsimp at hwr_grid hwr_pred ⊢
    by_cases hy1 : wy = 1
    · subst hy1
      by_cases hxM : wx = M
      · subst hxM; exfalso; exact hq.q3 rfl hwrD
      · exfalso; exact hq.q2 wx (by omega) (by omega) hwrD
    · omega
  have hadj1_wv := adjG_false.mp hadj_wv
  have hvm_grid := hcds.1 v_mob hvmD
  -- Since v_mob not in R and Adj1 w_r v_mob with w_r.2 = 2, v_mob = (w_r.1, 3):
  have hvm_eq : v_mob = (w_r.1, 3) := by
    unfold Adj1 at hadj1_wv; unfold InGrid at hwr_grid hvm_grid
    by_contra hne
    have hvm_inR : v_mob ∈ R := by
      rw [mem_RegZone]; refine ⟨hvm_grid, ?_⟩
      unfold RegZonePred
      rcases w_r with ⟨wx, wy⟩; rcases v_mob with ⟨vx, vy⟩
      dsimp at hadj1_wv hwr_y2 hwr_grid hvm_grid ⊢
      simp only [Prod.mk.injEq] at hne
      omega
    exact hvmR hvm_inR
  -- v_mob != (2, 4), so P_post is nonempty:
  rcases hpost with ⟨_, heq24⟩ | ⟨v_next, P2', rfl, hadj_vn, hvn_mem, hr_vn⟩
  · rw [hvm_eq] at heq24; injection heq24; omega
  have hadj1_vn := adjG_false.mp hadj_vn
  have hvn_notR : v_next ∉ R := hp2R v_next List.mem_cons_self
  have hvn_grid := hcds.1 v_next (Finset.mem_of_mem_erase hvn_mem)
  -- Reachability in R cap D from (2, 2) to any (x, 2):
  have hreach_col2 : ∀ x, 1 ≤ x → x ≤ M → ReachG false (R ∩ D) (2, 2) (x, 2) := by
    intro x hx1 hx2
    refine reachG_vert (fun j hj1 hj2 => Finset.mem_inter.mpr ⟨?_, hq.q1 j (by omega) (by omega)⟩)
    exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, by unfold RegZonePred; omega⟩
  -- Show v_next = (w_r.1, 4):
  have hvn_eq : v_next = (w_r.1, 4) := by
    rw [hvm_eq] at hadj1_vn
    unfold Adj1 at hadj1_vn; unfold InGrid at hwr_grid hvn_grid
    rcases v_next with ⟨nx, ny⟩
    simp only [Prod.mk.injEq] at hadj1_vn hvn_grid ⊢
    by_cases hny4 : nx = w_r.1 ∧ ny = 4
    · exact hny4
    · exfalso
      have hcases : (nx = w_r.1 ∧ ny = 2) ∨ (ny = 3 ∧ (nx = w_r.1 + 1 ∨ nx + 1 = w_r.1)) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, hnx⟩
      · exact hvn_notR (mem_RegZone.mpr ⟨hvn_grid, by unfold RegZonePred; omega⟩)
      · have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR (hreach_col2 nx hvn_grid.1 hvn_grid.2.1)
        exact hnadj (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  -- Construct MobilePair for v_mob = (w_r.1, 3):
  rcases w_r with ⟨x, wy⟩
  dsimp at hwr_y2 hvm_eq hvn_eq hwr_grid
  subst wy
  refine ⟨v_mob, (x, 2), v_next, ?_, reachG_symm hr_u_wr, hr_vn⟩
  rw [hvm_eq, hvn_eq]
  have hvnD : (x, 4) ∈ D := by rw [← hvn_eq]; exact Finset.mem_of_mem_erase hvn_mem
  have hvmD' : (x, 3) ∈ D := by rwa [← hvm_eq]
  have hvmR' : (x, 3) ∉ R := by rwa [← hvm_eq]
  unfold InGrid at hwr_grid
  by_cases hx1 : x = 1
  · rw [hx1] at hvnD hvmD' hvmR' ⊢
    exact mobilePair_vertT_top hcds.1 (fun h => by nomatch h) hcds.2.1 hvmD' hvmR'
      (by omega) (by omega) (hq.q1 1 (by omega) (by omega)) hvnD (hq.q1 2 (by omega) (by omega))
  · by_cases hxM : x = M
    · rw [hxM] at hvnD hvmD' hvmR' ⊢
      exact mobilePair_vertT_bot hM hcds.1 (fun h => by nomatch h) hcds.2.1 hvmD' hvmR'
        (by omega) (by omega) (hq.q1 M (by omega) le_rfl) hvnD (hq.q1 (M - 1) (by omega) (by omega))
    · exact mobilePair_vertT (fun h => by nomatch h) hcds.2.1 hvmD' hvmR'
        (by omega) (by omega) (by omega) (by omega)
        (hq.q1 x hwr_grid.1 hwr_grid.2.1) hvnD
        (hq.q1 (x - 1) (by omega) (by omega)) (hq.q1 (x + 1) (by omega) (by omega))

-- L2 on CornerReg: R = CornerZone M N p' q, u_reg = (p', q + 3), v_irreg = (p' + 2, q + 3)
lemma mobile_on_corner {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hcds : CDS1 M N D)
    (hp'2 : 2 ≤ p') (hp'M : p' + 2 ≤ M) (hq2 : 2 ≤ q) (hq3 : q + 3 ≤ N)
    (hc1 : ∀ x, p' ≤ x → x ≤ M → (x, q) ∈ D)
    (hc2 : ∀ y, q ≤ y → y ≤ N → (p', y) ∈ D)
    (hv_irr : (p' + 2, q + 3) ∈ D) :
    ∃ v_mob b_v f_v,
      MobilePair M N false (CornerZone M N p' q) D v_mob b_v f_v ∧
      ReachG false (D.erase v_mob) b_v (p', q + 3) ∧
      ReachG false (D.erase v_mob) f_v (p' + 2, q + 3) := by
  let R := CornerZone M N p' q
  have huR : (p', q + 3) ∈ R := mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, hq3⟩, Or.inl le_rfl⟩
  have hvnR : (p' + 2, q + 3) ∉ R := by rw [mem_CornerZone]; omega
  have huD : (p', q + 3) ∈ D := hc2 (q + 3) (by omega) hq3
  obtain ⟨P, hpP, hminP⟩ := exists_min_irreg_pathG R false D (hcds.2.2.2 (p', q + 3) huD (p' + 2, q + 3) hv_irr)
  obtain ⟨P1, w_r, v_mob, P2, rfl, hwrR, hvmR, hp2R, hadj_wv, hr_u_wr, hpost⟩ :=
    split_last_in_R hpP huR hvnR
  have hwrD : w_r ∈ D := hpP.1.2.2.2.1 w_r (by simp)
  have hvmD : v_mob ∈ D := hpP.1.2.2.2.1 v_mob (by simp)
  have hvm_grid := hcds.1 v_mob hvmD
  obtain ⟨hwr_grid, hwr_le⟩ := mem_CornerZone.mp hwrR
  have hvm_gt : p' + 1 ≤ v_mob.1 ∧ q + 1 ≤ v_mob.2 := by
    by_contra hle
    exact hvmR (mem_CornerZone.mpr ⟨hvm_grid, by omega⟩)
  have hadj1_wv := adjG_false.mp hadj_wv
  -- Reachability in R cap D along L-spine:
  have hr_row : ∀ y, q ≤ y → y ≤ N → ReachG false (R ∩ D) (p', q + 3) (p', y) := by
    intro y hy1 hy2
    refine reachG_horiz (fun j hj1 hj2 => Finset.mem_inter.mpr ⟨?_, hc2 j (by omega) (by omega)⟩)
    exact mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl le_rfl⟩
  have hr_col : ∀ x, p' ≤ x → x ≤ M → ReachG false (R ∩ D) (p', q + 3) (x, q) := by
    intro x hx1 hx2
    refine reachG_trans (hr_row q le_rfl (by omega)) ?_
    refine reachG_vert (fun i hi1 hi2 => Finset.mem_inter.mpr ⟨?_, hc1 i (by omega) (by omega)⟩)
    exact mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr le_rfl⟩
  -- Either w_r = (p', y) and v_mob = (p' + 1, y), OR w_r = (x, q) and v_mob = (x, q + 1):
  have hexit : (w_r = (p', v_mob.2) ∧ v_mob.1 = p' + 1) ∨ (w_r = (v_mob.1, q) ∧ v_mob.2 = q + 1) := by
    unfold Adj1 at hadj1_wv
    rcases w_r with ⟨wx, wy⟩; rcases v_mob with ⟨vx, vy⟩
    simp only [Prod.mk.injEq] at hadj1_wv hwr_le hvm_gt ⊢
    omega
  rcases hpost with ⟨_, heq_irr⟩ | ⟨v_next, P2', rfl, hadj_vn, hvn_mem, hr_vn⟩
  · exfalso
    rcases hexit with ⟨_, hvx⟩ | ⟨_, hvy⟩
    · rw [heq_irr] at hvx; dsimp at hvx; omega
    · rw [heq_irr] at hvy; dsimp at hvy; omega
  have hadj1_vn := adjG_false.mp hadj_vn
  have hvn_notR : v_next ∉ R := hp2R v_next List.mem_cons_self
  have hvn_grid := hcds.1 v_next (Finset.mem_of_mem_erase hvn_mem)
  have hvn_gt : p' + 1 ≤ v_next.1 ∧ q + 1 ≤ v_next.2 := by
    by_contra hle; exact hvn_notR (mem_CornerZone.mpr ⟨hvn_grid, by omega⟩)
  refine ⟨v_mob, w_r, v_next, ?_, reachG_symm hr_u_wr, hr_vn⟩
  rcases hexit with ⟨hwr_eq, hvx⟩ | ⟨hwr_eq, hvy⟩
  · rcases v_mob with ⟨vx, y⟩
    dsimp at hvx hwr_eq hvm_grid hvm_gt
    have hvn_eq : v_next = (p' + 2, y) := by
      rw [hvx] at hadj1_vn; unfold Adj1 at hadj1_vn; unfold InGrid at hvn_grid
      rcases v_next with ⟨nx, ny⟩; simp only [Prod.mk.injEq] at hadj1_vn hvn_gt hvn_grid ⊢
      by_cases hnx2 : nx = p' + 2 ∧ ny = y
      · exact hnx2
      · exfalso
        have hny_adj : nx = p' + 1 ∧ (ny = y + 1 ∨ ny + 1 = y) := by omega
        have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR (hr_row ny (by omega) hvn_grid.2.2.2)
        exact hnadj (Or.inl (Or.inl ⟨hny_adj.1.symm, rfl⟩))
    rw [hvx, hwr_eq, hvn_eq]
    have hvnD : (p' + 2, y) ∈ D := by rw [← hvn_eq]; exact Finset.mem_of_mem_erase hvn_mem
    have hvmD' : (p' + 1, y) ∈ D := by rwa [← hvx]
    have hvmR' : (p' + 1, y) ∉ R := by rwa [← hvx]
    unfold InGrid at hvm_grid
    dsimp at hvm_grid
    by_cases hyN : y = N
    · rw [hyN] at hvnD hvmD' hvmR' ⊢
      exact mobilePair_horizT_right hN hcds.1 (fun h => by nomatch h) hcds.2.1 hvmD' hvmR'
        (by omega) (by omega) (hc2 N (by omega) le_rfl) hvnD (hc2 (N - 1) (by omega) (by omega))
    · exact mobilePair_horizT (fun h => by nomatch h) hcds.2.1 hvmD' hvmR'
        (by omega) (by omega) (by omega) (by omega)
        (hc2 y (by omega) hvm_grid.2.2.2) hvnD
        (hc2 (y - 1) (by omega) (by omega)) (hc2 (y + 1) (by omega) (by omega))
  · rcases v_mob with ⟨x, vy⟩
    dsimp at hvy hwr_eq hvm_grid hvm_gt
    have hvn_eq : v_next = (x, q + 2) := by
      rw [hvy] at hadj1_vn; unfold Adj1 at hadj1_vn; unfold InGrid at hvn_grid
      rcases v_next with ⟨nx, ny⟩; simp only [Prod.mk.injEq] at hadj1_vn hvn_gt hvn_grid ⊢
      by_cases hny2 : nx = x ∧ ny = q + 2
      · exact hny2
      · exfalso
        have hnx_adj : ny = q + 1 ∧ (nx = x + 1 ∨ nx + 1 = x) := by omega
        have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR (hr_col nx (by omega) hvn_grid.2.1)
        exact hnadj (Or.inl (Or.inr (Or.inr (Or.inl ⟨hnx_adj.1.symm, rfl⟩))))
    rw [hvy, hwr_eq, hvn_eq]
    have hvnD : (x, q + 2) ∈ D := by rw [← hvn_eq]; exact Finset.mem_of_mem_erase hvn_mem
    have hvmD' : (x, q + 1) ∈ D := by rwa [← hvy]
    have hvmR' : (x, q + 1) ∉ R := by rwa [← hvy]
    unfold InGrid at hvm_grid
    by_cases hxM : x = M
    · rw [hxM] at hvnD hvmD' hvmR' ⊢
      exact mobilePair_vertT_bot hM hcds.1 (fun h => by nomatch h) hcds.2.1 hvmD' hvmR'
        (by omega) (by omega) (hc1 M (by omega) le_rfl) hvnD (hc1 (M - 1) (by omega) (by omega))
    · exact mobilePair_vertT (fun h => by nomatch h) hcds.2.1 hvmD' hvmR'
        (by omega) (by omega) (by omega) (by omega)
        (hc1 x (by omega) hvm_grid.2.1) hvnD
        (hc1 (x - 1) (by omega) (by omega)) (hc1 (x + 1) (by omega) (by omega))

-- Pure arithmetic exit classification for mobile_on_qreg (avoids Finset/List context in omega):
lemma qreg_exit_cases {M N p' q p wx wy vx vy : ℕ}
    (hp_lt : p < M) (hp_lo : p' + 1 ≤ p) (hq_lo : 2 ≤ q) (hq_hi : q ≤ N)
    (hq_25 : q = 2 ∨ 5 ≤ q) (hp'_02 : p' = 0 ∨ 2 ≤ p')
    (hwr_g : 1 ≤ wx ∧ wx ≤ M ∧ 1 ≤ wy ∧ wy ≤ N)
    (hvm_g : 1 ≤ vx ∧ vx ≤ M ∧ 1 ≤ vy ∧ vy ≤ N)
    (hwr_p : RegZonePred M N p' q p (wx, wy))
    (hvm_np : ¬ RegZonePred M N p' q p (vx, vy))
    (hadj : Adj1 (wx, wy) (vx, vy))
    (hwr_npq : ¬ (wx = p ∧ wy = q))
    (hvm_npq1 : q + 1 ≤ N → ¬ (vx = p ∧ vy = q + 1))
    (hnot_v_pq1 : ¬ (vx = p ∧ vy + 1 = q))
    (hnot_v_p1q2 : 5 ≤ q → ¬ (vx = p + 1 ∧ vy + 2 = q))
    (hwr_nq1 : p' + 1 ≤ wx → wx < p → wy + 1 ≠ q)
    (hwr_nq2 : 5 ≤ q → p' + 1 ≤ wx → wx ≤ p → wy + 2 ≠ q)
    (hwr_nq9 : q + 1 = N → p' + 1 ≤ wx → wx < p → wy ≠ N) :
    (2 ≤ p' ∧ wx = p' ∧ q + 1 ≤ wy ∧ wy = vy ∧ vx = p' + 1 ∧ q + 2 ≤ N) ∨
    (5 ≤ q ∧ p + 2 ≤ wx ∧ wy = q - 3 ∧ vx = wx ∧ vy = q - 2) ∨
    (p' + 1 ≤ wx ∧ wx ≤ p - 1 ∧ wy = q ∧ vx = wx ∧ vy = q + 1 ∧ q + 2 ≤ N) := by
  rcases hadj with ⟨hax, hay⟩ | ⟨hax, hay⟩ | ⟨hay, hax⟩ | ⟨hay, hax⟩ <;> dsimp at hax hay
  · -- vx = wx + 1, vy = wy
    by_cases hwx_le : wx ≤ p'
    · left
      have hp'2 : 2 ≤ p' := by
        rcases hp'_02 with hp0 | h
        · omega
        · exact h
      have hv1 : p' + 1 ≤ vx := by
        by_contra hc; exact hvm_np (Or.inl (by dsimp; omega))
      have hwx_eq : wx = p' := by omega
      have hvx_eq : vx = p' + 1 := by omega
      subst hay
      have hwy_ge : q + 1 ≤ wy := by
        by_cases hwy_q : wy ≤ q
        · exfalso
          by_cases hwy_q1 : wy + 1 = q
          · by_cases hp_eq : p = p' + 1
            · exact hnot_v_pq1 ⟨by omega, hwy_q1⟩
            · exact hvm_np (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq_lo, by dsimp; omega, hwy_q1⟩))))
          · by_cases hwy_lt3 : wy + 3 ≤ q
            · exact hvm_np (Or.inr (Or.inl hwy_lt3))
            · by_cases hwy_q2 : wy + 2 = q
              · exact hvm_np (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp; omega, hwy_q2⟩))))))
              · exact hvm_np (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
        · omega
      have hq2N : q + 2 ≤ N := by
        by_cases hq1N : q + 1 = N
        · exfalso
          by_cases hp_eq : p = p' + 1
          · exact hvm_npq1 (by omega) ⟨by omega, by omega⟩
          · exact hvm_np (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq1N, by dsimp; omega, by dsimp; omega⟩))))))
        · omega
      exact ⟨hp'2, hwx_eq, hwy_ge, rfl, hvx_eq, hq2N⟩
    · exfalso
      rcases hwr_p with h | h | ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, hpM, _⟩ | ⟨hq3, h1, h2⟩ | ⟨hqN, h1, h2⟩ <;>
        dsimp at *
      · omega
      · exact hvm_np (Or.inr (Or.inl (by dsimp; omega)))
      · by_cases hwx_p : wx = p
        · exact hwr_npq ⟨hwx_p, h2⟩
        · exact hvm_np (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
      · exact hwr_nq1 (by omega) h1 h2
      · omega
      · have hq5 : 5 ≤ q := by
          rcases hq_25 with hq2 | h5
          · omega
          · exact h5
        exact hwr_nq2 hq5 (by omega) h1 h2
      · exact hwr_nq9 hqN (by omega) h1 h2
  · -- wx = vx + 1, vy = wy => impossible!
    exfalso
    rcases hwr_p with h | h | ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, hpM, _⟩ | ⟨hq3, h1, h2⟩ | ⟨hqN, h1, h2⟩ <;>
      dsimp at *
    · exact hvm_np (Or.inl (by dsimp; omega))
    · exact hvm_np (Or.inr (Or.inl (by dsimp; omega)))
    · exact hvm_np (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
    · exact hvm_np (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq_lo, by dsimp; omega, by dsimp; omega⟩))))
    · omega
    · exact hvm_np (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq3, by dsimp; omega, by dsimp; omega⟩))))))
    · exact hvm_np (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqN, by dsimp; omega, by dsimp; omega⟩))))))
  · -- vy = wy + 1, vx = wx
    subst hax
    by_cases hwx_le : wx ≤ p'
    · exact absurd hwx_le (fun h => hvm_np (Or.inl h))
    · rcases hwr_p with h | h | ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, hpM, _⟩ | ⟨hq3, h1, h2⟩ | ⟨_, _, h2⟩ <;>
        dsimp at *
      · omega
      · right; left
        have hq5 : 5 ≤ q := by
          rcases hq_25 with hq2 | h5
          · omega
          · exact h5
        have hwy_eq : wy = q - 3 := by
          by_cases hwy_lt : wy + 4 ≤ q
          · exact absurd (by omega : vy + 3 ≤ q) (fun h' => hvm_np (Or.inr (Or.inl h')))
          · omega
        have hvy_eq : vy = q - 2 := by omega
        have hwx_ge : p + 2 ≤ wx := by
          by_cases hwx_le_p : wx ≤ p
          · exact absurd ⟨by omega, hwx_le_p, by omega⟩
              (fun h' => hvm_np (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))
          · by_cases hwx_p1 : wx = p + 1
            · exact absurd ⟨hwx_p1, by omega⟩ (hnot_v_p1q2 hq5)
            · omega
        exact ⟨hq5, hwx_ge, hwy_eq, rfl, hvy_eq⟩
      · right; right
        have hwx_lt : wx ≤ p - 1 := by
          by_cases hwx_p : wx = p
          · exact absurd ⟨hwx_p, h2⟩ hwr_npq
          · omega
        have hq2N : q + 2 ≤ N := by
          by_cases hq1N : q + 1 = N
          · exact absurd ⟨hq1N, by omega, by omega⟩
              (fun h' => hvm_np (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))))
          · omega
        exact ⟨by omega, hwx_lt, h2, rfl, by omega, hq2N⟩
      · exact absurd h2 (hwr_nq1 (by omega) h1)
      · omega
      · have hq5 : 5 ≤ q := by
          rcases hq_25 with hq2 | h5
          · omega
          · exact h5
        exact absurd h2 (hwr_nq2 hq5 (by omega) h1)
      · omega
  · -- wy = vy + 1, vx = wx => impossible!
    subst hax
    exfalso
    by_cases hwx_le : wx ≤ p'
    · exact hvm_np (Or.inl hwx_le)
    · rcases hwr_p with h | h | ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, hpM, _⟩ | ⟨_, h1, h2⟩ | ⟨hqN, h1, h2⟩ <;>
        dsimp at *
      · omega
      · exact hvm_np (Or.inr (Or.inl (by dsimp; omega)))
      · by_cases hwx_p : wx = p
        · exact hwr_npq ⟨hwx_p, h2⟩
        · exact hvm_np (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq_lo, by dsimp; omega, by dsimp; omega⟩))))
      · exact hwr_nq1 (by omega) h1 h2
      · omega
      · exact hvm_np (Or.inr (Or.inl (by dsimp; omega)))
      · exact hwr_nq9 hqN (by omega) h1 h2

-- L2 on QReg: RegZone M N p' q p, avoiding F = {(p, q), (p, q + 1)}
lemma mobile_on_qreg {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D F : Finset (ℕ × ℕ)}
    {u_reg v_irreg : ℕ × ℕ}
    (hcds : CDSG M N gplus D) (_hside : SideFor M gplus D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hnot_pq1 : (p, q - 1) ∉ D)
    (hnot_p1q2 : 5 ≤ q → (p + 1, q - 2) ∉ D)
    (hF_eq : F = {(p, q), (p, q + 1)})
    (hu_eq : u_reg = if 2 ≤ p then (p - 1, q) else (1, 2))
    (hu_mem : u_reg ∈ D \ F)
    (_hv_mem : v_irreg ∈ D \ F)
    (hv_coords : p + 2 ≤ v_irreg.1 ∧ q ≤ v_irreg.2)
    (hreach_avoid : ReachG gplus (D \ F) u_reg v_irreg) :
    ∃ v_mob b_v f_v,
      MobilePair M N gplus (RegZone M N p' q p) D v_mob b_v f_v ∧
      ReachG gplus (D.erase v_mob) b_v u_reg ∧
      ReachG gplus (D.erase v_mob) f_v v_irreg := by
  have hF_pq : (p, q) ∈ F := by rw [hF_eq]; simp
  have hF_pq1 : q + 1 ≤ N → (p, q + 1) ∈ F := fun _ => by rw [hF_eq]; simp
  have hv := hq.vp
  have hM4 : 4 ≤ M := hv.1
  have hN4 : 4 ≤ N := hv.2.1
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  have huR : u_reg ∈ RegZone M N p' q p := by
    rw [hu_eq]; split_ifs with hp2
    · refine mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, hq_hi⟩, ?_⟩
      unfold RegZonePred
      by_cases hp_eq : p = p' + 1
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
    · have hp1 : p = 1 := by omega
      have hgp : gplus = true ∧ p' = 0 ∧ q = 5 := by
        unfold ValidPass at hv
        rcases hv.2.2.2.2 with ⟨_, hp'0, hq2⟩ | ⟨hg, hp'0, hq5, _⟩ | ⟨_, _, _, hp3⟩ | ⟨_, hp'2, _⟩
        · exfalso
          have hu12 : u_reg = (1, 2) := by rw [hu_eq, if_neg hp2]
          have hpq12 : (p, q) = (1, 2) := Prod.ext hp1 hq2
          rw [hu12, ← hpq12] at hu_mem
          exact (Finset.mem_sdiff.mp hu_mem).2 hF_pq
        · exact ⟨hg, hp'0, hq5⟩
        · omega
        · omega
      rcases hgp with ⟨_, hp'0, hq5⟩
      rw [hp'0, hq5]
      exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, by unfold RegZonePred; omega⟩
  have hvnR : v_irreg ∉ RegZone M N p' q p := by
    rw [mem_RegZone]; rintro ⟨_, hr⟩; unfold RegZonePred at hr; omega
  obtain ⟨P, hpP, hminP⟩ := exists_min_irreg_pathG (RegZone M N p' q p) gplus (D \ F) hreach_avoid
  obtain ⟨P1, w_r, v_mob, P2, rfl, hwrR, hvmR, hp2R, hadj_wv, hr_u_wr, hpost⟩ :=
    split_last_in_R hpP huR hvnR
  have hwrS : w_r ∈ D \ F := hpP.1.2.2.2.1 w_r (by simp)
  have hvmS : v_mob ∈ D \ F := hpP.1.2.2.2.1 v_mob (by simp)
  have hwrD : w_r ∈ D := Finset.sdiff_subset hwrS
  have hvmD : v_mob ∈ D := Finset.sdiff_subset hvmS
  have hvm_grid := hcds.1 v_mob hvmD
  obtain ⟨hwr_grid, hwr_pred⟩ := mem_RegZone.mp hwrR
  have h125_inR : gplus = true → (1, 2) ∈ RegZone M N p' q p ∧ (1, 5) ∈ RegZone M N p' q p := by
    intro hg
    have hgp : p' = 0 ∧ q = 5 := by
      rcases hv.2.2.2.2 with ⟨h, _⟩ | ⟨_, hp'0, hq5, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rw [hg] at h; nomatch h
      · exact ⟨hp'0, hq5⟩
      · rw [hg] at h; nomatch h
      · rw [hg] at h; nomatch h
    rcases hgp with ⟨hp'0, hq5⟩
    rw [hp'0, hq5]
    exact ⟨mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, by unfold RegZonePred; omega⟩,
           mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, by unfold RegZonePred; omega⟩⟩
  have hvm_not125 : gplus = true → v_mob ≠ (1, 2) ∧ v_mob ≠ (1, 5) := by
    intro hg; obtain ⟨h12, h15⟩ := h125_inR hg
    exact ⟨fun h => hvmR (h ▸ h12), fun h => hvmR (h ▸ h15)⟩
  have hadj1_wv : Adj1 w_r v_mob := by
    rcases hadj_wv with h1 | ⟨hg, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
    · exact h1
    · exact absurd hv1 (hvm_not125 hg).2
    · exact absurd hv1 (hvm_not125 hg).1
  have hexit :
      (2 ≤ p' ∧ w_r.1 = p' ∧ q + 1 ≤ w_r.2 ∧ w_r.2 = v_mob.2 ∧ v_mob.1 = p' + 1 ∧ q + 2 ≤ N) ∨
      (5 ≤ q ∧ p + 2 ≤ w_r.1 ∧ w_r.2 = q - 3 ∧ v_mob.1 = w_r.1 ∧ v_mob.2 = q - 2) ∨
      (p' + 1 ≤ w_r.1 ∧ w_r.1 ≤ p - 1 ∧ w_r.2 = q ∧ v_mob.1 = w_r.1 ∧ v_mob.2 = q + 1 ∧ q + 2 ≤ N) :=
    qreg_exit_cases hp_lt hp_lo hq_lo hq_hi (qreg_q_cases hv) (qreg_p'_cases hv)
      hwr_grid hvm_grid
      (by rcases w_r with ⟨wx, wy⟩; exact hwr_pred)
      (fun hp_vm => hvmR (mem_RegZone.mpr ⟨hvm_grid, by rcases v_mob with ⟨vx, vy⟩; exact hp_vm⟩))
      (by rcases w_r with ⟨wx, wy⟩; rcases v_mob with ⟨vx, vy⟩; exact hadj1_wv)
      (fun ⟨h1, h2⟩ => (Finset.mem_sdiff.mp hwrS).2 (@Prod.ext _ _ w_r (p, q) h1 h2 ▸ hF_pq))
      (fun hq1 ⟨h1, h2⟩ => (Finset.mem_sdiff.mp hvmS).2 (@Prod.ext _ _ v_mob (p, q + 1) h1 h2 ▸ hF_pq1 hq1))
      (fun ⟨h1, h2⟩ => hnot_pq1 (@Prod.ext _ _ v_mob (p, q - 1) h1 (by omega) ▸ hvmD))
      (fun hq5 ⟨h1, h2⟩ => hnot_p1q2 hq5 (@Prod.ext _ _ v_mob (p + 1, q - 2) h1 (by omega) ▸ hvmD))
      (fun h1 h2 hy => hq.q2 w_r.1 h1 h2 (by rw [show q - 1 = w_r.2 by omega, Prod.eta]; exact hwrD))
      (fun hq5 h1 h2 hy => hq.q4 hq5 w_r.1 h1 h2 (by rw [show q - 2 = w_r.2 by omega, Prod.eta]; exact hwrD))
      (fun hqN h1 h2 hy => hq.q9 hqN w_r.1 h1 h2 (by rw [← hy, Prod.eta]; exact hwrD))
  rcases hpost with ⟨_, heq_irr⟩ | ⟨v_next, P2', rfl, hadj_vn, hvn_mem, hr_vn⟩
  · exfalso
    rw [heq_irr] at hexit
    rcases hexit with ⟨_, _, _, _, hv1, _⟩ | ⟨_, _, _, _, hv2⟩ | ⟨_, _, _, hv1, _, _⟩ <;> omega
  have hvn_notR : v_next ∉ RegZone M N p' q p := hp2R v_next List.mem_cons_self
  have hvnS : v_next ∈ D \ F := Finset.mem_of_mem_erase hvn_mem
  have hvnD : v_next ∈ D := Finset.sdiff_subset hvnS
  have hvn_grid := hcds.1 v_next hvnD
  have hadj1_vn : Adj1 v_mob v_next := by
    rcases hadj_vn with h1 | ⟨hg, ⟨hu1, _⟩ | ⟨hu1, _⟩⟩
    · exact h1
    · exact absurd hu1 (hvm_not125 hg).1
    · exact absurd hu1 (hvm_not125 hg).2
  have hnotF_of_lt : ∀ x y, (x < p ∨ y < q) → (x, y) ∈ D → (x, y) ∈ D \ F := by
    intro x y hlt hD
    refine Finset.mem_sdiff.mpr ⟨hD, ?_⟩
    rw [hF_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have hmem_col_q : ∀ x, p' + 1 ≤ x → x ≤ p - 1 → (x, q) ∈ RegZone M N p' q p ∩ (D \ F) := by
    intro x hx1 hx2
    refine Finset.mem_inter.mpr ⟨?_, hnotF_of_lt x q (Or.inl (by omega)) (hq.q1 x hx1 (by omega))⟩
    exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, hq_hi⟩, by unfold RegZonePred; omega⟩
  have hmem_row_p' : 2 ≤ p' → ∀ y, (if 5 ≤ q then q - 3 else q) ≤ y → y ≤ N →
      (p', y) ∈ RegZone M N p' q p ∩ (D \ F) := by
    intro hp'2 y hy1 hy2
    refine Finset.mem_inter.mpr ⟨?_, hnotF_of_lt p' y (Or.inl (by omega)) (hq.q6 hp'2 y hy1 hy2)⟩
    exact mem_RegZone.mpr ⟨⟨by omega, by omega, by split_ifs at hy1 <;> omega, hy2⟩, Or.inl le_rfl⟩
  have hmem_col_q3 : 5 ≤ q → ∀ x, p' + 1 ≤ x → x ≤ M →
      (x, q - 3) ∈ RegZone M N p' q p ∩ (D \ F) := by
    intro hq5 x hx1 hx2
    refine Finset.mem_inter.mpr ⟨?_, hnotF_of_lt x (q - 3) (Or.inr (by omega)) (hq.q5 hq5 x hx1 hx2)⟩
    exact mem_RegZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩
  have hr_col_q : ∀ x, p' + 1 ≤ x → x ≤ p - 1 →
      ReachG gplus (RegZone M N p' q p ∩ (D \ F)) u_reg (x, q) := by
    intro x hx1 hx2
    have hp2 : 2 ≤ p := by omega
    rw [hu_eq, if_pos hp2]
    by_cases hp_eq : p = p' + 1
    · omega
    · exact reachG_vert (fun i hi1 hi2 => hmem_col_q i (by omega) (by omega))
  have hr_row_p' : ∀ (hp'2 : 2 ≤ p') y, (if 5 ≤ q then q - 3 else q) ≤ y → y ≤ N →
      ReachG gplus (RegZone M N p' q p ∩ (D \ F)) u_reg (p', y) := by
    intro hp'2 y hy1 hy2
    have hp2 : 2 ≤ p := by omega
    have hbase : ReachG gplus (RegZone M N p' q p ∩ (D \ F)) u_reg (p', q) := by
      by_cases hp_eq : p = p' + 1
      · rw [hu_eq, if_pos hp2, show p - 1 = p' by omega]
        exact ReachG.refl (hmem_row_p' hp'2 q (by split_ifs <;> omega) hq_hi)
      · exact reachG_trans (hr_col_q (p' + 1) le_rfl (by omega))
          (reachG_of_adj (hmem_col_q (p' + 1) le_rfl (by omega))
            (hmem_row_p' hp'2 q (by split_ifs <;> omega) hq_hi)
            (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    exact reachG_trans hbase (reachG_horiz (fun j hj1 hj2 => hmem_row_p' hp'2 j (by split_ifs at hy1 ⊢ <;> omega) (by omega)))
  have hr_col_q3 : ∀ (hq5 : 5 ≤ q) x, p' + 1 ≤ x → x ≤ M →
      ReachG gplus (RegZone M N p' q p ∩ (D \ F)) u_reg (x, q - 3) := by
    intro hq5 x hx1 hx2
    rcases qreg_p'_cases hv with hp'0 | hp'2
    · have hgp : gplus = true ∧ q = 5 := by
        rcases hv.2.2.2.2 with ⟨_, _, hq2⟩ | ⟨hg, _, hq_eq, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
        · omega
        · exact ⟨hg, hq_eq⟩
        · omega
        · omega
      rcases hgp with ⟨hg, hq_eq5⟩
      subst hg; subst hp'0; subst hq_eq5
      have h12_RS : (1, 2) ∈ RegZone M N 0 5 p ∩ (D \ F) :=
        hmem_col_q3 hq5 1 le_rfl (by omega)
      have hbase12 : ReachG true (RegZone M N 0 5 p ∩ (D \ F)) u_reg (1, 2) := by
        by_cases hp2 : 2 ≤ p
        · have h15_RS : (1, 5) ∈ RegZone M N 0 5 p ∩ (D \ F) := hmem_col_q 1 le_rfl (by omega)
          exact reachG_trans (hr_col_q 1 le_rfl (by omega))
            (reachG_of_adj h15_RS h12_RS (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩))
        · rw [hu_eq, if_neg hp2]; exact ReachG.refl h12_RS
      exact reachG_trans hbase12
        (reachG_vert (fun i hi1 hi2 => hmem_col_q3 hq5 i (by omega) (by omega)))
    · have hbase : ReachG gplus (RegZone M N p' q p ∩ (D \ F)) u_reg (p' + 1, q - 3) :=
        reachG_trans (hr_row_p' hp'2 (q - 3) (by simp [hq5]) (by omega))
          (reachG_of_adj (hmem_row_p' hp'2 (q - 3) (by simp [hq5]) (by omega))
            (hmem_col_q3 hq5 (p' + 1) le_rfl (by omega))
            (Or.inl (Or.inl ⟨rfl, rfl⟩)))
      exact reachG_trans hbase
        (reachG_vert (fun i hi1 hi2 => hmem_col_q3 hq5 i (by omega) (by omega)))
  have hSE_sub : (D \ F).erase v_mob ⊆ D.erase v_mob :=
    Finset.erase_subset_erase v_mob Finset.sdiff_subset
  refine ⟨v_mob, w_r, v_next, ?_, reachG_mono hSE_sub (reachG_symm hr_u_wr), reachG_mono hSE_sub hr_vn⟩
  rcases hexit with ⟨hp'2, hwx, hwy_ge, hwy_vy, hvx, hq2N⟩ |
                    ⟨hq5, hwx_ge, hwy, hvx, hvy⟩ |
                    ⟨hwx_ge, hwx_le, hwy, hvx, hvy, hq2N⟩
  · -- Exit 1: w_r = (p', y), v_mob = (p' + 1, y), y >= q + 1
    rcases v_mob with ⟨vx, y⟩
    dsimp at hvx hwy_vy hvm_grid
    have hwr_eq : w_r = (p', y) := Prod.ext hwx hwy_vy
    have hvm_eq : (vx, y) = (p' + 1, y) := Prod.ext hvx rfl
    have hvn_eq : v_next = (p' + 2, y) := by
      rw [hvm_eq] at hadj1_vn; unfold InGrid at hvn_grid
      rcases v_next with ⟨nx, ny⟩; dsimp at hvn_grid
      rcases hadj1_vn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · exact Prod.ext h1.symm h2.symm
      · exfalso
        have hnx : nx = p' := by omega
        exact hvn_notR (mem_RegZone.mpr ⟨hvn_grid, Or.inl (by dsimp; omega)⟩)
      · exfalso
        have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR
          (hr_row_p' hp'2 ny (by split_ifs <;> omega) hvn_grid.2.2.2)
        exact hnadj (Or.inl (Or.inl ⟨h1, rfl⟩))
      · exfalso
        have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR
          (hr_row_p' hp'2 ny (by split_ifs <;> omega) hvn_grid.2.2.2)
        exact hnadj (Or.inl (Or.inl ⟨h1, rfl⟩))
    rw [hvm_eq, hwr_eq, hvn_eq]
    have hvnD' : (p' + 2, y) ∈ D := by rwa [← hvn_eq]
    have hvmD' : (p' + 1, y) ∈ D := by rwa [← hvm_eq]
    have hvmR' : (p' + 1, y) ∉ RegZone M N p' q p := by rwa [← hvm_eq]
    have hvm_n125' : gplus = true → (p' + 1, y) ≠ (1, 2) ∧ (p' + 1, y) ≠ (1, 5) := by rwa [← hvm_eq]
    unfold InGrid at hvm_grid; dsimp at hvm_grid
    by_cases hyN : y = N
    · rw [hyN] at hvnD' hvmD' hvmR' hvm_n125' ⊢
      exact mobilePair_horizT_right hN4 hcds.1 hvm_n125' hcds.2.1 hvmD' hvmR'
        (by omega) (by omega)
        (hq.q6 hp'2 N (by split_ifs <;> omega) le_rfl) hvnD'
        (hq.q6 hp'2 (N - 1) (by split_ifs <;> omega) (by omega))
    · exact mobilePair_horizT hvm_n125' hcds.2.1 hvmD' hvmR'
        (by omega) (by omega) (by omega) (by omega)
        (hq.q6 hp'2 y (by split_ifs <;> omega) hvm_grid.2.2.2) hvnD'
        (hq.q6 hp'2 (y - 1) (by split_ifs <;> omega) (by omega))
        (hq.q6 hp'2 (y + 1) (by split_ifs <;> omega) (by omega))
  · -- Exit 2: 5 <= q, w_r = (x, q - 3), v_mob = (x, q - 2), x >= p + 2
    rcases w_r with ⟨x, wy⟩
    dsimp at hwx_ge hwy hvx hwr_grid
    have hwr_eq : (x, wy) = (x, q - 3) := Prod.ext rfl hwy
    have hvm_eq : v_mob = (x, q - 2) := Prod.ext hvx hvy
    have hvn_eq : v_next = (x, q - 1) := by
      rw [hvm_eq] at hadj1_vn; unfold InGrid at hvn_grid
      rcases v_next with ⟨nx, ny⟩; dsimp at hvn_grid
      rcases hadj1_vn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · exfalso
        have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR
          (hr_col_q3 hq5 nx (by omega) hvn_grid.2.1)
        exact hnadj (Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))
      · exfalso
        have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR
          (hr_col_q3 hq5 nx (by omega) hvn_grid.2.1)
        exact hnadj (Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))
      · exact Prod.ext h1.symm (by omega)
      · exfalso
        exact hvn_notR (mem_RegZone.mpr ⟨hvn_grid, Or.inr (Or.inl (by dsimp; omega))⟩)
    rw [hvm_eq, hwr_eq, hvn_eq]
    have hvnD' : (x, q - 1) ∈ D := by rwa [← hvn_eq]
    have hvmD' : (x, q - 2) ∈ D := by rwa [← hvm_eq]
    have hvmR' : (x, q - 2) ∉ RegZone M N p' q p := by rwa [← hvm_eq]
    have hvm_n125' : gplus = true → (x, q - 2) ≠ (1, 2) ∧ (x, q - 2) ≠ (1, 5) := by rwa [← hvm_eq]
    unfold InGrid at hwr_grid; dsimp at hwr_grid
    by_cases hxM : x = M
    · rw [hxM] at hvnD' hvmD' hvmR' hvm_n125' ⊢
      rw [show q - 3 = q - 2 - 1 by omega, show q - 1 = q - 2 + 1 by omega]
      exact mobilePair_vertT_bot hM4 hcds.1 hvm_n125' hcds.2.1 hvmD' hvmR'
        (by omega) (by omega)
        (by rw [show q - 2 - 1 = q - 3 by omega]; exact hq.q5 hq5 M (by omega) le_rfl)
        (by rw [show q - 2 + 1 = q - 1 by omega]; exact hvnD')
        (by rw [show q - 2 - 1 = q - 3 by omega]; exact hq.q5 hq5 (M - 1) (by omega) (by omega))
    · rw [show q - 3 = q - 2 - 1 by omega, show q - 1 = q - 2 + 1 by omega]
      exact mobilePair_vertT hvm_n125' hcds.2.1 hvmD' hvmR'
        (by omega) (by omega) (by omega) (by omega)
        (by rw [show q - 2 - 1 = q - 3 by omega]; exact hq.q5 hq5 x (by omega) hwr_grid.2.1)
        (by rw [show q - 2 + 1 = q - 1 by omega]; exact hvnD')
        (by rw [show q - 2 - 1 = q - 3 by omega]; exact hq.q5 hq5 (x - 1) (by omega) (by omega))
        (by rw [show q - 2 - 1 = q - 3 by omega]; exact hq.q5 hq5 (x + 1) (by omega) (by omega))
  · -- Exit 3: p' + 1 <= x <= p - 1, w_r = (x, q), v_mob = (x, q + 1)
    rcases w_r with ⟨x, wy⟩
    dsimp at hwx_ge hwx_le hwy hvx hwr_grid
    have hwr_eq : (x, wy) = (x, q) := Prod.ext rfl hwy
    have hvm_eq : v_mob = (x, q + 1) := Prod.ext hvx hvy
    have hvn_eq : v_next = (x, q + 2) := by
      rw [hvm_eq] at hadj1_vn; unfold InGrid at hvn_grid
      have hvn_not_pq1 : v_next ≠ (p, q + 1) :=
        fun h => (Finset.mem_sdiff.mp hvnS).2 (h ▸ hF_pq1 (by omega))
      rcases v_next with ⟨nx, ny⟩; dsimp at hvn_grid
      rcases hadj1_vn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · exfalso
        by_cases hnx_p : nx = p
        · exact hvn_not_pq1 (Prod.ext hnx_p h2.symm)
        · have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR
            (hr_col_q nx (by omega) (by omega))
          exact hnadj (Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))
      · exfalso
        by_cases hnx_p' : nx = p'
        · exact hvn_notR (mem_RegZone.mpr ⟨hvn_grid, Or.inl (by dsimp; omega)⟩)
        · have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR
            (hr_col_q nx (by omega) (by omega))
          exact hnadj (Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))
      · exact Prod.ext h1.symm (by omega)
      · exfalso
        exact hvn_notR (mem_RegZone.mpr ⟨hvn_grid, Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))⟩)
    rw [hvm_eq, hwr_eq, hvn_eq]
    have hvnD' : (x, q + 2) ∈ D := by rwa [← hvn_eq]
    have hvmD' : (x, q + 1) ∈ D := by rwa [← hvm_eq]
    have hvmR' : (x, q + 1) ∉ RegZone M N p' q p := by rwa [← hvm_eq]
    have hvm_n125' : gplus = true → (x, q + 1) ≠ (1, 2) ∧ (x, q + 1) ≠ (1, 5) := by rwa [← hvm_eq]
    unfold InGrid at hwr_grid; dsimp at hwr_grid
    by_cases hx1 : x = 1
    · rw [hx1] at hvnD' hvmD' hvmR' hvm_n125' ⊢
      exact mobilePair_vertT_top hcds.1 hvm_n125' hcds.2.1 hvmD' hvmR'
        (by omega) (by omega)
        (hq.q1 1 (by omega) (by omega)) hvnD'
        (hq.q1 2 (by omega) (by omega))
    · exact mobilePair_vertT hvm_n125' hcds.2.1 hvmD' hvmR'
        (by omega) (by omega) (by omega) (by omega)
        (hq.q1 x hwx_ge (by omega)) hvnD'
        (by
          by_cases hxp' : x = p' + 1
          · have hp'2 : 2 ≤ p' := by have := qreg_p'_cases hv; omega
            rw [show x - 1 = p' by omega, show q + 1 - 1 = q by omega]
            exact hq.q6 hp'2 q (by split_ifs <;> omega) hq_hi
          · rw [show q + 1 - 1 = q by omega]
            exact hq.q1 (x - 1) (by omega) (by omega))
        (by rw [show q + 1 - 1 = q by omega]; exact hq.q1 (x + 1) (by omega) (by omega))

end OeisA369692Rect




namespace OeisA369692Rect

open OMA.S_oeis_a369692

-- ============================================================================
-- Part 1: RegZone Membership, SideFor Preservation, and Spine Reachability
-- ============================================================================

lemma validPass_of_gplus {M N p' q p : ℕ} (hv : ValidPass M N true p' q p) :
    p' = 0 ∧ q = 5 ∧ 7 ≤ N := by
  rcases hv.2.2.2.2 with ⟨h, _⟩ | ⟨_, hp'0, hq5, hN7⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · nomatch h
  · exact ⟨hp'0, hq5, hN7⟩
  · nomatch h
  · nomatch h

lemma validPass_of_p'_zero_q5 {M N : ℕ} {gplus : Bool} {q p : ℕ}
    (hv : ValidPass M N gplus 0 q p) (hq5 : 5 ≤ q) :
    gplus = true ∧ q = 5 ∧ 7 ≤ N := by
  rcases hv.2.2.2.2 with ⟨_, _, hq2⟩ | ⟨hg, _, hq_eq, hN7⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
  · omega
  · exact ⟨hg, hq_eq, hN7⟩
  · omega
  · omega

lemma sideFor_of_regZone_agree {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D D' : Finset (ℕ × ℕ)}
    (hv : ValidPass M N gplus p' q p) (hs : SideFor M gplus D)
    (hagree : ∀ z ∈ RegZone M N p' q p, (z ∈ D' ↔ z ∈ D)) :
    SideFor M gplus D' := by
  by_cases hg : gplus = true
  · subst hg
    obtain ⟨rfl, rfl, hN7⟩ := validPass_of_gplus hv
    have hp1 : 1 ≤ p := hv.2.2.1
    have hM4 : 4 ≤ M := hv.1
    refine sideFor_preserved_of_agree (N := N) (by omega) (by omega) hs (fun z hz => hagree z ?_)
    rw [mem_RegZone] at hz ⊢
    refine ⟨hz.1, ?_⟩
    unfold RegZonePred at *; omega
  · unfold SideFor; rw [if_neg hg]; trivial

lemma not_mem_RegZone_of_outside {M N p' q p x y : ℕ}
    (hp_lt : p < M) (hx : p' + 1 ≤ x) (hy : q ≤ y + 2)
    (h1 : ¬ (3 ≤ q ∧ x ≤ p ∧ y + 2 = q))
    (h2 : ¬ (x < p ∧ y + 1 = q))
    (h3 : ¬ (x ≤ p ∧ y = q))
    (h4 : ¬ (q + 1 = N ∧ x < p ∧ y = N)) :
    (x, y) ∉ RegZone M N p' q p := by
  rw [mem_RegZone]
  rintro ⟨_, hr⟩
  unfold RegZonePred at hr
  dsimp at hr
  omega

lemma qreg_mem_p'_q1 {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hq : QReg M N gplus p' q p D) (hp'2 : 2 ≤ p') :
    (p', q - 1) ∈ D := by
  have hv := hq.vp
  rcases qreg_q_cases hv with rfl | hq5
  · have hp'_eq : p' = 2 := by unfold ValidPass at hv; omega
    subst hp'_eq
    have hc := hq.q_card (le_refl 2)
    simp only [show ¬ (5 ≤ 2) by decide, ↓reduceIte] at hc
    exact (hc 1 (by omega) (by unfold ValidPass at hv; omega)).1
  · exact hq.q6 hp'2 (q - 1) (by simp [hq5]; omega) (by unfold ValidPass at hv; omega)

lemma qreg_mem_prev_q {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hq : QReg M N gplus p' q p D) (hp2 : 2 ≤ p) :
    (p - 1, q) ∈ RegZone M N p' q p ∩ D := by
  have hv := hq.vp
  have hM4 : 4 ≤ M := hv.1
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hp_hi : p ≤ M := hv.2.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  by_cases hp_eq : p = p' + 1
  · have hp'2 : 2 ≤ p' := by have := qreg_p'_cases hv; omega
    have h1 : p - 1 = p' := by omega
    rw [h1]
    refine Finset.mem_inter.mpr ⟨?_, hq.q6 hp'2 q (by split_ifs <;> omega) hq_hi⟩
    exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, hq_hi⟩, Or.inl le_rfl⟩
  · refine Finset.mem_inter.mpr ⟨?_, hq.q1 (p - 1) (by omega) (by omega)⟩
    exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, hq_hi⟩, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩

lemma pq_mem_RD {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hq : QReg M N gplus p' q p D) :
    (p, q) ∈ RegZone M N p' q p ∩ D := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  refine Finset.mem_inter.mpr ⟨?_, hq.q1 p hp_lo le_rfl⟩
  exact mem_RegZone.mpr ⟨⟨by omega, hv.2.2.2.1, by omega, hq_hi⟩, Or.inr (Or.inr (Or.inl ⟨le_rfl, rfl⟩))⟩

lemma reach_col_q_RD {M N : ℕ} {gplus : Bool} {p' q p x : ℕ} {D : Finset (ℕ × ℕ)}
    (hq : QReg M N gplus p' q p D) (hx1 : p' + 1 ≤ x) (hx2 : x ≤ p) :
    ReachG gplus (RegZone M N p' q p ∩ D) (x, q) (p, q) := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hp_hi : p ≤ M := hv.2.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  refine reachG_vert (fun i hi1 hi2 => Finset.mem_inter.mpr ⟨?_, hq.q1 i (by omega) (by omega)⟩)
  exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, hq_hi⟩, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩

lemma reach_row_p'_RD {M N : ℕ} {gplus : Bool} {p' q p y : ℕ} {D : Finset (ℕ × ℕ)}
    (hq : QReg M N gplus p' q p D) (hp'2 : 2 ≤ p')
    (hy1 : (if 5 ≤ q then q - 3 else q) ≤ y) (hy2 : y ≤ N) :
    ReachG gplus (RegZone M N p' q p ∩ D) (p', y) (p, q) := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hp_hi : p ≤ M := hv.2.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  have hmem_row : ∀ j, (if 5 ≤ q then q - 3 else q) ≤ j → j ≤ N → (p', j) ∈ RegZone M N p' q p ∩ D := by
    intro j hj1 hj2
    refine Finset.mem_inter.mpr ⟨?_, hq.q6 hp'2 j hj1 hj2⟩
    exact mem_RegZone.mpr ⟨⟨by omega, by omega, by split_ifs at hj1 <;> omega, hj2⟩, Or.inl le_rfl⟩
  have hr1 : ReachG gplus (RegZone M N p' q p ∩ D) (p', y) (p', q) :=
    reachG_horiz (fun j hj1 hj2 => hmem_row j (by split_ifs at hy1 ⊢ <;> omega) (by omega))
  have hp1q_RD : (p' + 1, q) ∈ RegZone M N p' q p ∩ D := by
    refine Finset.mem_inter.mpr ⟨?_, hq.q1 (p' + 1) le_rfl hp_lo⟩
    exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, hq_hi⟩, Or.inr (Or.inr (Or.inl ⟨hp_lo, rfl⟩))⟩
  have hr2 : ReachG gplus (RegZone M N p' q p ∩ D) (p', q) (p' + 1, q) :=
    reachG_of_adj (hmem_row q (by split_ifs <;> omega) hq_hi) hp1q_RD (Or.inl (Or.inl ⟨rfl, rfl⟩))
  exact reachG_trans hr1 (reachG_trans hr2 (reach_col_q_RD hq le_rfl hv.2.2.1))

lemma reach_col_q3_RD {M N : ℕ} {gplus : Bool} {p' q p x : ℕ} {D : Finset (ℕ × ℕ)}
    (hq : QReg M N gplus p' q p D) (hq5 : 5 ≤ q) (hx1 : p' + 1 ≤ x) (hx2 : x ≤ M) :
    ReachG gplus (RegZone M N p' q p ∩ D) (x, q - 3) (p, q) := by
  have hv := hq.vp
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  have hmem_c3 : ∀ i, p' + 1 ≤ i → i ≤ M → (i, q - 3) ∈ RegZone M N p' q p ∩ D := by
    intro i hi1 hi2
    refine Finset.mem_inter.mpr ⟨?_, hq.q5 hq5 i hi1 hi2⟩
    exact mem_RegZone.mpr ⟨⟨by omega, hi2, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩
  have hr1 : ReachG gplus (RegZone M N p' q p ∩ D) (x, q - 3) (p' + 1, q - 3) :=
    reachG_vert (fun i hi1 hi2 => hmem_c3 i (by omega) (by omega))
  rcases qreg_p'_cases hv with hp'0 | hp'2
  · subst hp'0
    obtain ⟨hg, hq_eq5, _⟩ := validPass_of_p'_zero_q5 hv hq5
    subst hq_eq5; subst hg
    have h12_RD : (1, 2) ∈ RegZone M N 0 5 p ∩ D := hmem_c3 1 le_rfl (by omega)
    have h15_RD : (1, 5) ∈ RegZone M N 0 5 p ∩ D := by
      refine Finset.mem_inter.mpr ⟨?_, hq.q1 1 le_rfl hv.2.2.1⟩
      exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, hq_hi⟩, Or.inr (Or.inr (Or.inl ⟨hv.2.2.1, rfl⟩))⟩
    have hr_virt : ReachG true (RegZone M N 0 5 p ∩ D) (1, 2) (1, 5) :=
      reachG_of_adj h12_RD h15_RD (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
    exact reachG_trans hr1 (reachG_trans hr_virt (reach_col_q_RD hq le_rfl hv.2.2.1))
  · have hp'q3_RD : (p', q - 3) ∈ RegZone M N p' q p ∩ D := by
      refine Finset.mem_inter.mpr ⟨?_, hq.q6 hp'2 (q - 3) (by simp [hq5]) (by omega)⟩
      exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl le_rfl⟩
    have hr_step : ReachG gplus (RegZone M N p' q p ∩ D) (p' + 1, q - 3) (p', q - 3) :=
      reachG_of_adj (hmem_c3 (p' + 1) le_rfl (by omega)) hp'q3_RD (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    exact reachG_trans hr1 (reachG_trans hr_step (reach_row_p'_RD hq hp'2 (by simp [hq5]) (by omega)))

lemma reach_prev_q_RD {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hq : QReg M N gplus p' q p D) (hp2 : 2 ≤ p) :
    ReachG gplus (RegZone M N p' q p ∩ D) (p - 1, q) (p, q) :=
  reachG_of_adj (qreg_mem_prev_q hq hp2) (pq_mem_RD hq) (Or.inl (Or.inl ⟨by omega, rfl⟩))

-- ============================================================================
-- Part 2: Master Post-Condition Lemma qreg_advance_of_mem & Swap Framework
-- ============================================================================

lemma sideFor_erase_of_coords {M : ℕ} {gplus : Bool} {D : Finset (ℕ × ℕ)} {v : ℕ × ℕ}
    (hs : SideFor M gplus D)
    (hnot : gplus = true → v.2 ≠ 2 ∧ v ≠ (1, 5)) :
    SideFor M gplus (D.erase v) := by
  unfold SideFor at hs ⊢
  by_cases hg : gplus = true
  · rw [if_pos hg] at hs ⊢
    obtain ⟨h1, h2⟩ := hnot hg
    refine ⟨fun x hx1 hx2 => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Finset.mem_erase.mpr ⟨fun h => h1 (by rw [← h]), (hs.1 x hx1 hx2).1⟩
    · intro hm; exact (hs.1 x hx1 hx2).2 (Finset.mem_of_mem_erase hm)
    · exact Finset.mem_erase.mpr ⟨fun h => h2 h.symm, hs.2.1⟩
    · intro hm; exact hs.2.2 (Finset.mem_of_mem_erase hm)
  · rw [if_neg hg]; trivial

lemma qreg_advance_of_mem {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D D' : Finset (ℕ × ℕ)}
    (hD_grid : ∀ z ∈ D, InGrid M N z)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hm' : MCDSG M N gplus (SideFor M gplus) D')
    (hmem' : (p + 1, q) ∈ D')
    (hagree : ∀ z ∈ RegZone M N p' q p, (z ∈ D' ↔ z ∈ D)) :
    QReg M N gplus p' q (p + 1) D' := by
  let R := RegZone M N p' q p
  have hv := hq.vp
  have hM4 : 4 ≤ M := hv.1
  have hN4 : 4 ≤ N := hv.2.1
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  have hRD_sub : R ∩ D ⊆ D' := by
    intro z hz
    obtain ⟨hzR, hzD⟩ := Finset.mem_inter.mp hz
    exact (hagree z hzR).mpr hzD
  -- Key Lemma A: (p, q - 1) not in D'
  have hnot_pq1 : (p, q - 1) ∉ D' := by
    intro hv_in
    let v := (p, q - 1)
    have hv_notR : v ∉ R := not_mem_RegZone_of_outside hp_lt hp_lo (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hRD_erase : R ∩ D ⊆ D'.erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => hv_notR (h ▸ (Finset.mem_inter.mp hz).1), hRD_sub hz⟩
    have hanc : (p, q) ∈ D'.erase v := hRD_erase (pq_mem_RD hq)
    have hp1q_er : (p + 1, q) ∈ D'.erase v :=
      Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hmem'⟩
    have hside_er : SideFor M gplus (D'.erase v) := by
      refine sideFor_erase_of_coords hm'.2.1 (fun hg => ?_)
      subst hg; obtain ⟨_, hq5, _⟩ := validPass_of_gplus hv
      dsimp [v]; rw [hq5]; exact ⟨by omega, by intro h; injection h; omega⟩
    apply mcdsG_not_mem hm' hv_in hanc hside_er
    · intro z hz
      by_cases hzv : z = v
      · subst hzv; right; exact ⟨(p, q), hanc, by unfold Adj1; dsimp [v]; omega⟩
      · rcases hm'.1.2.1 z hz with hzD' | ⟨u, huD', hadj⟩
        · left; exact Finset.mem_erase.mpr ⟨hzv, hzD'⟩
        · by_cases huv : u = v
          · subst huv
            unfold InGrid at hz
            have hcases : z = (p, q) ∨ z = (p + 1, q - 1) ∨
                (2 ≤ p ∧ z = (p - 1, q - 1)) ∨ (3 ≤ q ∧ z = (p, q - 2)) := by
              unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; dsimp [v] at hadj hz
              simp only [Prod.mk.injEq] at hadj ⊢; omega
            rcases hcases with rfl | rfl | ⟨hp2, rfl⟩ | ⟨_, rfl⟩
            · left; exact hanc
            · right; exact ⟨(p + 1, q), hp1q_er, by unfold Adj1; dsimp; omega⟩
            · by_cases hp_eq : p = p' + 1
              · have hp'2 : 2 ≤ p' := by have := qreg_p'_cases hv; omega
                left
                have heq_p : p - 1 = p' := by omega
                rw [heq_p]
                refine hRD_erase (Finset.mem_inter.mpr ⟨?_, qreg_mem_p'_q1 hq hp'2⟩)
                exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl le_rfl⟩
              · right; exact ⟨(p - 1, q), hRD_erase (qreg_mem_prev_q hq hp2), by unfold Adj1; dsimp; omega⟩
            · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
              right; refine ⟨(p, q - 3), hRD_erase (Finset.mem_inter.mpr ⟨?_, hq.q5 hq5 p hp_lo (by omega)⟩),
                by unfold Adj1; dsimp; omega⟩
              exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩
          · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD'⟩, hadj⟩
    · intro w hw hadj
      have hadj1 : Adj1 w v := by
        rcases hadj with h1 | ⟨hg, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
        · exact h1
        · subst hg; obtain ⟨_, hq5, _⟩ := validPass_of_gplus hv
          injection hv1; omega
        · subst hg; obtain ⟨_, hq5, _⟩ := validPass_of_gplus hv
          injection hv1; omega
      have hwg := hm'.1.1 w (Finset.mem_of_mem_erase hw)
      unfold InGrid at hwg
      have hcases : w = (p, q) ∨ w = (p + 1, q - 1) ∨
          (2 ≤ p ∧ w = (p - 1, q - 1)) ∨ (3 ≤ q ∧ w = (p, q - 2)) := by
        unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; dsimp [v] at hadj1
        simp only [Prod.mk.injEq] at hadj1 hwg ⊢; omega
      rcases hcases with rfl | rfl | ⟨hp2, rfl⟩ | ⟨_, rfl⟩
      · exact ReachG.refl hanc
      · exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
          (ReachG.step hp1q_er (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hanc))
      · by_cases hp_eq : p = p' + 1
        · exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
            (reachG_mono hRD_erase (reach_prev_q_RD hq hp2))
        · exfalso
          have hwR : (p - 1, q - 1) ∈ R := mem_RegZone.mpr ⟨hwg,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨hq_lo, by omega, by omega⟩)))⟩
          exact hq.q2 (p - 1) (by omega) (by omega) ((hagree _ hwR).mp (Finset.mem_of_mem_erase hw))
      · exfalso
        have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
        have hwR : (p, q - 2) ∈ R := mem_RegZone.mpr ⟨hwg,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, le_rfl, by omega⟩)))))⟩
        exact hq.q4 hq5 p hp_lo le_rfl ((hagree _ hwR).mp (Finset.mem_of_mem_erase hw))
  -- Key Lemma B: 5 <= q -> (p + 1, q - 2) not in D'
  have hnot_p1q2 : 5 ≤ q → (p + 1, q - 2) ∉ D' := by
    intro hq5 hv_in
    let v := (p + 1, q - 2)
    have hv_notR : v ∉ R := not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hRD_erase : R ∩ D ⊆ D'.erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => hv_notR (h ▸ (Finset.mem_inter.mp hz).1), hRD_sub hz⟩
    have hanc : (p, q) ∈ D'.erase v := hRD_erase (pq_mem_RD hq)
    have hp1q_er : (p + 1, q) ∈ D'.erase v :=
      Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hmem'⟩
    have hside_er : SideFor M gplus (D'.erase v) := by
      refine sideFor_erase_of_coords hm'.2.1 (fun hg => ?_)
      subst hg; obtain ⟨_, hq_eq, _⟩ := validPass_of_gplus hv
      dsimp [v]; rw [hq_eq]; exact ⟨by omega, by intro h; injection h; omega⟩
    have hc3_er : ∀ x, p' + 1 ≤ x → x ≤ M → (x, q - 3) ∈ D'.erase v := by
      intro x hx1 hx2
      refine hRD_erase (Finset.mem_inter.mpr ⟨?_, hq.q5 hq5 x hx1 hx2⟩)
      exact mem_RegZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩
    apply mcdsG_not_mem hm' hv_in hanc hside_er
    · intro z hz
      by_cases hzv : z = v
      · subst hzv; right; exact ⟨(p + 1, q - 3), hc3_er (p + 1) (by omega) (by omega),
          by unfold Adj1; dsimp [v]; omega⟩
      · rcases hm'.1.2.1 z hz with hzD' | ⟨u, huD', hadj⟩
        · left; exact Finset.mem_erase.mpr ⟨hzv, hzD'⟩
        · by_cases huv : u = v
          · subst huv
            unfold InGrid at hz
            have hcases : z = (p + 1, q - 3) ∨ z = (p + 1, q - 1) ∨ z = (p, q - 2) ∨
                (p + 2 ≤ M ∧ z = (p + 2, q - 2)) := by
              unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; dsimp [v] at hadj hz
              simp only [Prod.mk.injEq] at hadj ⊢; omega
            rcases hcases with rfl | rfl | rfl | ⟨hp2M, rfl⟩
            · left; exact hc3_er (p + 1) (by omega) (by omega)
            · right; exact ⟨(p + 1, q), hp1q_er, by unfold Adj1; dsimp; omega⟩
            · right; exact ⟨(p, q - 3), hc3_er p hp_lo (by omega), by unfold Adj1; dsimp; omega⟩
            · right; exact ⟨(p + 2, q - 3), hc3_er (p + 2) (by omega) hp2M, by unfold Adj1; dsimp; omega⟩
          · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD'⟩, hadj⟩
    · intro w hw hadj
      have hadj1 : Adj1 w v := by
        rcases hadj with h1 | ⟨_, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
        · exact h1
        · injection hv1; omega
        · injection hv1; omega
      have hwg := hm'.1.1 w (Finset.mem_of_mem_erase hw)
      unfold InGrid at hwg
      have hcases : w = (p + 1, q - 3) ∨ w = (p + 1, q - 1) ∨ w = (p, q - 2) ∨
          (p + 2 ≤ M ∧ w = (p + 2, q - 2)) := by
        unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; dsimp [v] at hadj1
        simp only [Prod.mk.injEq] at hadj1 hwg ⊢; omega
      rcases hcases with rfl | rfl | rfl | ⟨hp2M, rfl⟩
      · exact reachG_mono hRD_erase (reach_col_q3_RD hq hq5 (by omega) (by omega))
      · exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
          (ReachG.step hp1q_er (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hanc))
      · exfalso
        have hwR : (p, q - 2) ∈ R := mem_RegZone.mpr ⟨hwg,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, le_rfl, by omega⟩)))))⟩
        exact hq.q4 hq5 p hp_lo le_rfl ((hagree _ hwR).mp (Finset.mem_of_mem_erase hw))
      · exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
          (reachG_mono hRD_erase (reach_col_q3_RD hq hq5 (by omega) hp2M))
  -- Key Lemma C: p + 1 = M -> (M, q - 1) not in D'
  have hnot_Mq1 : p + 1 = M → (M, q - 1) ∉ D' := by
    intro hp1M hv_in
    let v := (M, q - 1)
    have hv_notR : v ∉ R := not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hRD_erase : R ∩ D ⊆ D'.erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => hv_notR (h ▸ (Finset.mem_inter.mp hz).1), hRD_sub hz⟩
    have hanc : (M, q) ∈ D'.erase v :=
      Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hp1M ▸ hmem'⟩
    have hpq_er : (p, q) ∈ D'.erase v := hRD_erase (pq_mem_RD hq)
    have hside_er : SideFor M gplus (D'.erase v) := by
      refine sideFor_erase_of_coords hm'.2.1 (fun hg => ?_)
      subst hg; obtain ⟨_, hq_eq, _⟩ := validPass_of_gplus hv
      dsimp [v]; rw [hq_eq]; exact ⟨by omega, by intro h; injection h; omega⟩
    apply mcdsG_not_mem hm' hv_in hanc hside_er
    · intro z hz
      by_cases hzv : z = v
      · subst hzv; right; exact ⟨(M, q), hanc, by unfold Adj1; dsimp [v]; omega⟩
      · rcases hm'.1.2.1 z hz with hzD' | ⟨u, huD', hadj⟩
        · left; exact Finset.mem_erase.mpr ⟨hzv, hzD'⟩
        · by_cases huv : u = v
          · subst huv
            unfold InGrid at hz
            have hcases : z = (M, q) ∨ z = (p, q - 1) ∨ (3 ≤ q ∧ z = (M, q - 2)) := by
              unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; dsimp [v] at hadj hz
              simp only [Prod.mk.injEq] at hadj ⊢; omega
            rcases hcases with rfl | rfl | ⟨_, rfl⟩
            · left; exact hanc
            · right; exact ⟨(p, q), hpq_er, by unfold Adj1; dsimp; omega⟩
            · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
              right; refine ⟨(M, q - 3), hRD_erase (Finset.mem_inter.mpr ⟨?_, hq.q5 hq5 M (by omega) le_rfl⟩),
                by unfold Adj1; dsimp; omega⟩
              exact mem_RegZone.mpr ⟨⟨by omega, le_rfl, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩
          · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD'⟩, hadj⟩
    · intro w hw hadj
      have hadj1 : Adj1 w v := by
        rcases hadj with h1 | ⟨_, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
        · exact h1
        · injection hv1; omega
        · injection hv1; omega
      have hwg := hm'.1.1 w (Finset.mem_of_mem_erase hw)
      unfold InGrid at hwg
      have hcases : w = (M, q) ∨ w = (p, q - 1) ∨ (3 ≤ q ∧ w = (M, q - 2)) := by
        unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; dsimp [v] at hadj1
        simp only [Prod.mk.injEq] at hadj1 hwg ⊢; omega
      rcases hcases with rfl | rfl | ⟨_, rfl⟩
      · exact ReachG.refl hanc
      · exact absurd (Finset.mem_of_mem_erase hw) hnot_pq1
      · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
        rw [← hp1M] at hw
        exact absurd (Finset.mem_of_mem_erase hw) (hnot_p1q2 hq5)
  -- Key Lemma D: q + 1 = N -> (p, N) not in D'
  have hnot_pN : q + 1 = N → (p, N) ∉ D' := by
    intro hqN hv_in
    let v := (p, N)
    have hv_notR : v ∉ R := not_mem_RegZone_of_outside hp_lt hp_lo (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hRD_erase : R ∩ D ⊆ D'.erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => hv_notR (h ▸ (Finset.mem_inter.mp hz).1), hRD_sub hz⟩
    have hanc : (p, q) ∈ D'.erase v := hRD_erase (pq_mem_RD hq)
    have hp1q_er : (p + 1, q) ∈ D'.erase v :=
      Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hmem'⟩
    have hside_er : SideFor M gplus (D'.erase v) := by
      refine sideFor_erase_of_coords hm'.2.1 (fun hg => ?_)
      subst hg; obtain ⟨_, _, hN7⟩ := validPass_of_gplus hv
      dsimp [v]; exact ⟨by omega, by intro h; injection h; omega⟩
    apply mcdsG_not_mem hm' hv_in hanc hside_er
    · intro z hz
      by_cases hzv : z = v
      · subst hzv; right; exact ⟨(p, q), hanc, by unfold Adj1; dsimp [v]; omega⟩
      · rcases hm'.1.2.1 z hz with hzD' | ⟨u, huD', hadj⟩
        · left; exact Finset.mem_erase.mpr ⟨hzv, hzD'⟩
        · by_cases huv : u = v
          · subst huv
            unfold InGrid at hz
            have hcases : z = (p, q) ∨ z = (p + 1, N) ∨ (2 ≤ p ∧ z = (p - 1, N)) := by
              unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; dsimp [v] at hadj hz
              simp only [Prod.mk.injEq] at hadj ⊢; omega
            rcases hcases with rfl | rfl | ⟨hp2, rfl⟩
            · left; exact hanc
            · right; exact ⟨(p + 1, q), hp1q_er, by unfold Adj1; dsimp; omega⟩
            · right; exact ⟨(p - 1, q), hRD_erase (qreg_mem_prev_q hq hp2), by unfold Adj1; dsimp; omega⟩
          · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD'⟩, hadj⟩
    · intro w hw hadj
      have hadj1 : Adj1 w v := by
        rcases hadj with h1 | ⟨hg, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
        · exact h1
        · subst hg; obtain ⟨_, _, hN7⟩ := validPass_of_gplus hv
          injection hv1; omega
        · subst hg; obtain ⟨_, _, hN7⟩ := validPass_of_gplus hv
          injection hv1; omega
      have hwg := hm'.1.1 w (Finset.mem_of_mem_erase hw)
      unfold InGrid at hwg
      have hcases : w = (p, q) ∨ w = (p + 1, N) ∨ (2 ≤ p ∧ w = (p - 1, N)) := by
        unfold Adj1 at hadj1; rcases w with ⟨wx, wy⟩; dsimp [v] at hadj1
        simp only [Prod.mk.injEq] at hadj1 hwg ⊢; omega
      rcases hcases with rfl | rfl | ⟨hp2, rfl⟩
      · exact ReachG.refl hanc
      · exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
          (ReachG.step hp1q_er (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hanc))
      · by_cases hp_eq : p = p' + 1
        · exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
            (reachG_mono hRD_erase (reach_prev_q_RD hq hp2))
        · exfalso
          have hwR : (p - 1, N) ∈ R := mem_RegZone.mpr ⟨hwg,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqN, by omega, rfl⟩)))))⟩
          exact hq.q9 hqN (p - 1) (by omega) (by omega) ((hagree _ hwR).mp (Finset.mem_of_mem_erase hw))
  -- Assemble QReg M N gplus p' q (p + 1) D':
  refine ⟨?_, ?_, ?_, hnot_Mq1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hM4, hN4, by omega, by omega, ?_⟩
    rcases hv.2.2.2.2 with h | h | ⟨hg, hp', hq2, hp3⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hg, hp', hq2, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro x hx1 hx2
    by_cases hxp : x = p + 1
    · subst hxp; exact hmem'
    · have hxR : (x, q) ∈ R := mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, hq_hi⟩,
        Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩
      exact (hagree _ hxR).mpr (hq.q1 x hx1 (by omega))
  · intro x hx1 hx2
    by_cases hxp : x = p
    · subst hxp; exact hnot_pq1
    · have hxR : (x, q - 1) ∈ R := mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hq_lo, by omega, by omega⟩)))⟩
      exact fun hm => hq.q2 x hx1 (by omega) ((hagree _ hxR).mp hm)
  · intro hq5 x hx1 hx2
    by_cases hxp : x = p + 1
    · subst hxp; exact hnot_p1q2 hq5
    · have hxR : (x, q - 2) ∈ R := mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))⟩
      exact fun hm => hq.q4 hq5 x hx1 (by omega) ((hagree _ hxR).mp hm)
  · intro hq5 x hx1 hx2
    have hxR : (x, q - 3) ∈ R := mem_RegZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩,
      Or.inr (Or.inl (by omega))⟩
    exact (hagree _ hxR).mpr (hq.q5 hq5 x hx1 hx2)
  · intro hp'2 y hy1 hy2
    have hyR : (p', y) ∈ R := mem_RegZone.mpr ⟨⟨by omega, by omega, by split_ifs at hy1 <;> omega, hy2⟩,
      Or.inl le_rfl⟩
    exact (hagree _ hyR).mpr (hq.q6 hp'2 y hy1 hy2)
  · intro hp'2 y hy1 hy2
    have hyR : (p' - 1, y) ∈ R := mem_RegZone.mpr ⟨⟨by omega, by omega, by split_ifs at hy1 <;> omega, hy2⟩,
      Or.inl (by omega)⟩
    exact fun hm => hq.q7 hp'2 y hy1 hy2 ((hagree _ hyR).mp hm)
  · intro hq5 x hx1 hx2
    have hxR : (x, q - 4) ∈ R := mem_RegZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩,
      Or.inr (Or.inl (by omega))⟩
    exact fun hm => hq.q8 hq5 x hx1 hx2 ((hagree _ hxR).mp hm)
  · intro hqN x hx1 hx2
    by_cases hxp : x = p
    · subst hxp; exact hnot_pN hqN
    · have hxR : (x, N) ∈ R := mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, le_rfl⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hqN, by omega, rfl⟩)))))⟩
      exact fun hm => hq.q9 hqN x hx1 (by omega) ((hagree _ hxR).mp hm)
  · intro hp'2
    have hc := hq.q_card hp'2
    by_cases hq5 : 5 ≤ q
    · simp only [hq5, ↓reduceIte] at hc ⊢
      have heq_f : D'.filter (fun z => z.1 ≤ p' ∨ z.2 ≤ q - 3) =
          D.filter (fun z => z.1 ≤ p' ∨ z.2 ≤ q - 3) := by
        ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hzD', hle⟩
          have hzR : z ∈ R := mem_RegZone.mpr ⟨hm'.1.1 z hzD', by unfold RegZonePred; omega⟩
          exact ⟨(hagree z hzR).mp hzD', hle⟩
        · rintro ⟨hzD, hle⟩
          have hzR : z ∈ R := mem_RegZone.mpr ⟨hD_grid z hzD, by unfold RegZonePred; omega⟩
          exact ⟨(hagree z hzR).mpr hzD, hle⟩
      rw [heq_f, hc]
    · simp only [hq5, ↓reduceIte] at hc ⊢
      have hp'_eq : p' = 2 := by unfold ValidPass at hv; omega
      intro y hy1 hy2
      have h2yR : (2, y) ∈ R := mem_RegZone.mpr ⟨⟨by omega, by omega, hy1, hy2⟩, Or.inl (by omega)⟩
      have h1yR : (1, y) ∈ R := mem_RegZone.mpr ⟨⟨by omega, by omega, hy1, hy2⟩, Or.inl (by omega)⟩
      exact ⟨(hagree _ h2yR).mpr (hc y hy1 hy2).1, fun hm => (hc y hy1 hy2).2 ((hagree _ h1yR).mp hm)⟩

lemma dom1_of_sdiff_union {M N : ℕ} {D U U' : Finset (ℕ × ℕ)}
    (hdom : Dom1 M N D)
    (hcov : ∀ z, InGrid M N z → (z ∈ U ∨ ∃ u ∈ U, Adj1 u z) →
      (z ∈ (D \ U) ∪ U' ∨ ∃ v ∈ (D \ U) ∪ U', Adj1 v z)) :
    Dom1 M N ((D \ U) ∪ U') := by
  intro z hz
  by_cases hzu : z ∈ U
  · exact hcov z hz (Or.inl hzu)
  · by_cases hex : ∃ u ∈ U, Adj1 u z
    · exact hcov z hz (Or.inr hex)
    · rcases hdom z hz with hzD | ⟨u, huD, hadj⟩
      · left; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzD, hzu⟩)
      · have hu_not : u ∉ U := fun huU => hex ⟨u, huU, hadj⟩
        right; exact ⟨u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huD, hu_not⟩), hadj⟩

lemma rd_sub_swap {M N p' q p : ℕ} {D U U' : Finset (ℕ × ℕ)}
    (hU_notR : ∀ z ∈ U, z ∉ RegZone M N p' q p) :
    RegZone M N p' q p ∩ D ⊆ (D \ U) ∪ U' := by
  intro z hz
  obtain ⟨hzR, hzD⟩ := Finset.mem_inter.mp hz
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzD, fun hzU => hU_notR z hzU hzR⟩)

lemma step_L4_finish_swap {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D U U' : Finset (ℕ × ℕ)}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hU_sub : U ⊆ D)
    (hcard : U'.card ≤ U.card)
    (hU_notR : ∀ z ∈ U, z ∉ RegZone M N p' q p)
    (hU'_notR : ∀ z ∈ U', z ∉ RegZone M N p' q p)
    (hp1q_mem : (p + 1, q) ∈ U')
    (hU'_grid : ∀ z ∈ U', InGrid M N z)
    (hcov : ∀ z, InGrid M N z → (z ∈ U ∨ ∃ u ∈ U, Adj1 u z) →
      (z ∈ (D \ U) ∪ U' ∨ ∃ v ∈ (D \ U) ∪ U', Adj1 v z))
    (hU'_reach : ∀ v ∈ U', ReachG gplus ((D \ U) ∪ U') v (p, q))
    (hN_reach : ∀ w ∈ D \ U, (∃ u ∈ U, Adj1 w u) → ReachG gplus ((D \ U) ∪ U') w (p, q)) :
    MCDSG M N gplus (SideFor M gplus) ((D \ U) ∪ U') ∧
    ((D \ U) ∪ U').card = D.card ∧
    QReg M N gplus p' q (p + 1) ((D \ U) ∪ U') := by
  let R := RegZone M N p' q p
  let D' := (D \ U) ∪ U'
  have hv := hq.vp
  have hagree : ∀ z ∈ R, (z ∈ D' ↔ z ∈ D) := by
    intro z hzR
    have hnU : z ∉ U := fun h => hU_notR z h hzR
    have hnU' : z ∉ U' := fun h => hU'_notR z h hzR
    simp [D', Finset.mem_union, Finset.mem_sdiff, hnU, hnU']
  have hside' : SideFor M gplus D' := sideFor_of_regZone_agree hv hm.2.1 hagree
  have hpq_RD := pq_mem_RD hq
  have hpq_sdiff : (p, q) ∈ D \ U :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hpq_RD).2, fun h => hU_notR _ h (Finset.mem_inter.mp hpq_RD).1⟩
  have hpq_D' : (p, q) ∈ D' := Finset.mem_union_left _ hpq_sdiff
  have hswap := mcdsG_swap hm hU_sub hcard hU'_grid hside'
    (dom1_of_sdiff_union hm.1.2.1 hcov)
    hpq_sdiff hpq_D' (ReachG.refl hpq_D') hU'_reach
    (fun w hw ⟨u, hu, hadj⟩ => by
      have hadj1 : Adj1 w u := by
        rcases hadj with h1 | ⟨hg, ⟨_, hu1⟩ | ⟨_, hu1⟩⟩
        · exact h1
        · exfalso; subst hg
          obtain ⟨rfl, rfl, hN7⟩ := validPass_of_gplus hv
          have hM4 : 4 ≤ M := hv.1
          have hp1 : 1 ≤ p := hv.2.2.1
          refine hU_notR u hu (hu1 ▸ mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩)
          unfold RegZonePred; omega
        · exfalso; subst hg
          obtain ⟨rfl, rfl, hN7⟩ := validPass_of_gplus hv
          have hM4 : 4 ≤ M := hv.1
          refine hU_notR u hu (hu1 ▸ mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩)
          unfold RegZonePred; omega
      exact hN_reach w hw ⟨u, hu, hadj1⟩)
  exact ⟨hswap.1, hswap.2, qreg_advance_of_mem hm.1.1 hq hp_lt hswap.1
    (Finset.mem_union_right _ hp1q_mem) hagree⟩

-- ============================================================================
-- Part 3: Structural Helpers for step_L4 (forced_p2_q1, leaf, forced_bridge)
-- ============================================================================

lemma reachG_erase_leaf {gplus : Bool} {D : Finset (ℕ × ℕ)} {u w0 r : ℕ × ℕ}
    (hconn : ConnG gplus D) (hu : u ∈ D) (hw0 : w0 ∈ D.erase u) (hr : r ∈ D.erase u)
    (hleaf : ∀ z ∈ D, AdjG gplus u z → z = w0) :
    ReachG gplus (D.erase u) w0 r := by
  obtain ⟨W, hwW⟩ := reachG_to_walkG (hconn.2 w0 (Finset.mem_of_mem_erase hw0) r (Finset.mem_of_mem_erase hr))
  obtain ⟨P, hpP, _⟩ := walkG_shorten hwW
  obtain ⟨⟨hne, hhead, hlast, hmem, hchain⟩, hnd⟩ := hpP
  refine walkG_to_reachG ⟨hne, hhead, hlast, ?_, hchain⟩
  intro z hz
  refine Finset.mem_erase.mpr ⟨?_, hmem z hz⟩
  rintro rfl
  obtain ⟨P1, P2, rfl⟩ := List.mem_iff_append.mp hz
  cases P2 with
  | nil =>
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast
    exact (Finset.mem_erase.mp hr).1 hlast.symm
  | cons zn P2' =>
    have hc_tail := List.IsChain.right_of_append hchain
    have hadj_uzn : AdjG gplus z zn := by cases hc_tail with | cons_cons h _ => exact h
    have hzn_eq : zn = w0 := hleaf zn (hmem zn (by simp)) hadj_uzn
    subst hzn_eq
    cases P1 with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      exact (Finset.mem_erase.mp hw0).1 hhead.symm
    | cons a P1' =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      subst a
      have hnd_cons := List.nodup_cons.mp hnd
      exact hnd_cons.1 (by simp)

lemma forced_p2_q1 {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hnot_p1q : (p + 1, q) ∉ D)
    (hnot_pq1 : (p, q - 1) ∉ D)
    (hnot_p1q2 : 5 ≤ q → (p + 1, q - 2) ∉ D) :
    p + 2 ≤ M ∧ (p + 1, q - 1) ∉ D ∧ (p + 2, q - 1) ∈ D := by
  have hv := hq.vp
  have hM4 : 4 ≤ M := hv.1
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  have hpq_D : (p, q) ∈ D := hq.q1 p hp_lo le_rfl
  -- Step 1: (p + 1, q - 1) not in D
  have hnot_p1q1 : (p + 1, q - 1) ∉ D := by
    intro hv_in
    let v := (p + 1, q - 1)
    -- Since D is connected and (p, q) in D with (p, q) != v, v must have a neighbor in D,
    -- which can ONLY be (p + 2, q - 1):
    obtain ⟨W, hwW⟩ := reachG_to_walkG (hm.1.2.2.2 v hv_in (p, q) hpq_D)
    cases W with
    | nil => exact hwW.1 rfl
    | cons a t =>
      have ha : a = v := by simpa using hwW.2.1
      subst ha
      cases t with
      | nil =>
        have hv_eq : v = (p, q) := by simpa using hwW.2.2.1
        dsimp [v] at hv_eq; injection hv_eq; omega
      | cons w1 t' =>
        have hadj_vw1 : AdjG gplus v w1 := by cases hwW.2.2.2.2 with | cons_cons h _ => exact h
        have hw1_D : w1 ∈ D := hwW.2.2.2.1 w1 (by simp)
        have hw1_g := hm.1.1 w1 hw1_D
        have hadj1_vw1 : Adj1 v w1 := by
          rcases hadj_vw1 with h1 | ⟨_, ⟨hu1, _⟩ | ⟨hu1, _⟩⟩
          · exact h1
          · dsimp [v] at hu1; injection hu1; omega
          · dsimp [v] at hu1; injection hu1; omega
        have hw1_eq : p + 2 ≤ M ∧ w1 = (p + 2, q - 1) := by
          unfold Adj1 at hadj1_vw1; unfold InGrid at hw1_g
          rcases w1 with ⟨wx, wy⟩; dsimp [v] at hadj1_vw1 hw1_g
          simp only [Prod.mk.injEq] at hadj1_vw1 ⊢
          by_cases h2 : p + 2 ≤ M ∧ (wx = p + 2 ∧ wy = q - 1)
          · exact h2
          · exfalso
            have hcases : (wx = p + 1 ∧ wy = q) ∨ (wx = p ∧ wy = q - 1) ∨
                (3 ≤ q ∧ wx = p + 1 ∧ wy = q - 2) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hq3, rfl, rfl⟩
            · exact hnot_p1q hw1_D
            · exact hnot_pq1 hw1_D
            · exact hnot_p1q2 (by have := qreg_q_cases hv; omega) hw1_D
        obtain ⟨hp2M, rfl⟩ := hw1_eq
        -- Now (p + 2, q - 1) in D.erase v, and deleting v keeps Dom1 and ConnG!
        have hp2q1_er : (p + 2, q - 1) ∈ D.erase v :=
          Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hw1_D⟩
        have hpq_er : (p, q) ∈ D.erase v :=
          Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hpq_D⟩
        have hside_er : SideFor M gplus (D.erase v) := by
          refine sideFor_erase_of_coords hm.2.1 (fun hg => ?_)
          subst hg; obtain ⟨_, hq5, _⟩ := validPass_of_gplus hv
          dsimp [v]; rw [hq5]; exact ⟨by omega, by intro h; injection h; omega⟩
        apply mcdsG_not_mem hm hv_in hp2q1_er hside_er
        · intro z hz
          by_cases hzv : z = v
          · subst hzv; right; exact ⟨(p + 2, q - 1), hp2q1_er, by unfold Adj1; dsimp [v]; omega⟩
          · rcases hm.1.2.1 z hz with hzD | ⟨u, huD, hadj⟩
            · left; exact Finset.mem_erase.mpr ⟨hzv, hzD⟩
            · by_cases huv : u = v
              · subst huv
                unfold InGrid at hz
                have hcases : z = (p + 2, q - 1) ∨ z = (p + 1, q) ∨ z = (p, q - 1) ∨
                    (3 ≤ q ∧ z = (p + 1, q - 2)) := by
                  unfold Adj1 at hadj; rcases z with ⟨zx, zy⟩; dsimp [v] at hadj hz
                  simp only [Prod.mk.injEq] at hadj ⊢; omega
                rcases hcases with rfl | rfl | rfl | ⟨_, rfl⟩
                · left; exact hp2q1_er
                · right; exact ⟨(p, q), hpq_er, by unfold Adj1; dsimp; omega⟩
                · right; exact ⟨(p, q), hpq_er, by unfold Adj1; dsimp; omega⟩
                · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
                  right; exact ⟨(p + 1, q - 3), Finset.mem_erase.mpr ⟨by intro h; injection h; omega,
                    hq.q5 hq5 (p + 1) (by omega) (by omega)⟩, by unfold Adj1; dsimp; omega⟩
              · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD⟩, hadj⟩
        · intro w hw hadj
          have hadj1 : Adj1 w v := by
            rcases hadj with h1 | ⟨_, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
            · exact h1
            · injection hv1; omega
            · injection hv1; omega
          have hwg := hm.1.1 w (Finset.mem_of_mem_erase hw)
          have hwD := Finset.mem_of_mem_erase hw
          unfold Adj1 at hadj1; unfold InGrid at hwg
          rcases w with ⟨wx, wy⟩; dsimp [v] at hadj1
          by_cases heq2 : wx = p + 2 ∧ wy = q - 1
          · rcases heq2 with ⟨rfl, rfl⟩; exact ReachG.refl hp2q1_er
          · exfalso
            have hcases : (wx = p + 1 ∧ wy = q) ∨ (wx = p ∧ wy = q - 1) ∨
                (3 ≤ q ∧ wx = p + 1 ∧ wy = q - 2) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
            · exact hnot_p1q hwD
            · exact hnot_pq1 hwD
            · exact hnot_p1q2 (by have := qreg_q_cases hv; omega) hwD
  -- Step 2: Domination of (p + 1, q - 1) forces p + 2 <= M and (p + 2, q - 1) in D!
  have hg_p1q1 : InGrid M N (p + 1, q - 1) := ⟨by omega, by omega, by omega, by omega⟩
  rcases hm.1.2.1 (p + 1, q - 1) hg_p1q1 with hm_in | ⟨u, huD, hadj⟩
  · exact absurd hm_in hnot_p1q1
  · have hug := hm.1.1 u huD
    unfold Adj1 at hadj; unfold InGrid at hug
    rcases u with ⟨ux, uy⟩; dsimp at hadj hug
    by_cases heq2 : p + 2 ≤ M ∧ ux = p + 2 ∧ uy = q - 1
    · rcases heq2 with ⟨hp2M, rfl, rfl⟩; exact ⟨hp2M, hnot_p1q1, huD⟩
    · exfalso
      have hcases : (ux = p + 1 ∧ uy = q) ∨ (ux = p ∧ uy = q - 1) ∨
          (3 ≤ q ∧ ux = p + 1 ∧ uy = q - 2) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact hnot_p1q huD
      · exact hnot_pq1 huD
      · exact hnot_p1q2 (by have := qreg_q_cases hv; omega) huD

lemma forced_bridge_pq1 {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D F : Finset (ℕ × ℕ)}
    {u_reg v_tgt : ℕ × ℕ}
    (hcds : CDSG M N gplus D)
    (hq : QReg M N gplus p' q p D) (_hp_lt : p < M)
    (hnot_p1q : (p + 1, q) ∉ D)
    (hnot_pq1 : (p, q - 1) ∉ D)
    (hF_eq : F = {(p, q), (p, q + 1)})
    (hu_eq : u_reg = if 2 ≤ p then (p - 1, q) else (1, 2))
    (hv_D : v_tgt ∈ D) (hv_x : p + 2 ≤ v_tgt.1)
    (hnot_avoid : ¬ ((2 ≤ p ∨ gplus = true) ∧ ReachG gplus (D \ F) u_reg v_tgt)) :
    q + 1 ≤ N ∧ (p, q + 1) ∈ D ∧
    ((q + 2 ≤ N ∧ (p, q + 2) ∈ D \ F ∧ ReachG gplus (D \ F) (p, q + 2) v_tgt) ∨
     ((p + 1, q + 1) ∈ D \ F ∧ ReachG gplus (D \ F) (p + 1, q + 1) v_tgt)) := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  let anc : ℕ × ℕ := if 2 ≤ p then (p - 1, q) else (if gplus = true then (1, 2) else (1, q))
  have hanc_D : anc ∈ D := by
    dsimp [anc]
    split_ifs with hp2 hg
    · exact (Finset.mem_inter.mp (qreg_mem_prev_q hq hp2)).2
    · subst hg; obtain ⟨rfl, rfl, _⟩ := validPass_of_gplus hv
      exact hq.q5 (by decide) 1 le_rfl (by omega)
    · have hp1 : p = 1 := by omega
      rw [← hp1]; exact hq.q1 p hp_lo le_rfl
  obtain ⟨W, hwW⟩ := reachG_to_walkG (hcds.2.2.2 anc hanc_D v_tgt hv_D)
  obtain ⟨P, hpP, _⟩ := walkG_shorten hwW
  obtain ⟨⟨hne, hhead, hlast, hmem, hchain⟩, hnd⟩ := hpP
  -- Helper: any occurrence of (p, q) in P must be followed by w with w = anc or w = (p, q + 1),
  -- and since P is Nodup starting at anc, w = (p, q + 1)!
  have hpq_succ : ∀ L1 L2, P = L1 ++ (p, q) :: L2 → ∃ L2', L2 = (p, q + 1) :: L2' := by
    intro L1 L2 hP_eq
    cases L2 with
    | nil =>
      exfalso
      have hl : P.getLast? = some (p, q) := by
        rw [hP_eq, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
      rw [hlast, Option.some.injEq] at hl
      rw [hl] at hv_x; dsimp at hv_x; omega
    | cons w L2' =>
      have hc_tail : ((p, q) :: w :: L2').IsChain (AdjG gplus) := by
        rw [hP_eq] at hchain; exact List.IsChain.right_of_append hchain
      have hadj : AdjG gplus (p, q) w := by cases hc_tail with | cons_cons h _ => exact h
      have hwD : w ∈ D := hmem w (by rw [hP_eq]; simp)
      have hwg := hcds.1 w hwD
      have hw_ne_anc : w ≠ anc := by
        intro hwa
        rw [hwa] at hP_eq
        cases L1 with
        | nil =>
          simp only [List.nil_append] at hP_eq
          rw [hP_eq] at hhead hnd
          simp only [List.head?_cons, Option.some.injEq] at hhead
          exact (List.nodup_cons.mp hnd).1 (hhead ▸ List.mem_cons_self)
        | cons a L1' =>
          rw [hP_eq] at hhead hnd
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          subst a
          exact (List.nodup_cons.mp hnd).1 (by simp)
      have hw_eq : w = (p, q + 1) := by
        rcases hadj with h1 | ⟨hg, ⟨hu1, hw1⟩ | ⟨hu1, hw1⟩⟩
        · unfold Adj1 at h1; unfold InGrid at hwg
          rcases w with ⟨wx, wy⟩; dsimp at h1 hwg
          by_cases heq1 : wx = p ∧ wy = q + 1
          · exact Prod.ext heq1.1 heq1.2
          · exfalso
            have hcases : (wx = p + 1 ∧ wy = q) ∨ (wx = p ∧ wy = q - 1) ∨
                (2 ≤ p ∧ wx = p - 1 ∧ wy = q) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp2, rfl, rfl⟩
            · exact hnot_p1q hwD
            · exact hnot_pq1 hwD
            · exact hw_ne_anc (by simp [anc, hp2])
        · exfalso; subst hg; obtain ⟨_, hq5, _⟩ := validPass_of_gplus hv
          injection hu1 with _ hq2; omega
        · exfalso; subst hg; injection hu1 with hp1 _
          exact hw_ne_anc (by rw [hw1]; simp [anc, hp1])
      exact ⟨L2', by rw [hw_eq]⟩
  -- Show (p, q + 1) in P:
  have hpq1_in_P : (p, q + 1) ∈ P := by
    have hexF : ∃ z ∈ P, z ∈ F := by
      by_contra hno
      push Not at hno
      have h2g : 2 ≤ p ∨ gplus = true := by
        by_contra hng
        have hp1 : p = 1 := by omega
        have hgf : gplus = false := by cases gplus <;> simp_all
        have hanc_pq : anc = (p, q) := by simp [anc, hp1, hgf]
        have hanc_inP : anc ∈ P := by
          cases P with
          | nil => contradiction
          | cons a _ => simp at hhead; subst a; exact List.mem_cons_self
        exact hno anc hanc_inP (by rw [hanc_pq, hF_eq]; simp)
      have hanc_ureg : anc = u_reg := by
        rw [hu_eq]; dsimp [anc]
        rcases h2g with hp2 | hg
        · simp [hp2]
        · split_ifs <;> simp_all
      have hw_avoid : IsWalkG gplus (D \ F) P u_reg v_tgt :=
        ⟨hne, hanc_ureg ▸ hhead, hlast, fun z hz => Finset.mem_sdiff.mpr ⟨hmem z hz, hno z hz⟩, hchain⟩
      exact hnot_avoid ⟨h2g, walkG_to_reachG hw_avoid⟩
    obtain ⟨z, hzP, hzF⟩ := hexF
    rw [hF_eq] at hzF
    rcases Finset.mem_insert.mp hzF with rfl | hz1
    · obtain ⟨L1, L2, hP_eq⟩ := List.mem_iff_append.mp hzP
      obtain ⟨L2', rfl⟩ := hpq_succ L1 L2 hP_eq
      rw [hP_eq]; simp
    · rw [Finset.mem_singleton.mp hz1] at hzP; exact hzP
  have hpq1_D : (p, q + 1) ∈ D := hmem _ hpq1_in_P
  have hq1N : q + 1 ≤ N := (hcds.1 _ hpq1_D).2.2.2
  -- Split P at (p, q + 1): P = M1 ++ (p, q + 1) :: M2
  obtain ⟨M1, M2, hP_split⟩ := List.mem_iff_append.mp hpq1_in_P
  cases M2 with
  | nil =>
    exfalso
    have hl : P.getLast? = some (p, q + 1) := by
      rw [hP_split, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
    rw [hlast, Option.some.injEq] at hl
    rw [hl] at hv_x; dsimp at hv_x; omega
  | cons wn M2' =>
    have hnd_sp := List.nodup_append.mp (hP_split ▸ hnd)
    have hpq1_not_suf : (p, q + 1) ∉ wn :: M2' := (List.nodup_cons.mp hnd_sp.2.1).1
    have hpq_not_suf : (p, q) ∉ wn :: M2' := by
      intro hpq_in
      obtain ⟨K1, K2, hK⟩ := List.mem_iff_append.mp hpq_in
      have hP_K : P = (M1 ++ (p, q + 1) :: K1) ++ (p, q) :: K2 := by
        rw [hP_split, show (p, q + 1) :: wn :: M2' = [(p, q + 1)] ++ (wn :: M2') by rfl, hK]
        simp [List.append_assoc]
      obtain ⟨K2', rfl⟩ := hpq_succ (M1 ++ (p, q + 1) :: K1) K2 hP_K
      apply hpq1_not_suf
      rw [hK]; simp
    have hsuf_DF : ∀ z ∈ wn :: M2', z ∈ D \ F := by
      intro z hz
      refine Finset.mem_sdiff.mpr ⟨hmem z (by rw [hP_split]; simp [hz]), ?_⟩
      rw [hF_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hpq_not_suf hz
      · exact hpq1_not_suf hz
    have hc_m2 : ((p, q + 1) :: wn :: M2').IsChain (AdjG gplus) := by
      rw [hP_split] at hchain; exact List.IsChain.right_of_append hchain
    have hadj_wn : AdjG gplus (p, q + 1) wn := by cases hc_m2 with | cons_cons h _ => exact h
    have hc_wn : (wn :: M2').IsChain (AdjG gplus) := by cases hc_m2 with | cons_cons _ hc => exact hc
    have hl_wn : (wn :: M2').getLast? = some v_tgt := by
      have heq_l : P.getLast? = (wn :: M2').getLast? := by
        rw [hP_split, show M1 ++ (p, q + 1) :: wn :: M2' = (M1 ++ [(p, q + 1)]) ++ (wn :: M2') by simp,
            List.getLast?_append_of_ne_nil _ (by simp)]
      rwa [← heq_l]
    have hreach_wn : ReachG gplus (D \ F) wn v_tgt :=
      walkG_to_reachG ⟨by simp, rfl, hl_wn, hsuf_DF, hc_wn⟩
    have hwn_DF : wn ∈ D \ F := hsuf_DF wn List.mem_cons_self
    have hwn_g := hcds.1 wn (Finset.sdiff_subset hwn_DF)
    have hadj1_wn : Adj1 (p, q + 1) wn := by
      rcases hadj_wn with h1 | ⟨hg, ⟨hu1, _⟩ | ⟨hu1, _⟩⟩
      · exact h1
      · subst hg; obtain ⟨_, hq5, _⟩ := validPass_of_gplus hv
        injection hu1; omega
      · subst hg; obtain ⟨_, hq5, _⟩ := validPass_of_gplus hv
        injection hu1; omega
    refine ⟨hq1N, hpq1_D, ?_⟩
    unfold Adj1 at hadj1_wn; unfold InGrid at hwn_g
    rcases wn with ⟨wx, wy⟩; dsimp at hadj1_wn hwn_g
    have hcases : (wx = p ∧ wy = q + 2) ∨ (wx = p + 1 ∧ wy = q + 1) ∨
        (wx = p ∧ wy = q) ∨ (2 ≤ p ∧ wx = p - 1 ∧ wy = q + 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp2, rfl, rfl⟩
    · exact Or.inl ⟨hwn_g.2.2.2, hwn_DF, hreach_wn⟩
    · exact Or.inr ⟨hwn_DF, hreach_wn⟩
    · exfalso; exact (Finset.mem_sdiff.mp hwn_DF).2 (by rw [hF_eq]; simp)
    · exfalso
      have hureg_DF : u_reg ∈ D \ F := by
        rw [hu_eq, if_pos hp2]
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (qreg_mem_prev_q hq hp2)).2, ?_⟩
        rw [hF_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
      have hadj_u : AdjG gplus u_reg (p - 1, q + 1) := by
        rw [hu_eq, if_pos hp2]; exact Or.inl (by unfold Adj1; dsimp; omega)
      exact hnot_avoid ⟨Or.inl hp2, ReachG.step hureg_DF hadj_u hreach_wn⟩

-- ============================================================================
-- Part 4: Cardinality Helpers and Modular Sub-Lemmas for step_L4
-- ============================================================================

lemma card2_le (a b : ℕ × ℕ) : ({a, b} : Finset (ℕ × ℕ)).card ≤ 2 :=
  le_trans (Finset.card_insert_le _ _) (by simp)

lemma card2_eq {a b : ℕ × ℕ} (h12 : a ≠ b) : ({a, b} : Finset (ℕ × ℕ)).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

lemma card3_le (a b c : ℕ × ℕ) : ({a, b, c} : Finset (ℕ × ℕ)).card ≤ 3 :=
  le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (card2_le b c) 1)

lemma card3_eq {a b c : ℕ × ℕ} (h12 : a ≠ b) (h13 : a ≠ c) (h23 : b ≠ c) :
    ({a, b, c} : Finset (ℕ × ℕ)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), card2_eq h23]

lemma card4_le (a b c d : ℕ × ℕ) : ({a, b, c, d} : Finset (ℕ × ℕ)).card ≤ 4 :=
  le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (card3_le b c d) 1)

lemma card4_eq {a b c d : ℕ × ℕ}
    (h12 : a ≠ b) (h13 : a ≠ c) (h14 : a ≠ d) (h23 : b ≠ c) (h24 : b ≠ d) (h34 : c ≠ d) :
    ({a, b, c, d} : Finset (ℕ × ℕ)).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]), card3_eq h23 h24 h34]

lemma ureg_props {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D F : Finset (ℕ × ℕ)} {u_reg : ℕ × ℕ}
    (hq : QReg M N gplus p' q p D)
    (hF_eq : F = {(p, q), (p, q + 1)})
    (hu_eq : u_reg = if 2 ≤ p then (p - 1, q) else (1, 2))
    (h2g : 2 ≤ p ∨ gplus = true) :
    u_reg ∈ RegZone M N p' q p ∩ D ∧
    u_reg ∈ D \ F ∧
    ReachG gplus (RegZone M N p' q p ∩ D) u_reg (p, q) := by
  have hv := hq.vp
  by_cases hp2 : 2 ≤ p
  · rw [hu_eq, if_pos hp2]
    have hRD := qreg_mem_prev_q hq hp2
    refine ⟨hRD, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hRD).2, ?_⟩, reach_prev_q_RD hq hp2⟩
    rw [hF_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  · have hp_lo : p' + 1 ≤ p := hv.2.2.1
    have hp1 : p = 1 := by omega
    have hg : gplus = true := by
      rcases h2g with h | h
      · omega
      · exact h
    subst hg; subst hp1
    obtain ⟨rfl, rfl, _⟩ := validPass_of_gplus hv
    rw [hu_eq, if_neg hp2]
    have hM4 : 4 ≤ M := hv.1
    have hRD : (1, 2) ∈ RegZone M N 0 5 1 ∩ D := Finset.mem_inter.mpr
      ⟨mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩,
       hq.q5 (by decide) 1 le_rfl (by omega)⟩
    refine ⟨hRD, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hRD).2, ?_⟩,
      reach_col_q3_RD hq (by decide) le_rfl (by omega)⟩
    rw [hF_eq]; simp

lemma forced_p1_q2_of_not_p2q1 {M N : ℕ} {gplus : Bool} {p q : ℕ} {D F : Finset (ℕ × ℕ)} {v_tgt : ℕ × ℕ}
    (hcds : CDSG M N gplus D) (hp1 : 1 ≤ p)
    (hnot_p1q : (p + 1, q) ∉ D) (hnot_p2q1 : (p + 2, q + 1) ∉ D)
    (hF_eq : F = {(p, q), (p, q + 1)})
    (hne : (p + 1, q + 1) ≠ v_tgt)
    (hr : ReachG gplus (D \ F) (p + 1, q + 1) v_tgt) :
    q + 2 ≤ N ∧ (p + 1, q + 2) ∈ D := by
  cases hr with
  | refl _ => exact absurd rfl hne
  | @step _ w _ _ hadj hrest =>
    have hw_DF : w ∈ D \ F := reachG_left_mem hrest
    have hw_D : w ∈ D := Finset.sdiff_subset hw_DF
    have hwg := hcds.1 w hw_D
    have hadj1 : Adj1 (p + 1, q + 1) w := by
      rcases hadj with h1 | ⟨_, ⟨hu1, _⟩ | ⟨hu1, _⟩⟩
      · exact h1
      · injection hu1; omega
      · injection hu1; omega
    unfold Adj1 at hadj1; unfold InGrid at hwg
    rcases w with ⟨wx, wy⟩; dsimp at hadj1 hwg
    have hcases : (wx = p + 1 ∧ wy = q + 2) ∨ (wx = p ∧ wy = q + 1) ∨
        (wx = p + 1 ∧ wy = q) ∨ (wx = p + 2 ∧ wy = q + 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hwg.2.2.2, hw_D⟩
    · exfalso; exact (Finset.mem_sdiff.mp hw_DF).2 (by rw [hF_eq]; simp)
    · exact absurd hw_D hnot_p1q
    · exact absurd hw_D hnot_p2q1

-- Pre-check swap 1: (p, q - 1) in D
lemma step_L4_swap_pq1 {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hpq1_D : (p, q - 1) ∈ D) :
    ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  let U : Finset (ℕ × ℕ) := {(p, q - 1)}
  let U' : Finset (ℕ × ℕ) := {(p + 1, q)}
  have hU_notR : ∀ z ∈ U, z ∉ RegZone M N p' q p := by
    intro z hz; rw [Finset.mem_singleton.mp hz]
    exact not_mem_RegZone_of_outside hp_lt hp_lo (by omega) (by omega) (by omega) (by omega) (by omega)
  have hRD_sub : RegZone M N p' q p ∩ D ⊆ (D \ U) ∪ U' := rd_sub_swap hU_notR
  have hpq_D' : (p, q) ∈ (D \ U) ∪ U' := hRD_sub (pq_mem_RD hq)
  have hp1q_D' : (p + 1, q) ∈ (D \ U) ∪ U' := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  refine ⟨(D \ U) ∪ U', step_L4_finish_swap hm hq hp_lt
    (Finset.singleton_subset_iff.mpr hpq1_D) (by simp [U, U']) hU_notR
    (fun z hz => by
      rw [Finset.mem_singleton.mp hz]
      exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (Finset.mem_singleton_self _)
    (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨by omega, by omega, by omega, hq_hi⟩)
    (fun z hz hcov => ?_)
    (fun v hv' => by
      rw [Finset.mem_singleton.mp hv']
      exact reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega)))
    (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
  · have hcases : z = (p, q - 1) ∨ z = (p, q) ∨ z = (p + 1, q - 1) ∨
        (2 ≤ p ∧ z = (p - 1, q - 1)) ∨ (3 ≤ q ∧ z = (p, q - 2)) := by
      rcases hcov with hzU | ⟨u, huU, hadj⟩
      · left; exact Finset.mem_singleton.mp hzU
      · rw [Finset.mem_singleton.mp huU] at hadj
        unfold Adj1 at hadj; unfold InGrid at hz
        rcases z with ⟨zx, zy⟩; dsimp at hadj hz; simp only [Prod.mk.injEq]; omega
    rcases hcases with rfl | rfl | rfl | ⟨hp2, rfl⟩ | ⟨_, rfl⟩
    · right; exact ⟨(p, q), hpq_D', by unfold Adj1; dsimp; omega⟩
    · left; exact hpq_D'
    · right; exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
    · by_cases hp_eq : p = p' + 1
      · have hp'2 : 2 ≤ p' := by have := qreg_p'_cases hv; omega
        left; rw [show p - 1 = p' by omega]
        exact hRD_sub (Finset.mem_inter.mpr
          ⟨mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl le_rfl⟩,
           qreg_mem_p'_q1 hq hp'2⟩)
      · right; exact ⟨(p - 1, q), hRD_sub (qreg_mem_prev_q hq hp2), by unfold Adj1; dsimp; omega⟩
    · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
      right; refine ⟨(p, q - 3), hRD_sub (Finset.mem_inter.mpr ⟨?_, hq.q5 hq5 p hp_lo (by omega)⟩),
        by unfold Adj1; dsimp; omega⟩
      exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩
  · rw [Finset.mem_singleton.mp hu] at hadj
    have hwg := hm.1.1 w (Finset.sdiff_subset hw)
    have hw_D' : w ∈ (D \ U) ∪ U' := Finset.mem_union_left _ hw
    unfold Adj1 at hadj; unfold InGrid at hwg
    rcases w with ⟨wx, wy⟩; dsimp at hadj hwg
    have hcases : (wx = p ∧ wy = q) ∨ (wx = p + 1 ∧ wy = q - 1) ∨
        (2 ≤ p ∧ wx = p - 1 ∧ wy = q - 1) ∨ (3 ≤ q ∧ wx = p ∧ wy = q - 2) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hp2, h1, h2⟩ | ⟨_, h1, h2⟩ <;> (subst wx; subst wy)
    · exact ReachG.refl hpq_D'
    · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hp1q_D' (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hpq_D'))
    · by_cases hp_eq : p = p' + 1
      · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
          (reachG_mono hRD_sub (reach_prev_q_RD hq hp2))
      · exact absurd (Finset.sdiff_subset hw) (hq.q2 (p - 1) (by omega) (by omega))
    · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
      exact absurd (Finset.sdiff_subset hw) (hq.q4 hq5 p hp_lo le_rfl)

-- Pre-check swap 2: 5 <= q and (p + 1, q - 2) in D
lemma step_L4_swap_p1q2 {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hq5 : 5 ≤ q) (hp1q2_D : (p + 1, q - 2) ∈ D) :
    ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  let U : Finset (ℕ × ℕ) := {(p + 1, q - 2)}
  let U' : Finset (ℕ × ℕ) := {(p + 1, q)}
  have hU_notR : ∀ z ∈ U, z ∉ RegZone M N p' q p := by
    intro z hz; rw [Finset.mem_singleton.mp hz]
    exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hRD_sub : RegZone M N p' q p ∩ D ⊆ (D \ U) ∪ U' := rd_sub_swap hU_notR
  have hpq_D' : (p, q) ∈ (D \ U) ∪ U' := hRD_sub (pq_mem_RD hq)
  have hp1q_D' : (p + 1, q) ∈ (D \ U) ∪ U' := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hc3_D' : ∀ x, p' + 1 ≤ x → x ≤ M → (x, q - 3) ∈ (D \ U) ∪ U' := by
    intro x hx1 hx2
    exact hRD_sub (Finset.mem_inter.mpr
      ⟨mem_RegZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩,
       hq.q5 hq5 x hx1 hx2⟩)
  refine ⟨(D \ U) ∪ U', step_L4_finish_swap hm hq hp_lt
    (Finset.singleton_subset_iff.mpr hp1q2_D) (by simp [U, U']) hU_notR
    (fun z hz => by
      rw [Finset.mem_singleton.mp hz]
      exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (Finset.mem_singleton_self _)
    (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨by omega, by omega, by omega, hq_hi⟩)
    (fun z hz hcov => ?_)
    (fun v hv' => by
      rw [Finset.mem_singleton.mp hv']
      exact reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega)))
    (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
  · have hcases : z = (p + 1, q - 2) ∨ z = (p + 1, q - 3) ∨ z = (p + 1, q - 1) ∨
        z = (p, q - 2) ∨ (p + 2 ≤ M ∧ z = (p + 2, q - 2)) := by
      rcases hcov with hzU | ⟨u, huU, hadj⟩
      · left; exact Finset.mem_singleton.mp hzU
      · rw [Finset.mem_singleton.mp huU] at hadj
        unfold Adj1 at hadj; unfold InGrid at hz
        rcases z with ⟨zx, zy⟩; dsimp at hadj hz; simp only [Prod.mk.injEq]; omega
    rcases hcases with rfl | rfl | rfl | rfl | ⟨hp2M, rfl⟩
    · right; exact ⟨(p + 1, q - 3), hc3_D' (p + 1) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
    · left; exact hc3_D' (p + 1) (by omega) (by omega)
    · right; exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
    · right; exact ⟨(p, q - 3), hc3_D' p hp_lo (by omega), by unfold Adj1; dsimp; omega⟩
    · right; exact ⟨(p + 2, q - 3), hc3_D' (p + 2) (by omega) hp2M, by unfold Adj1; dsimp; omega⟩
  · rw [Finset.mem_singleton.mp hu] at hadj
    have hwg := hm.1.1 w (Finset.sdiff_subset hw)
    have hw_D' : w ∈ (D \ U) ∪ U' := Finset.mem_union_left _ hw
    unfold Adj1 at hadj; unfold InGrid at hwg
    rcases w with ⟨wx, wy⟩; dsimp at hadj hwg
    have hcases : (wx = p + 1 ∧ wy = q - 3) ∨ (wx = p + 1 ∧ wy = q - 1) ∨
        (wx = p ∧ wy = q - 2) ∨ (p + 2 ≤ M ∧ wx = p + 2 ∧ wy = q - 2) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hp2M, h1, h2⟩ <;> (subst wx; subst wy)
    · exact reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) (by omega))
    · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hp1q_D' (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hpq_D'))
    · exact absurd (Finset.sdiff_subset hw) (hq.q4 hq5 p hp_lo le_rfl)
    · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
        (reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) hp2M))

-- Case (a): (p + 2, q) in D and avoiding F = {(p, q), (p, q + 1)}
lemma step_L4_case_a {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D F : Finset (ℕ × ℕ)} {u_reg : ℕ × ℕ}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hnot_pq1 : (p, q - 1) ∉ D) (hnot_p1q2 : 5 ≤ q → (p + 1, q - 2) ∉ D)
    (hF_eq : F = {(p, q), (p, q + 1)})
    (hu_eq : u_reg = if 2 ≤ p then (p - 1, q) else (1, 2))
    (hp2q_D : (p + 2, q) ∈ D)
    (h2g : 2 ≤ p ∨ gplus = true)
    (hreach_av : ReachG gplus (D \ F) u_reg (p + 2, q)) :
    ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
  let R := RegZone M N p' q p
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  obtain ⟨hu_RD, hu_DF, hr_u_pq⟩ := ureg_props hq hF_eq hu_eq h2g
  have hp2q_DF : (p + 2, q) ∈ D \ F := by
    refine Finset.mem_sdiff.mpr ⟨hp2q_D, ?_⟩
    rw [hF_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  obtain ⟨v_mob, b_v, f_v, hmob, hr_bv, hr_fv⟩ := mobile_on_qreg hm.1 hm.2.1 hq hp_lt
    hnot_pq1 hnot_p1q2 hF_eq hu_eq hu_DF hp2q_DF ⟨le_rfl, le_rfl⟩ hreach_av
  have hRD_er : R ∩ D ⊆ D.erase v_mob := fun z hz =>
    Finset.mem_erase.mpr ⟨fun h => hmob.2.1 (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩
  have hp2q_notR : (p + 2, q) ∉ R :=
    not_mem_RegZone_of_outside hp_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmid_notR : (p + 1, q) ∉ R :=
    not_mem_RegZone_of_outside hp_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hagree : ∀ z ∈ R, (z ∈ (D \ {v_mob}) ∪ {(p + 1, q)} ↔ z ∈ D) := by
    intro z hzR
    have h1 : z ≠ v_mob := fun h => hmob.2.1 (h ▸ hzR)
    have h2 : z ≠ (p + 1, q) := fun h => hmid_notR (h ▸ hzR)
    simp [Finset.mem_sdiff, Finset.mem_singleton, h1, h2]
  have hside' : SideFor M gplus ((D \ {v_mob}) ∪ {(p + 1, q)}) :=
    sideFor_of_regZone_agree hv hm.2.1 hagree
  have hpq_er : (p, q) ∈ D.erase v_mob := hRD_er (pq_mem_RD hq)
  have hp2q_er : (p + 2, q) ∈ D.erase v_mob := reachG_right_mem hr_fv
  have hmv := apply_MV_pair hm hmob ⟨by omega, by omega, by omega, hq_hi⟩ hmid_notR hside'
    hpq_er hp2q_er (reachG_trans hr_bv (reachG_mono hRD_er hr_u_pq)) hr_fv
    (by unfold Adj1; dsimp; omega) (by unfold Adj1; dsimp; omega)
  exact ⟨(D \ {v_mob}) ∪ {(p + 1, q)}, hmv.1, hmv.2.1,
    qreg_advance_of_mem hm.1.1 hq hp_lt hmv.1
      (Finset.mem_union_right _ (Finset.mem_singleton_self _)) hmv.2.2⟩

-- Case (b): (p + 2, q) in D and NOT avoiding F
lemma step_L4_case_b {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D F : Finset (ℕ × ℕ)} {u_reg : ℕ × ℕ}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hnot_p1q : (p + 1, q) ∉ D) (hnot_pq1 : (p, q - 1) ∉ D)
    (_hnot_p1q2 : 5 ≤ q → (p + 1, q - 2) ∉ D)
    (hp2_M : p + 2 ≤ M) (hnot_p1q1 : (p + 1, q - 1) ∉ D) (hp2q1_D : (p + 2, q - 1) ∈ D)
    (hF_eq : F = {(p, q), (p, q + 1)})
    (hu_eq : u_reg = if 2 ≤ p then (p - 1, q) else (1, 2))
    (hp2q_D : (p + 2, q) ∈ D)
    (hnot_avoid : ¬ ((2 ≤ p ∨ gplus = true) ∧ ReachG gplus (D \ F) u_reg (p + 2, q))) :
    ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  obtain ⟨hq1N, hpq1_D, hbr⟩ := forced_bridge_pq1 hm.1 hq hp_lt hnot_p1q hnot_pq1
    hF_eq hu_eq hp2q_D le_rfl hnot_avoid
  -- Helper for the 1-for-1 swap U = {(p, q + 1)}, U' = {(p + 1, q)}:
  have h_one_swap :
      (q + 2 ≤ N → ((p, q + 2) ∈ D \ {(p, q + 1)} ∨ (p + 1, q + 2) ∈ D \ {(p, q + 1)}) ∧
        ((p, q + 2) ∈ D \ {(p, q + 1)} →
          ReachG gplus ((D \ {(p, q + 1)}) ∪ {(p + 1, q)}) (p, q + 2) (p, q))) →
      ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
    intro hq2_cond
    have hU_notR : ∀ z ∈ ({(p, q + 1)} : Finset (ℕ × ℕ)), z ∉ RegZone M N p' q p := by
      intro z hz; rw [Finset.mem_singleton.mp hz]
      exact not_mem_RegZone_of_outside hp_lt hp_lo (by omega) (by omega) (by omega) (by omega) (by omega)
    have hRD_sub : RegZone M N p' q p ∩ D ⊆ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} := rd_sub_swap hU_notR
    have hpq_D' : (p, q) ∈ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} := hRD_sub (pq_mem_RD hq)
    have hp1q_D' : (p + 1, q) ∈ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} :=
      Finset.mem_union_right _ (Finset.mem_singleton_self _)
    refine ⟨(D \ {(p, q + 1)}) ∪ {(p + 1, q)}, step_L4_finish_swap hm hq hp_lt
      (Finset.singleton_subset_iff.mpr hpq1_D) (by simp) hU_notR
      (fun z hz => by
        rw [Finset.mem_singleton.mp hz]
        exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (Finset.mem_singleton_self _)
      (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨by omega, by omega, by omega, hq_hi⟩)
      (fun z hz hcov => ?_)
      (fun v hv' => by
        rw [Finset.mem_singleton.mp hv']
        exact reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega)))
      (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
    · have hcases : z = (p, q + 1) ∨ z = (p, q) ∨ z = (p + 1, q + 1) ∨
          (2 ≤ p ∧ z = (p - 1, q + 1)) ∨ (q + 2 ≤ N ∧ z = (p, q + 2)) := by
        rcases hcov with hzU | ⟨u, huU, hadj⟩
        · left; exact Finset.mem_singleton.mp hzU
        · rw [Finset.mem_singleton.mp huU] at hadj
          unfold Adj1 at hadj; unfold InGrid at hz
          rcases z with ⟨zx, zy⟩; dsimp at hadj hz; simp only [Prod.mk.injEq]; omega
      rcases hcases with rfl | rfl | rfl | ⟨hp2, rfl⟩ | ⟨hq2N, rfl⟩
      · right; exact ⟨(p, q), hpq_D', by unfold Adj1; dsimp; omega⟩
      · left; exact hpq_D'
      · right; exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
      · right; exact ⟨(p - 1, q), hRD_sub (qreg_mem_prev_q hq hp2), by unfold Adj1; dsimp; omega⟩
      · rcases (hq2_cond hq2N).1 with h1 | h2
        · left; exact Finset.mem_union_left _ h1
        · right; exact ⟨(p + 1, q + 2), Finset.mem_union_left _ h2, by unfold Adj1; dsimp; omega⟩
    · rw [Finset.mem_singleton.mp hu] at hadj
      have hwg := hm.1.1 w (Finset.sdiff_subset hw)
      have hw_D' : w ∈ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} := Finset.mem_union_left _ hw
      unfold Adj1 at hadj; unfold InGrid at hwg
      rcases w with ⟨wx, wy⟩; dsimp at hadj hwg
      have hcases : (wx = p ∧ wy = q) ∨ (wx = p + 1 ∧ wy = q + 1) ∨
          (2 ≤ p ∧ wx = p - 1 ∧ wy = q + 1) ∨ (q + 2 ≤ N ∧ wx = p ∧ wy = q + 2) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hp2, rfl, rfl⟩ | ⟨hq2N, rfl, rfl⟩
      · exact ReachG.refl hpq_D'
      · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
          (ReachG.step hp1q_D' (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hpq_D'))
      · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
          (reachG_mono hRD_sub (reach_prev_q_RD hq hp2))
      · exact (hq2_cond hq2N).2 hw
  -- Split on forced_bridge_pq1 outcome:
  rcases hbr with ⟨hq2N, hpq2_DF, hr_pq2⟩ | ⟨hp1q1_DF, hr_p1q1⟩
  · -- Subcase b1: (p, q + 2) reaches (p + 2, q) in D \ F
    apply h_one_swap; intro _
    have hpq2_s : (p, q + 2) ∈ D \ {(p, q + 1)} :=
      Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hpq2_DF, by simp⟩
    refine ⟨Or.inl hpq2_s, fun _ => ?_⟩
    have hDF_sub : D \ F ⊆ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} := by
      intro z hz; obtain ⟨hzD, hzF⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzD, ?_⟩)
      rw [hF_eq] at hzF; simp only [Finset.mem_insert, Finset.mem_singleton] at hzF ⊢
      exact fun h => hzF (Or.inr h)
    have hp2q_D' : (p + 2, q) ∈ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp2q_D, by simp⟩)
    have hp1q_D' : (p + 1, q) ∈ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} :=
      Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hpq_D' : (p, q) ∈ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq.q1 p hp_lo le_rfl, by simp⟩)
    exact reachG_trans (reachG_mono hDF_sub hr_pq2)
      (ReachG.step hp2q_D' (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hp1q_D' (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hpq_D')))
  · -- (p + 1, q + 1) in D \ F and reaches (p + 2, q) in D \ F
    have hp1q1_D : (p + 1, q + 1) ∈ D := Finset.sdiff_subset hp1q1_DF
    by_cases hp2q1_top : (p + 2, q + 1) ∈ D
    · by_cases hq2N : q + 2 ≤ N
      · by_cases hp3M : p + 3 ≤ M
        · -- Subcase b3: 3-for-3 swap!
          -- U = {(p, q+1), (p+2, q+1), (p+2, q-1)}, U' = {(p+1, q), (p+1, q+2), (p+3, q)}
          have hU_sub : ({(p, q + 1), (p + 2, q + 1), (p + 2, q - 1)} : Finset (ℕ × ℕ)) ⊆ D := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard : ({(p + 1, q), (p + 1, q + 2), (p + 3, q)} : Finset (ℕ × ℕ)).card ≤
              ({(p, q + 1), (p + 2, q + 1), (p + 2, q - 1)} : Finset (ℕ × ℕ)).card := by
            refine le_trans (card3_le _ _ _) ?_
            rw [card3_eq (by intro h; injection h; omega)
                         (by intro h; injection h; omega)
                         (by intro h; injection h; omega)]
          have hU_notR : ∀ z ∈ ({(p, q + 1), (p + 2, q + 1), (p + 2, q - 1)} : Finset (ℕ × ℕ)),
              z ∉ RegZone M N p' q p := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;>
              exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)
          have hU'_notR : ∀ z ∈ ({(p + 1, q), (p + 1, q + 2), (p + 3, q)} : Finset (ℕ × ℕ)),
              z ∉ RegZone M N p' q p := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;>
              exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)
          have hRD_sub : RegZone M N p' q p ∩ D ⊆
              (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1)}) ∪
              {(p + 1, q), (p + 1, q + 2), (p + 3, q)} := rd_sub_swap hU_notR
          have hpq_D' := hRD_sub (pq_mem_RD hq)
          have hp1q_D' : (p + 1, q) ∈ (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1)}) ∪
              {(p + 1, q), (p + 1, q + 2), (p + 3, q)} := Finset.mem_union_right _ (by simp)
          have hp1q2_D' : (p + 1, q + 2) ∈ (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1)}) ∪
              {(p + 1, q), (p + 1, q + 2), (p + 3, q)} := Finset.mem_union_right _ (by simp)
          have hp3q_D' : (p + 3, q) ∈ (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1)}) ∪
              {(p + 1, q), (p + 1, q + 2), (p + 3, q)} := Finset.mem_union_right _ (by simp)
          have hp1q1_D' : (p + 1, q + 1) ∈ (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1)}) ∪
              {(p + 1, q), (p + 1, q + 2), (p + 3, q)} :=
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp1q1_D, by
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
          have hp2q_D' : (p + 2, q) ∈ (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1)}) ∪
              {(p + 1, q), (p + 1, q + 2), (p + 3, q)} :=
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp2q_D, by
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
          have hr_p1q : ReachG gplus _ (p + 1, q) (p, q) :=
            reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega))
          have hr_p1q1_pq : ReachG gplus _ (p + 1, q + 1) (p, q) :=
            ReachG.step hp1q1_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q
          have hr_p1q2_pq : ReachG gplus _ (p + 1, q + 2) (p, q) :=
            ReachG.step hp1q2_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q1_pq
          have hr_p2q_pq : ReachG gplus _ (p + 2, q) (p, q) :=
            ReachG.step hp2q_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q
          have hr_p3q_pq : ReachG gplus _ (p + 3, q) (p, q) :=
            ReachG.step hp3q_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p2q_pq
          refine ⟨_, step_L4_finish_swap hm hq hp_lt hU_sub hcard hU_notR hU'_notR (by simp)
            (fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩)
            (fun z hz hcov => ?_)
            (fun v hv' => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
              rcases hv' with rfl | rfl | rfl
              · exact hr_p1q
              · exact hr_p1q2_pq
              · exact hr_p3q_pq)
            (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
          · rcases hcov with hzU | ⟨u, huU, hadj⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
              rcases hzU with rfl | rfl | rfl
              · right; exact ⟨(p, q), hpq_D', by unfold Adj1; dsimp; omega⟩
              · right; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
              · right; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
            · unfold InGrid at hz; unfold Adj1 at hadj
              rcases z with ⟨zx, zy⟩; dsimp at hz hadj
              simp only [Finset.mem_insert, Finset.mem_singleton] at huU
              rcases huU with rfl | rfl | rfl
              · dsimp at hadj
                have hc : (zx = p ∧ zy = q) ∨ (zx = p + 1 ∧ zy = q + 1) ∨
                    (2 ≤ p ∧ zx = p - 1 ∧ zy = q + 1) ∨ (zx = p ∧ zy = q + 2) := by omega
                rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hp2, h1, h2⟩ | ⟨h1, h2⟩ <;> (subst zx; subst zy)
                · left; exact hpq_D'
                · left; exact hp1q1_D'
                · right; exact ⟨(p - 1, q), hRD_sub (qreg_mem_prev_q hq hp2), by unfold Adj1; dsimp; omega⟩
                · right; exact ⟨(p + 1, q + 2), hp1q2_D', by unfold Adj1; dsimp; omega⟩
              · dsimp at hadj
                have hc : (zx = p + 2 ∧ zy = q) ∨ (zx = p + 1 ∧ zy = q + 1) ∨
                    (zx = p + 2 ∧ zy = q + 2) ∨ (zx = p + 3 ∧ zy = q + 1) := by omega
                rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · left; exact hp2q_D'
                · left; exact hp1q1_D'
                · right; exact ⟨(p + 1, q + 2), hp1q2_D', by unfold Adj1; dsimp; omega⟩
                · right; exact ⟨(p + 3, q), hp3q_D', by unfold Adj1; dsimp; omega⟩
              · dsimp at hadj
                have hc : (zx = p + 2 ∧ zy = q) ∨ (zx = p + 1 ∧ zy = q - 1) ∨
                    (zx = p + 3 ∧ zy = q - 1) ∨ (3 ≤ q ∧ zx = p + 2 ∧ zy = q - 2) := by omega
                rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
                · left; exact hp2q_D'
                · right; exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
                · right; exact ⟨(p + 3, q), hp3q_D', by unfold Adj1; dsimp; omega⟩
                · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
                  right; refine ⟨(p + 2, q - 3), hRD_sub (Finset.mem_inter.mpr ⟨?_, hq.q5 hq5 (p + 2) (by omega) hp2_M⟩),
                    by unfold Adj1; dsimp; omega⟩
                  exact mem_RegZone.mpr ⟨⟨by omega, hp2_M, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩
          · have hwg := hm.1.1 w (Finset.sdiff_subset hw)
            have hw_D' : w ∈ (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1)}) ∪
                {(p + 1, q), (p + 1, q + 2), (p + 3, q)} := Finset.mem_union_left _ hw
            unfold InGrid at hwg; unfold Adj1 at hadj
            rcases w with ⟨wx, wy⟩; dsimp at hwg hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · dsimp at hadj
              have hc : (wx = p ∧ wy = q) ∨ (wx = p + 1 ∧ wy = q + 1) ∨
                  (2 ≤ p ∧ wx = p - 1 ∧ wy = q + 1) ∨ (wx = p ∧ wy = q + 2) := by omega
              rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hp2, h1, h2⟩ | ⟨h1, h2⟩ <;> (subst wx; subst wy)
              · exact ReachG.refl hpq_D'
              · exact hr_p1q1_pq
              · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
                  (reachG_mono hRD_sub (reach_prev_q_RD hq hp2))
              · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q2_pq
            · dsimp at hadj
              have hc : (wx = p + 2 ∧ wy = q) ∨ (wx = p + 1 ∧ wy = q + 1) ∨
                  (wx = p + 2 ∧ wy = q + 2) ∨ (wx = p + 3 ∧ wy = q + 1) := by omega
              rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hr_p2q_pq
              · exact hr_p1q1_pq
              · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q2_pq
              · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p3q_pq
            · dsimp at hadj
              have hc : (wx = p + 2 ∧ wy = q) ∨ (wx = p + 1 ∧ wy = q - 1) ∨
                  (wx = p + 3 ∧ wy = q - 1) ∨ (3 ≤ q ∧ wx = p + 2 ∧ wy = q - 2) := by omega
              rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
              · exact hr_p2q_pq
              · exact absurd (Finset.sdiff_subset hw) hnot_p1q1
              · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p3q_pq
              · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
                exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
                  (reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) hp2_M))
        · -- Subcase b2: p + 2 = M, 2-for-2 swap!
          -- U = {(p, q + 1), (p + 2, q + 1)}, U' = {(p + 1, q), (p + 1, q + 2)}
          have hp2_eq_M : p + 2 = M := by omega
          have hU_sub : ({(p, q + 1), (p + 2, q + 1)} : Finset (ℕ × ℕ)) ⊆ D := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hcard : ({(p + 1, q), (p + 1, q + 2)} : Finset (ℕ × ℕ)).card ≤
              ({(p, q + 1), (p + 2, q + 1)} : Finset (ℕ × ℕ)).card := by
            refine le_trans (card2_le _ _) ?_
            rw [card2_eq (by intro h; injection h; omega)]
          have hU_notR : ∀ z ∈ ({(p, q + 1), (p + 2, q + 1)} : Finset (ℕ × ℕ)),
              z ∉ RegZone M N p' q p := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;>
              exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)
          have hU'_notR : ∀ z ∈ ({(p + 1, q), (p + 1, q + 2)} : Finset (ℕ × ℕ)),
              z ∉ RegZone M N p' q p := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;>
              exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)
          have hRD_sub : RegZone M N p' q p ∩ D ⊆
              (D \ {(p, q + 1), (p + 2, q + 1)}) ∪ {(p + 1, q), (p + 1, q + 2)} := rd_sub_swap hU_notR
          have hpq_D' := hRD_sub (pq_mem_RD hq)
          have hp1q_D' : (p + 1, q) ∈ (D \ {(p, q + 1), (p + 2, q + 1)}) ∪
              {(p + 1, q), (p + 1, q + 2)} := Finset.mem_union_right _ (by simp)
          have hp1q2_D' : (p + 1, q + 2) ∈ (D \ {(p, q + 1), (p + 2, q + 1)}) ∪
              {(p + 1, q), (p + 1, q + 2)} := Finset.mem_union_right _ (by simp)
          have hp1q1_D' : (p + 1, q + 1) ∈ (D \ {(p, q + 1), (p + 2, q + 1)}) ∪
              {(p + 1, q), (p + 1, q + 2)} :=
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp1q1_D, by
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
          have hp2q_D' : (p + 2, q) ∈ (D \ {(p, q + 1), (p + 2, q + 1)}) ∪
              {(p + 1, q), (p + 1, q + 2)} :=
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp2q_D, by
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
          have hr_p1q : ReachG gplus _ (p + 1, q) (p, q) :=
            reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega))
          have hr_p1q1_pq : ReachG gplus _ (p + 1, q + 1) (p, q) :=
            ReachG.step hp1q1_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q
          have hr_p1q2_pq : ReachG gplus _ (p + 1, q + 2) (p, q) :=
            ReachG.step hp1q2_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q1_pq
          have hr_p2q_pq : ReachG gplus _ (p + 2, q) (p, q) :=
            ReachG.step hp2q_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q
          refine ⟨_, step_L4_finish_swap hm hq hp_lt hU_sub hcard hU_notR hU'_notR (by simp)
            (fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩)
            (fun z hz hcov => ?_)
            (fun v hv' => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
              rcases hv' with rfl | rfl
              · exact hr_p1q
              · exact hr_p1q2_pq)
            (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
          · rcases hcov with hzU | ⟨u, huU, hadj⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
              rcases hzU with rfl | rfl
              · right; exact ⟨(p, q), hpq_D', by unfold Adj1; dsimp; omega⟩
              · right; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
            · unfold InGrid at hz; unfold Adj1 at hadj
              rcases z with ⟨zx, zy⟩; dsimp at hz hadj
              simp only [Finset.mem_insert, Finset.mem_singleton] at huU
              rcases huU with rfl | rfl
              · dsimp at hadj
                have hc : (zx = p ∧ zy = q) ∨ (zx = p + 1 ∧ zy = q + 1) ∨
                    (2 ≤ p ∧ zx = p - 1 ∧ zy = q + 1) ∨ (zx = p ∧ zy = q + 2) := by omega
                rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hp2, h1, h2⟩ | ⟨h1, h2⟩ <;> (subst zx; subst zy)
                · left; exact hpq_D'
                · left; exact hp1q1_D'
                · right; exact ⟨(p - 1, q), hRD_sub (qreg_mem_prev_q hq hp2), by unfold Adj1; dsimp; omega⟩
                · right; exact ⟨(p + 1, q + 2), hp1q2_D', by unfold Adj1; dsimp; omega⟩
              · dsimp at hadj
                have hc : (zx = p + 2 ∧ zy = q) ∨ (zx = p + 1 ∧ zy = q + 1) ∨
                    (zx = p + 2 ∧ zy = q + 2) := by omega
                rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · left; exact hp2q_D'
                · left; exact hp1q1_D'
                · right; exact ⟨(p + 1, q + 2), hp1q2_D', by unfold Adj1; dsimp; omega⟩
          · have hwg := hm.1.1 w (Finset.sdiff_subset hw)
            have hw_D' : w ∈ (D \ {(p, q + 1), (p + 2, q + 1)}) ∪
                {(p + 1, q), (p + 1, q + 2)} := Finset.mem_union_left _ hw
            unfold InGrid at hwg; unfold Adj1 at hadj
            rcases w with ⟨wx, wy⟩; dsimp at hwg hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · dsimp at hadj
              have hc : (wx = p ∧ wy = q) ∨ (wx = p + 1 ∧ wy = q + 1) ∨
                  (2 ≤ p ∧ wx = p - 1 ∧ wy = q + 1) ∨ (wx = p ∧ wy = q + 2) := by omega
              rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hp2, h1, h2⟩ | ⟨h1, h2⟩ <;> (subst wx; subst wy)
              · exact ReachG.refl hpq_D'
              · exact hr_p1q1_pq
              · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
                  (reachG_mono hRD_sub (reach_prev_q_RD hq hp2))
              · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q2_pq
            · dsimp at hadj
              have hc : (wx = p + 2 ∧ wy = q) ∨ (wx = p + 1 ∧ wy = q + 1) ∨
                  (wx = p + 2 ∧ wy = q + 2) := by omega
              rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hr_p2q_pq
              · exact hr_p1q1_pq
              · exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q2_pq
      · -- q + 1 = N: 1-for-1 swap works vacuously for q + 2 <= N!
        apply h_one_swap; intro hq2N'; omega
    · -- (p + 2, q + 1) not in D: forced_p1_q2_of_not_p2q1 gives (p + 1, q + 2) in D!
      obtain ⟨_, hp1q2_D⟩ := forced_p1_q2_of_not_p2q1 hm.1 (by omega) hnot_p1q hp2q1_top hF_eq
        (by intro h; injection h; omega) hr_p1q1
      apply h_one_swap; intro _
      have hp1q2_s : (p + 1, q + 2) ∈ D \ {(p, q + 1)} :=
        Finset.mem_sdiff.mpr ⟨hp1q2_D, by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega⟩
      refine ⟨Or.inr hp1q2_s, fun hpq2_s => ?_⟩
      have hp1q1_D' : (p + 1, q + 1) ∈ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp1q1_D, by
          simp only [Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
      have hp1q_D' : (p + 1, q) ∈ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} :=
        Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hpq_D' : (p, q) ∈ (D \ {(p, q + 1)}) ∪ {(p + 1, q)} :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq.q1 p hp_lo le_rfl, by simp⟩)
      exact ReachG.step (Finset.mem_union_left _ hpq2_s) (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step (Finset.mem_union_left _ hp1q2_s) (Or.inl (by unfold Adj1; dsimp; omega))
          (ReachG.step hp1q1_D' (Or.inl (by unfold Adj1; dsimp; omega))
            (ReachG.step hp1q_D' (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hpq_D'))))

-- Case (c0): (p + 2, q) not in D, and either ¬(5 <= q ∧ (p + 2, q - 2) ∈ D) or p + 2 = M
lemma step_L4_case_c_short {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hp2_M : p + 2 ≤ M) (hnot_p1q1 : (p + 1, q - 1) ∉ D) (hp2q1_D : (p + 2, q - 1) ∈ D)
    (hnot_p2q : (p + 2, q) ∉ D)
    (hshort : ¬ (5 ≤ q ∧ (p + 2, q - 2) ∈ D) ∨ p + 2 = M) :
    ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  have hpq_D : (p, q) ∈ D := hq.q1 p hp_lo le_rfl
  have hU_notR : ∀ z ∈ ({(p + 2, q - 1)} : Finset (ℕ × ℕ)), z ∉ RegZone M N p' q p := by
    intro z hz; rw [Finset.mem_singleton.mp hz]
    exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hRD_sub : RegZone M N p' q p ∩ D ⊆ (D \ {(p + 2, q - 1)}) ∪ {(p + 1, q)} := rd_sub_swap hU_notR
  have hpq_D' := hRD_sub (pq_mem_RD hq)
  have hp1q_D' : (p + 1, q) ∈ (D \ {(p + 2, q - 1)}) ∪ {(p + 1, q)} :=
    Finset.mem_union_right _ (Finset.mem_singleton_self _)
  -- Split on whether 5 <= q ∧ (p + 2, q - 2) ∈ D:
  by_cases hp2q2 : 5 ≤ q ∧ (p + 2, q - 2) ∈ D
  · -- Then p + 2 = M!
    have hp2_eq_M : p + 2 = M := by
      rcases hshort with h | h
      · exact absurd hp2q2 h
      · exact h
    obtain ⟨hq5, hp2q2_D⟩ := hp2q2
    have hp2q2_D' : (p + 2, q - 2) ∈ (D \ {(p + 2, q - 1)}) ∪ {(p + 1, q)} :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp2q2_D, by
        simp only [Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
    refine ⟨_, step_L4_finish_swap hm hq hp_lt (Finset.singleton_subset_iff.mpr hp2q1_D)
      (by simp) hU_notR
      (fun z hz => by
        rw [Finset.mem_singleton.mp hz]
        exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (Finset.mem_singleton_self _)
      (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨by omega, by omega, by omega, hq_hi⟩)
      (fun z hz hcov => ?_)
      (fun v hv' => by
        rw [Finset.mem_singleton.mp hv']
        exact reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega)))
      (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
    · rcases hcov with hzU | ⟨u, huU, hadj⟩
      · rw [Finset.mem_singleton.mp hzU]
        right; exact ⟨(p + 2, q - 2), hp2q2_D', by unfold Adj1; dsimp; omega⟩
      · rw [Finset.mem_singleton.mp huU] at hadj
        unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · omega
        · right; rw [show zx = p + 1 by omega, ← h2]
          exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
        · right; rw [← h1, show zy = q by omega]
          exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
        · left; rw [← h1, show zy = q - 2 by omega]; exact hp2q2_D'
    · rw [Finset.mem_singleton.mp hu] at hadj
      have hwg := hm.1.1 w (Finset.sdiff_subset hw)
      have hwD := Finset.sdiff_subset hw
      have hw_D' : w ∈ (D \ {(p + 2, q - 1)}) ∪ {(p + 1, q)} := Finset.mem_union_left _ hw
      unfold InGrid at hwg; rcases w with ⟨wx, wy⟩; dsimp at hwg
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD hnot_p1q1
      · omega
      · rw [h1, show wy = q - 2 by omega] at hw_D' ⊢
        exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
          (reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) hp2_M))
      · rw [h1, show wy = q by omega] at hwD; exact absurd hwD hnot_p2q
  · -- ¬(5 <= q ∧ (p + 2, q - 2) ∈ D): (p + 2, q - 1) is a leaf in D whose unique neighbor is (p + 3, q - 1)!
    obtain ⟨W, hwW⟩ := reachG_to_walkG (hm.1.2.2.2 (p + 2, q - 1) hp2q1_D (p, q) hpq_D)
    have hleaf_ex : p + 3 ≤ M ∧ (p + 3, q - 1) ∈ D := by
      cases W with
      | nil => exact absurd rfl hwW.1
      | cons a t =>
        have ha : a = (p + 2, q - 1) := by simpa using hwW.2.1
        subst ha
        cases t with
        | nil =>
          have heq : (p + 2, q - 1) = (p, q) := by simpa using hwW.2.2.1
          injection heq; omega
        | cons w1 _ =>
          have hadj : AdjG gplus (p + 2, q - 1) w1 := by cases hwW.2.2.2.2 with | cons_cons h _ => exact h
          have hw1D : w1 ∈ D := hwW.2.2.2.1 w1 (by simp)
          have hw1g := hm.1.1 w1 hw1D
          have hadj1 : Adj1 (p + 2, q - 1) w1 := by
            rcases hadj with h1 | ⟨_, ⟨hu1, _⟩ | ⟨hu1, _⟩⟩
            · exact h1
            · injection hu1; omega
            · injection hu1; omega
          unfold InGrid at hw1g; rcases w1 with ⟨wx, wy⟩; dsimp at hw1g
          rcases hadj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · rw [← h1, ← h2] at hw1D; exact ⟨by omega, hw1D⟩
          · rw [show wx = p + 1 by omega, ← h2] at hw1D; exact absurd hw1D hnot_p1q1
          · rw [← h1, show wy = q by omega] at hw1D; exact absurd hw1D hnot_p2q
          · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
            rw [← h1, show wy = q - 2 by omega] at hw1D
            exact absurd ⟨hq5, hw1D⟩ hp2q2
    obtain ⟨hp3M, hp3q1_D⟩ := hleaf_ex
    have hp3q1_er : (p + 3, q - 1) ∈ D.erase (p + 2, q - 1) :=
      Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hp3q1_D⟩
    have hpq_er : (p, q) ∈ D.erase (p + 2, q - 1) :=
      Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hpq_D⟩
    have hr_leaf : ReachG gplus (D.erase (p + 2, q - 1)) (p + 3, q - 1) (p, q) := by
      refine reachG_erase_leaf hm.1.2.2 hp2q1_D hp3q1_er hpq_er (fun z hzD hadj => ?_)
      have hzg := hm.1.1 z hzD
      have hadj1 : Adj1 (p + 2, q - 1) z := by
        rcases hadj with h1 | ⟨_, ⟨hu1, _⟩ | ⟨hu1, _⟩⟩
        · exact h1
        · injection hu1; omega
        · injection hu1; omega
      unfold InGrid at hzg; rcases z with ⟨zx, zy⟩; dsimp at hzg
      rcases hadj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · exact Prod.ext h1.symm h2.symm
      · rw [show zx = p + 1 by omega, ← h2] at hzD; exact absurd hzD hnot_p1q1
      · rw [← h1, show zy = q by omega] at hzD; exact absurd hzD hnot_p2q
      · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
        rw [← h1, show zy = q - 2 by omega] at hzD
        exact absurd ⟨hq5, hzD⟩ hp2q2
    have her_sub : D.erase (p + 2, q - 1) ⊆ (D \ {(p + 2, q - 1)}) ∪ {(p + 1, q)} := by
      intro z hz; rw [← Finset.sdiff_singleton_eq_erase] at hz; exact Finset.mem_union_left _ hz
    have hp3q1_D' : (p + 3, q - 1) ∈ (D \ {(p + 2, q - 1)}) ∪ {(p + 1, q)} := her_sub hp3q1_er
    refine ⟨_, step_L4_finish_swap hm hq hp_lt (Finset.singleton_subset_iff.mpr hp2q1_D)
      (by simp) hU_notR
      (fun z hz => by
        rw [Finset.mem_singleton.mp hz]
        exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (Finset.mem_singleton_self _)
      (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨by omega, by omega, by omega, hq_hi⟩)
      (fun z hz hcov => ?_)
      (fun v hv' => by
        rw [Finset.mem_singleton.mp hv']
        exact reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega)))
      (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
    · rcases hcov with hzU | ⟨u, huU, hadj⟩
      · rw [Finset.mem_singleton.mp hzU]
        right; exact ⟨(p + 3, q - 1), hp3q1_D', by unfold Adj1; dsimp; omega⟩
      · rw [Finset.mem_singleton.mp huU] at hadj
        unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · left; rw [← h1, ← h2]; exact hp3q1_D'
        · right; rw [show zx = p + 1 by omega, ← h2]
          exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
        · right; rw [← h1, show zy = q by omega]
          exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
        · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
          right; rw [← h1, show zy = q - 2 by omega]
          refine ⟨(p + 2, q - 3), hRD_sub (Finset.mem_inter.mpr ⟨?_, hq.q5 hq5 (p + 2) (by omega) hp2_M⟩),
            by unfold Adj1; dsimp; omega⟩
          exact mem_RegZone.mpr ⟨⟨by omega, hp2_M, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩
    · rw [Finset.mem_singleton.mp hu] at hadj
      have hwg := hm.1.1 w (Finset.sdiff_subset hw)
      have hwD := Finset.sdiff_subset hw
      unfold InGrid at hwg; rcases w with ⟨wx, wy⟩; dsimp at hwg
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD hnot_p1q1
      · rw [show wx = p + 3 by omega, h2]
        exact reachG_mono her_sub hr_leaf
      · have hq5 : 5 ≤ q := by have := qreg_q_cases hv; omega
        rw [h1, show wy = q - 2 by omega] at hwD; exact absurd ⟨hq5, hwD⟩ hp2q2
      · rw [h1, show wy = q by omega] at hwD; exact absurd hwD hnot_p2q

-- Case (c1) & (c2): p + 3 <= M, 5 <= q, (p + 2, q - 2) in D, and local dominator for (p + 3, q - 1)
lemma step_L4_case_c12 {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hnot_p1q2 : 5 ≤ q → (p + 1, q - 2) ∉ D)
    (hnot_p1q1 : (p + 1, q - 1) ∉ D) (hp2q1_D : (p + 2, q - 1) ∈ D)
    (hnot_p2q : (p + 2, q) ∉ D)
    (hp3M : p + 3 ≤ M) (hq5 : 5 ≤ q) (hp2q2_D : (p + 2, q - 2) ∈ D)
    (hc12 : (p + 3, q - 1) ∈ D ∨
      ((p + 3, q) ∈ D ∨ (p + 3, q - 2) ∈ D ∨ (p + 4 ≤ M ∧ (p + 4, q - 1) ∈ D))) :
    ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  have hU_sub : ({(p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)) ⊆ D := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hU_notR : ∀ z ∈ ({(p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)),
      z ∉ RegZone M N p' q p := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;>
      exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
  by_cases hp3q1 : (p + 3, q - 1) ∈ D
  · -- Subcase c1: U' = {(p + 1, q), (p + 3, q - 2)}
    have hcard : ({(p + 1, q), (p + 3, q - 2)} : Finset (ℕ × ℕ)).card ≤
        ({(p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)).card := by
      refine le_trans (card2_le _ _) ?_
      rw [card2_eq (by intro h; injection h; omega)]
    have hU'_notR : ∀ z ∈ ({(p + 1, q), (p + 3, q - 2)} : Finset (ℕ × ℕ)),
        z ∉ RegZone M N p' q p := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;>
        exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
    have hRD_sub : RegZone M N p' q p ∩ D ⊆
        (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 3, q - 2)} := rd_sub_swap hU_notR
    have hpq_D' := hRD_sub (pq_mem_RD hq)
    have hp1q_D' : (p + 1, q) ∈ (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 3, q - 2)} := Finset.mem_union_right _ (by simp)
    have hp3q2_D' : (p + 3, q - 2) ∈ (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 3, q - 2)} := Finset.mem_union_right _ (by simp)
    have hp3q1_D' : (p + 3, q - 1) ∈ (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 3, q - 2)} :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp3q1, by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
    have hc3_D' : ∀ x, p' + 1 ≤ x → x ≤ M → (x, q - 3) ∈
        (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 3, q - 2)} := by
      intro x hx1 hx2
      exact hRD_sub (Finset.mem_inter.mpr
        ⟨mem_RegZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩,
         hq.q5 hq5 x hx1 hx2⟩)
    have hr_p3q2 : ReachG gplus _ (p + 3, q - 2) (p, q) :=
      ReachG.step hp3q2_D' (Or.inl (by unfold Adj1; dsimp; omega))
        (reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) hp3M))
    refine ⟨_, step_L4_finish_swap hm hq hp_lt hU_sub hcard hU_notR hU'_notR (by simp)
      (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩)
      (fun z hz hcov => ?_)
      (fun v hv' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl
        · exact reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega))
        · exact hr_p3q2)
      (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
    · rcases hcov with hzU | ⟨u, huU, hadj⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
        rcases hzU with rfl | rfl
        · right; exact ⟨(p + 3, q - 1), hp3q1_D', by unfold Adj1; dsimp; omega⟩
        · right; exact ⟨(p + 2, q - 3), hc3_D' (p + 2) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
      · unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at huU
        rcases huU with rfl | rfl
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · left; rw [← h1, ← h2]; exact hp3q1_D'
          · right; rw [show zx = p + 1 by omega, ← h2]
            exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
          · right; rw [← h1, show zy = q by omega]
            exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
          · right; rw [← h1, show zy = q - 2 by omega]
            exact ⟨(p + 3, q - 2), hp3q2_D', by unfold Adj1; dsimp; omega⟩
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · left; rw [← h1, ← h2]; exact hp3q2_D'
          · right; rw [show zx = p + 1 by omega, ← h2]
            exact ⟨(p + 1, q - 3), hc3_D' (p + 1) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
          · right; rw [← h1, show zy = q - 1 by omega]
            exact ⟨(p + 3, q - 1), hp3q1_D', by unfold Adj1; dsimp; omega⟩
          · left; rw [← h1, show zy = q - 3 by omega]
            exact hc3_D' (p + 2) (by omega) (by omega)
    · have hwD := Finset.sdiff_subset hw
      have hw_notU := (Finset.mem_sdiff.mp hw).2
      have hw_D' : w ∈ (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 3, q - 2)} :=
        Finset.mem_union_left _ hw
      rcases w with ⟨wx, wy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD hnot_p1q1
        · rw [show wx = p + 3 by omega, h2] at hw_D' ⊢
          exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p3q2
        · exfalso; apply hw_notU; simp [show wx = p + 2 by omega, show wy = q - 2 by omega]
        · rw [h1, show wy = q by omega] at hwD; exact absurd hwD hnot_p2q
      · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD (hnot_p1q2 hq5)
        · rw [show wx = p + 3 by omega, h2]; exact hr_p3q2
        · rw [h1, show wy = q - 3 by omega]
          exact reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) (by omega))
        · exfalso; apply hw_notU; simp [h1, show wy = q - 1 by omega]
  · -- Subcase c2: U' = {(p + 1, q), (p + 2, q)}
    have hdom_p3 : (p + 3, q) ∈ D ∨ (p + 3, q - 2) ∈ D ∨ (p + 4 ≤ M ∧ (p + 4, q - 1) ∈ D) := by
      rcases hc12 with h | h
      · exact absurd h hp3q1
      · exact h
    have hcard : ({(p + 1, q), (p + 2, q)} : Finset (ℕ × ℕ)).card ≤
        ({(p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)).card := by
      refine le_trans (card2_le _ _) ?_
      rw [card2_eq (by intro h; injection h; omega)]
    have hU'_notR : ∀ z ∈ ({(p + 1, q), (p + 2, q)} : Finset (ℕ × ℕ)),
        z ∉ RegZone M N p' q p := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;>
        exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
    have hRD_sub : RegZone M N p' q p ∩ D ⊆
        (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q)} := rd_sub_swap hU_notR
    have hpq_D' := hRD_sub (pq_mem_RD hq)
    have hp1q_D' : (p + 1, q) ∈ (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q)} := Finset.mem_union_right _ (by simp)
    have hp2q_D' : (p + 2, q) ∈ (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q)} := Finset.mem_union_right _ (by simp)
    have hc3_D' : ∀ x, p' + 1 ≤ x → x ≤ M → (x, q - 3) ∈
        (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q)} := by
      intro x hx1 hx2
      exact hRD_sub (Finset.mem_inter.mpr
        ⟨mem_RegZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩,
         hq.q5 hq5 x hx1 hx2⟩)
    have hr_p1q : ReachG gplus _ (p + 1, q) (p, q) :=
      reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega))
    have hr_p2q : ReachG gplus _ (p + 2, q) (p, q) :=
      ReachG.step hp2q_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q
    refine ⟨_, step_L4_finish_swap hm hq hp_lt hU_sub hcard hU_notR hU'_notR (by simp)
      (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩)
      (fun z hz hcov => ?_)
      (fun v hv' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl
        · exact hr_p1q
        · exact hr_p2q)
      (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
    · rcases hcov with hzU | ⟨u, huU, hadj⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
        rcases hzU with rfl | rfl
        · right; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
        · right; exact ⟨(p + 2, q - 3), hc3_D' (p + 2) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
      · unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at huU
        rcases huU with rfl | rfl
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · -- (p + 3, q - 1) dominated by one of (p + 3, q), (p + 3, q - 2), (p + 4, q - 1)!
            rw [← h1, ← h2]
            rcases hdom_p3 with hd1 | hd2 | ⟨_, hd3⟩
            · right; refine ⟨(p + 3, q), Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd1, ?_⟩),
                by unfold Adj1; dsimp; omega⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
            · right; refine ⟨(p + 3, q - 2), Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd2, ?_⟩),
                by unfold Adj1; dsimp; omega⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
            · right; refine ⟨(p + 4, q - 1), Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd3, ?_⟩),
                by unfold Adj1; dsimp; omega⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
          · right; rw [show zx = p + 1 by omega, ← h2]
            exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
          · left; rw [← h1, show zy = q by omega]; exact hp2q_D'
          · right; rw [← h1, show zy = q - 2 by omega]
            exact ⟨(p + 2, q - 3), hc3_D' (p + 2) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · right; rw [← h1, ← h2]
            exact ⟨(p + 3, q - 3), hc3_D' (p + 3) (by omega) hp3M, by unfold Adj1; dsimp; omega⟩
          · right; rw [show zx = p + 1 by omega, ← h2]
            exact ⟨(p + 1, q - 3), hc3_D' (p + 1) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
          · right; rw [← h1, show zy = q - 1 by omega]
            exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
          · left; rw [← h1, show zy = q - 3 by omega]
            exact hc3_D' (p + 2) (by omega) (by omega)
    · have hwD := Finset.sdiff_subset hw
      have hw_notU := (Finset.mem_sdiff.mp hw).2
      have hw_D' : w ∈ (D \ {(p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q)} :=
        Finset.mem_union_left _ hw
      rcases w with ⟨wx, wy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD hnot_p1q1
        · rw [show wx = p + 3 by omega, h2] at hwD; exact absurd hwD hp3q1
        · exfalso; apply hw_notU; simp [h1, show wy = q - 2 by omega]
        · rw [h1, show wy = q by omega] at hwD; exact absurd hwD hnot_p2q
      · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD (hnot_p1q2 hq5)
        · rw [show wx = p + 3 by omega, h2] at hw_D' ⊢
          exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
            (reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) hp3M))
        · rw [h1, show wy = q - 3 by omega]
          exact reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) (by omega))
        · exfalso; apply hw_notU; simp [h1, show wy = q - 1 by omega]

-- Helper for Case (c3): detouring any ReachG in S subset D around {(p+2, q-1), (p+2, q-2)} to (p, q)!
lemma c3_detour_to_pq {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D S D' : Finset (ℕ × ℕ)} {x y : ℕ × ℕ}
    (hD_grid : ∀ z ∈ D, InGrid M N z)
    (hq : QReg M N gplus p' q p D)
    (hnot_p1q1 : (p + 1, q - 1) ∉ D) (hnot_p2q : (p + 2, q) ∉ D)
    (hnot_p3q1 : (p + 3, q - 1) ∉ D) (hnot_p3q2 : (p + 3, q - 2) ∉ D)
    (hnot_p1q2 : 5 ≤ q → (p + 1, q - 2) ∉ D)
    (hp3M : p + 3 ≤ M) (hq5 : 5 ≤ q)
    (hS_sub : S ⊆ D)
    (hsub_D' : S \ {(p + 2, q - 1), (p + 2, q - 2)} ⊆ D')
    (hRD_sub : RegZone M N p' q p ∩ D ⊆ D')
    (hr : ReachG gplus S x y)
    (hx : x ∈ S \ {(p + 2, q - 1), (p + 2, q - 2)})
    (hy : y ∈ S \ {(p + 2, q - 1), (p + 2, q - 2)} → ReachG gplus D' y (p, q)) :
    ReachG gplus D' x (p, q) := by
  refine reachG_detour hsub_D' (fun w hw ⟨u, hu, hadj⟩ => ?_) hr hx hy
  have hwD : w ∈ D := hS_sub (Finset.sdiff_subset hw)
  have hw_notP := (Finset.mem_sdiff.mp hw).2
  have hwg := hD_grid w hwD
  have hadj1 : Adj1 w u := by
    rcases hadj with h1 | ⟨_, ⟨_, hu1⟩ | ⟨_, hu1⟩⟩
    · exact h1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> (injection hu1; omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> (injection hu1; omega)
  unfold InGrid at hwg; rcases w with ⟨wx, wy⟩; dsimp at hwg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · rcases hadj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
    · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD hnot_p1q1
    · rw [show wx = p + 3 by omega, h2] at hwD; exact absurd hwD hnot_p3q1
    · exfalso; apply hw_notP; simp [h1, show wy = q - 2 by omega]
    · rw [h1, show wy = q by omega] at hwD; exact absurd hwD hnot_p2q
  · rcases hadj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
    · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD (hnot_p1q2 hq5)
    · rw [show wx = p + 3 by omega, h2] at hwD; exact absurd hwD hnot_p3q2
    · rw [h1, show wy = q - 3 by omega]
      have hp_lo : p' + 1 ≤ p := hq.vp.2.2.1
      exact reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) (by omega))
    · exfalso; apply hw_notP; simp [h1, show wy = q - 1 by omega]

-- Case (c3-avoid): avoiding F = {(p, q), (p, q + 1)} to w_tgt
lemma step_L4_case_c3_avoid {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D F : Finset (ℕ × ℕ)}
    {u_reg w_tgt : ℕ × ℕ}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hnot_pq1 : (p, q - 1) ∉ D) (hnot_p1q2 : 5 ≤ q → (p + 1, q - 2) ∉ D)
    (hnot_p1q1 : (p + 1, q - 1) ∉ D) (hp2q1_D : (p + 2, q - 1) ∈ D)
    (hnot_p2q : (p + 2, q) ∉ D)
    (hp3M : p + 3 ≤ M) (hq5 : 5 ≤ q) (hp2q2_D : (p + 2, q - 2) ∈ D)
    (hnot_p3q1 : (p + 3, q - 1) ∉ D) (hnot_p3q : (p + 3, q) ∉ D)
    (hnot_p3q2 : (p + 3, q - 2) ∉ D) (hnot_p4q1 : ¬ (p + 4 ≤ M ∧ (p + 4, q - 1) ∈ D))
    (hF_eq : F = {(p, q), (p, q + 1)})
    (hu_eq : u_reg = if 2 ≤ p then (p - 1, q) else (1, 2))
    (hw_D : w_tgt ∈ D) (hw_adj : Adj1 (p + 3, q) w_tgt) (hw_coords : p + 3 ≤ w_tgt.1 ∧ q ≤ w_tgt.2)
    (h2g : 2 ≤ p ∨ gplus = true)
    (hreach_av : ReachG gplus (D \ F) u_reg w_tgt) :
    ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  obtain ⟨hu_RD, hu_DF, hr_u_pq⟩ := ureg_props hq hF_eq hu_eq h2g
  have hw_DF : w_tgt ∈ D \ F := by
    refine Finset.mem_sdiff.mpr ⟨hw_D, ?_⟩
    rw [hF_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (heq | heq) <;> (rw [heq] at hw_coords; dsimp at hw_coords; omega)
  obtain ⟨v_mob, b_v, f_v, hmob, hr_bv, hr_fv⟩ := mobile_on_qreg hm.1 hm.2.1 hq hp_lt
    hnot_pq1 hnot_p1q2 hF_eq hu_eq hu_DF hw_DF ⟨by omega, hw_coords.2⟩ hreach_av
  -- Show v_mob != (p + 2, q - 1) and v_mob != (p + 2, q - 2):
  have hvm_ne1 : v_mob ≠ (p + 2, q - 1) := by
    rintro rfl
    rcases hmob.2.2.2.2.1 (p + 3, q - 1) ⟨by omega, hp3M, by omega, by omega⟩ with hm_er | ⟨u, hu_er, hadj⟩
    · exact hnot_p3q1 (Finset.mem_of_mem_erase hm_er)
    · have huD := Finset.mem_of_mem_erase hu_er
      have hu_ne := (Finset.mem_erase.mp hu_er).1
      have hug := hm.1.1 u huD; unfold InGrid at hug; rcases u with ⟨ux, uy⟩; dsimp at hug
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · exact hu_ne (Prod.ext (by omega) h2)
      · exact hnot_p4q1 ⟨by omega, by rwa [show ux = p + 4 by omega, h2] at huD⟩
      · exact hnot_p3q2 (by rwa [h1, show uy = q - 2 by omega] at huD)
      · exact hnot_p3q (by rwa [h1, show uy = q by omega] at huD)
  have hvm_ne2 : v_mob ≠ (p + 2, q - 2) := by
    rintro rfl
    have hp2q1_er : (p + 2, q - 1) ∈ D.erase (p + 2, q - 2) :=
      Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hp2q1_D⟩
    have hr_iso : ReachG gplus (D.erase (p + 2, q - 2)) (p + 2, q - 1) u_reg ∨
        ReachG gplus (D.erase (p + 2, q - 2)) (p + 2, q - 1) w_tgt := by
      rcases hmob.2.2.2.2.2 (p + 2, q - 1) hp2q1_er (Or.inl (by unfold Adj1; dsimp; omega)) with h1 | h2
      · exact Or.inl (reachG_trans h1 hr_bv)
      · exact Or.inr (reachG_trans h2 hr_fv)
    -- Yet (p + 2, q - 1) has ZERO neighbors in D.erase (p + 2, q - 2), and != u_reg, w_tgt!
    have hno_step : ∀ tgt, (p + 2, q - 1) ≠ tgt →
        ¬ ReachG gplus (D.erase (p + 2, q - 2)) (p + 2, q - 1) tgt := by
      intro tgt hne hr0
      cases hr0 with
      | refl _ => exact hne rfl
      | @step _ z _ _ hadj hrest =>
        have hz_er := reachG_left_mem hrest
        have hzD := Finset.mem_of_mem_erase hz_er
        have hz_ne := (Finset.mem_erase.mp hz_er).1
        have hadj1 : Adj1 (p + 2, q - 1) z := by
          rcases hadj with h1 | ⟨_, ⟨hu1, _⟩ | ⟨hu1, _⟩⟩
          · exact h1
          · injection hu1; omega
          · injection hu1; omega
        rcases z with ⟨zx, zy⟩
        rcases hadj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · exact hnot_p3q1 (by rwa [← h1, ← h2] at hzD)
        · exact hnot_p1q1 (by rwa [show zx = p + 1 by omega, ← h2] at hzD)
        · exact hnot_p2q (by rwa [← h1, show zy = q by omega] at hzD)
        · exact hz_ne (Prod.ext h1.symm (by omega))
    rcases hr_iso with h1 | h2
    · refine hno_step u_reg ?_ h1
      intro heq
      have h_inR : (p + 2, q - 1) ∈ RegZone M N p' q p := heq ▸ (Finset.mem_inter.mp hu_RD).1
      exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) h_inR
    · refine hno_step w_tgt (fun heq => by rw [← heq] at hw_coords; dsimp at hw_coords; omega) h2
  -- Now U = {v_mob, (p + 2, q - 1), (p + 2, q - 2)}, U' = {(p + 1, q), (p + 2, q), (p + 3, q)}!
  have hU_sub : ({v_mob, (p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)) ⊆ D := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hmob.1
    · exact hp2q1_D
    · exact hp2q2_D
  have hcard : ({(p + 1, q), (p + 2, q), (p + 3, q)} : Finset (ℕ × ℕ)).card ≤
      ({v_mob, (p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)).card := by
    refine le_trans (card3_le _ _ _) ?_
    rw [card3_eq hvm_ne1 hvm_ne2 (by intro h; injection h; omega)]
  have hU_notR : ∀ z ∈ ({v_mob, (p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)),
      z ∉ RegZone M N p' q p := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hmob.2.1
    · exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
  have hU'_notR : ∀ z ∈ ({(p + 1, q), (p + 2, q), (p + 3, q)} : Finset (ℕ × ℕ)),
      z ∉ RegZone M N p' q p := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;>
      exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
  have hRD_sub : RegZone M N p' q p ∩ D ⊆
      (D \ {v_mob, (p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q), (p + 3, q)} :=
    rd_sub_swap hU_notR
  have hpq_D' := hRD_sub (pq_mem_RD hq)
  have hp1q_D' : (p + 1, q) ∈ (D \ {v_mob, (p + 2, q - 1), (p + 2, q - 2)}) ∪
      {(p + 1, q), (p + 2, q), (p + 3, q)} := Finset.mem_union_right _ (by simp)
  have hp2q_D' : (p + 2, q) ∈ (D \ {v_mob, (p + 2, q - 1), (p + 2, q - 2)}) ∪
      {(p + 1, q), (p + 2, q), (p + 3, q)} := Finset.mem_union_right _ (by simp)
  have hp3q_D' : (p + 3, q) ∈ (D \ {v_mob, (p + 2, q - 1), (p + 2, q - 2)}) ∪
      {(p + 1, q), (p + 2, q), (p + 3, q)} := Finset.mem_union_right _ (by simp)
  have hc3_D' : ∀ x, p' + 1 ≤ x → x ≤ M → (x, q - 3) ∈
      (D \ {v_mob, (p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q), (p + 3, q)} := by
    intro x hx1 hx2
    exact hRD_sub (Finset.mem_inter.mpr
      ⟨mem_RegZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩,
       hq.q5 hq5 x hx1 hx2⟩)
  have hr_p1q : ReachG gplus _ (p + 1, q) (p, q) :=
    reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega))
  have hr_p2q : ReachG gplus _ (p + 2, q) (p, q) :=
    ReachG.step hp2q_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q
  have hr_p3q : ReachG gplus _ (p + 3, q) (p, q) :=
    ReachG.step hp3q_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p2q
  -- Helper: any z dominated by D.erase v_mob is also dominated by D'!
  have hdom_from_er : ∀ z, InGrid M N z →
      (z ∈ (D \ {v_mob, (p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q), (p + 3, q)} ∨
       ∃ v ∈ (D \ {v_mob, (p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q), (p + 3, q)},
         Adj1 v z) := by
    intro z hz
    rcases hmob.2.2.2.2.1 z hz with hz_er | ⟨u, hu_er, hadj⟩
    · by_cases hzu : z = (p + 2, q - 1) ∨ z = (p + 2, q - 2)
      · rcases hzu with rfl | rfl
        · right; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
        · right; exact ⟨(p + 2, q - 3), hc3_D' (p + 2) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
      · left; refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz_er, ?_⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | h1 | h2)
        · exact (Finset.mem_erase.mp hz_er).1 rfl
        · exact hzu (Or.inl h1)
        · exact hzu (Or.inr h2)
    · by_cases huu : u = (p + 2, q - 1) ∨ u = (p + 2, q - 2)
      · unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
        rcases huu with rfl | rfl
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · right; rw [← h1, ← h2]; exact ⟨(p + 3, q), hp3q_D', by unfold Adj1; dsimp; omega⟩
          · right; rw [show zx = p + 1 by omega, ← h2]; exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
          · left; rw [← h1, show zy = q by omega]; exact hp2q_D'
          · right; rw [← h1, show zy = q - 2 by omega]
            exact ⟨(p + 2, q - 3), hc3_D' (p + 2) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · right; rw [← h1, ← h2]
            exact ⟨(p + 3, q - 3), hc3_D' (p + 3) (by omega) hp3M, by unfold Adj1; dsimp; omega⟩
          · right; rw [show zx = p + 1 by omega, ← h2]
            exact ⟨(p + 1, q - 3), hc3_D' (p + 1) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
          · right; rw [← h1, show zy = q - 1 by omega]; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
          · left; rw [← h1, show zy = q - 3 by omega]; exact hc3_D' (p + 2) (by omega) (by omega)
      · right; refine ⟨u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hu_er, ?_⟩), hadj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | h1 | h2)
        · exact (Finset.mem_erase.mp hu_er).1 rfl
        · exact huu (Or.inl h1)
        · exact huu (Or.inr h2)
  refine ⟨_, step_L4_finish_swap hm hq hp_lt hU_sub hcard hU_notR hU'_notR (by simp)
    (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩)
    (fun z hz _ => hdom_from_er z hz)
    (fun v hv' => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl
      · exact hr_p1q
      · exact hr_p2q
      · exact hr_p3q)
    (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
  have hwD := Finset.sdiff_subset hw
  have hw_notU := (Finset.mem_sdiff.mp hw).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with hu_vm | rfl | rfl
  · -- w adjacent to v_mob:
    subst u
    have hw_er : w ∈ D.erase v_mob :=
      Finset.mem_erase.mpr ⟨fun h => hw_notU (by simp [h]), hwD⟩
    have hw_er_trim : w ∈ (D.erase v_mob) \ {(p + 2, q - 1), (p + 2, q - 2)} :=
      Finset.mem_sdiff.mpr ⟨hw_er, fun h => hw_notU (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; exact Or.inr h)⟩
    have hsub_trim : (D.erase v_mob) \ {(p + 2, q - 1), (p + 2, q - 2)} ⊆
        (D \ {v_mob, (p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q), (p + 3, q)} := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz1, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2 ⊢
      rintro (rfl | h)
      · exact (Finset.mem_erase.mp hz1).1 rfl
      · exact hz2 h
    rcases hmob.2.2.2.2.2 w hw_er (Or.inl hadj) with hrb | hrf
    · exact c3_detour_to_pq hm.1.1 hq hnot_p1q1 hnot_p2q hnot_p3q1 hnot_p3q2 hnot_p1q2 hp3M hq5
        (Finset.erase_subset _ _) hsub_trim hRD_sub (reachG_trans hrb hr_bv) hw_er_trim
        (fun _ => reachG_mono hRD_sub hr_u_pq)
    · exact c3_detour_to_pq hm.1.1 hq hnot_p1q1 hnot_p2q hnot_p3q1 hnot_p3q2 hnot_p1q2 hp3M hq5
        (Finset.erase_subset _ _) hsub_trim hRD_sub (reachG_trans hrf hr_fv) hw_er_trim
        (fun hw_t => ReachG.step (hsub_trim hw_t) (Or.inl (adj1_symm hw_adj)) hr_p3q)
  · rcases w with ⟨wx, wy⟩
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
    · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD hnot_p1q1
    · rw [show wx = p + 3 by omega, h2] at hwD; exact absurd hwD hnot_p3q1
    · exfalso; apply hw_notU; simp [h1, show wy = q - 2 by omega]
    · rw [h1, show wy = q by omega] at hwD; exact absurd hwD hnot_p2q
  · rcases w with ⟨wx, wy⟩
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
    · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD (hnot_p1q2 hq5)
    · rw [show wx = p + 3 by omega, h2] at hwD; exact absurd hwD hnot_p3q2
    · rw [h1, show wy = q - 3 by omega]
      exact reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) (by omega))
    · exfalso; apply hw_notU; simp [h1, show wy = q - 1 by omega]

-- Case (c3-bridge): NOT avoiding F = {(p, q), (p, q + 1)} to w_tgt
lemma step_L4_case_c3_bridge {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D F : Finset (ℕ × ℕ)}
    {u_reg w_tgt : ℕ × ℕ}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M)
    (hnot_p1q : (p + 1, q) ∉ D) (hnot_pq1 : (p, q - 1) ∉ D)
    (hnot_p1q2 : 5 ≤ q → (p + 1, q - 2) ∉ D)
    (hnot_p1q1 : (p + 1, q - 1) ∉ D) (hp2q1_D : (p + 2, q - 1) ∈ D)
    (hnot_p2q : (p + 2, q) ∉ D)
    (hp3M : p + 3 ≤ M) (hq5 : 5 ≤ q) (hp2q2_D : (p + 2, q - 2) ∈ D)
    (hnot_p3q1 : (p + 3, q - 1) ∉ D) (_hnot_p3q : (p + 3, q) ∉ D)
    (hnot_p3q2 : (p + 3, q - 2) ∉ D)
    (hF_eq : F = {(p, q), (p, q + 1)})
    (hu_eq : u_reg = if 2 ≤ p then (p - 1, q) else (1, 2))
    (hw_D : w_tgt ∈ D) (hw_adj : Adj1 (p + 3, q) w_tgt) (hw_coords : p + 3 ≤ w_tgt.1 ∧ q ≤ w_tgt.2)
    (hnot_avoid : ¬ ((2 ≤ p ∨ gplus = true) ∧ ReachG gplus (D \ F) u_reg w_tgt)) :
    ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
  have hv := hq.vp
  have hp_lo : p' + 1 ≤ p := hv.2.2.1
  have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
  obtain ⟨hq1N, hpq1_D, hbr⟩ := forced_bridge_pq1 hm.1 hq hp_lt hnot_p1q hnot_pq1
    hF_eq hu_eq hw_D (by omega) hnot_avoid
  -- Helper for 3-for-3 swap U = {(p, q+1), (p+2, q-1), (p+2, q-2)}, U' = {(p+1, q), (p+2, q), (p+3, q)}:
  have h_three_swap :
      (q + 2 ≤ N → ((p, q + 2) ∈ D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)} ∨
                    (p + 1, q + 2) ∈ D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∧
        ((p, q + 2) ∈ D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)} →
          ReachG gplus ((D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
            {(p + 1, q), (p + 2, q), (p + 3, q)}) (p, q + 2) (p, q))) →
      ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
    intro hq2_cond
    have hU_sub : ({(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)) ⊆ D := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard : ({(p + 1, q), (p + 2, q), (p + 3, q)} : Finset (ℕ × ℕ)).card ≤
        ({(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)).card := by
      refine le_trans (card3_le _ _ _) ?_
      rw [card3_eq (by intro h; injection h; omega)
                   (by intro h; injection h; omega)
                   (by intro h; injection h; omega)]
    have hU_notR : ∀ z ∈ ({(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)),
        z ∉ RegZone M N p' q p := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;>
        exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
    have hU'_notR : ∀ z ∈ ({(p + 1, q), (p + 2, q), (p + 3, q)} : Finset (ℕ × ℕ)),
        z ∉ RegZone M N p' q p := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;>
        exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
    have hRD_sub : RegZone M N p' q p ∩ D ⊆
        (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q), (p + 3, q)} := rd_sub_swap hU_notR
    have hpq_D' := hRD_sub (pq_mem_RD hq)
    have hp1q_D' : (p + 1, q) ∈ (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q), (p + 3, q)} := Finset.mem_union_right _ (by simp)
    have hp2q_D' : (p + 2, q) ∈ (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q), (p + 3, q)} := Finset.mem_union_right _ (by simp)
    have hp3q_D' : (p + 3, q) ∈ (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q), (p + 3, q)} := Finset.mem_union_right _ (by simp)
    have hc3_D' : ∀ x, p' + 1 ≤ x → x ≤ M → (x, q - 3) ∈
        (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q), (p + 3, q)} := by
      intro x hx1 hx2
      exact hRD_sub (Finset.mem_inter.mpr
        ⟨mem_RegZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩,
         hq.q5 hq5 x hx1 hx2⟩)
    have hr_p1q : ReachG gplus _ (p + 1, q) (p, q) :=
      reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega))
    have hr_p2q : ReachG gplus _ (p + 2, q) (p, q) :=
      ReachG.step hp2q_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q
    have hr_p3q : ReachG gplus _ (p + 3, q) (p, q) :=
      ReachG.step hp3q_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p2q
    refine ⟨_, step_L4_finish_swap hm hq hp_lt hU_sub hcard hU_notR hU'_notR (by simp)
      (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩)
      (fun z hz hcov => ?_)
      (fun v hv' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl
        · exact hr_p1q
        · exact hr_p2q
        · exact hr_p3q)
      (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
    · rcases hcov with hzU | ⟨u, huU, hadj⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
        rcases hzU with rfl | rfl | rfl
        · right; exact ⟨(p, q), hpq_D', by unfold Adj1; dsimp; omega⟩
        · right; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
        · right; exact ⟨(p + 2, q - 3), hc3_D' (p + 2) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
      · unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at huU
        rcases huU with rfl | rfl | rfl
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · right; rw [← h1, ← h2]; exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
          · right; rw [show zx = p - 1 by omega, ← h2]
            exact ⟨(p - 1, q), hRD_sub (qreg_mem_prev_q hq (by omega)), by unfold Adj1; dsimp; omega⟩
          · rw [← h1, ← h2]
            rcases (hq2_cond (by omega)).1 with h1' | h2'
            · left; exact Finset.mem_union_left _ h1'
            · right; exact ⟨(p + 1, q + 2), Finset.mem_union_left _ h2', by unfold Adj1; dsimp; omega⟩
          · left; rw [← h1, show zy = q by omega]; exact hpq_D'
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · right; rw [← h1, ← h2]; exact ⟨(p + 3, q), hp3q_D', by unfold Adj1; dsimp; omega⟩
          · right; rw [show zx = p + 1 by omega, ← h2]
            exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
          · left; rw [← h1, show zy = q by omega]; exact hp2q_D'
          · right; rw [← h1, show zy = q - 2 by omega]
            exact ⟨(p + 2, q - 3), hc3_D' (p + 2) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · right; rw [← h1, ← h2]
            exact ⟨(p + 3, q - 3), hc3_D' (p + 3) (by omega) hp3M, by unfold Adj1; dsimp; omega⟩
          · right; rw [show zx = p + 1 by omega, ← h2]
            exact ⟨(p + 1, q - 3), hc3_D' (p + 1) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
          · right; rw [← h1, show zy = q - 1 by omega]; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
          · left; rw [← h1, show zy = q - 3 by omega]; exact hc3_D' (p + 2) (by omega) (by omega)
    · have hwD := Finset.sdiff_subset hw
      have hw_notU := (Finset.mem_sdiff.mp hw).2
      have hw_D' : w ∈ (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
          {(p + 1, q), (p + 2, q), (p + 3, q)} := Finset.mem_union_left _ hw
      have hwg := hm.1.1 w hwD; unfold InGrid at hwg
      rcases w with ⟨wx, wy⟩; dsimp at hwg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · rw [show wx = p - 1 by omega, h2] at hw_D' ⊢
          exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
            (reachG_mono hRD_sub (reach_prev_q_RD hq (by omega)))
        · rw [show wx = p + 1 by omega, h2] at hw_D' ⊢
          exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q
        · rw [h1, show wy = q by omega]; exact ReachG.refl hpq_D'
        · rw [h1, show wy = q + 2 by omega] at hw ⊢
          exact (hq2_cond (by omega)).2 hw
      · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD hnot_p1q1
        · rw [show wx = p + 3 by omega, h2] at hwD; exact absurd hwD hnot_p3q1
        · exfalso; apply hw_notU; simp [h1, show wy = q - 2 by omega]
        · rw [h1, show wy = q by omega] at hwD; exact absurd hwD hnot_p2q
      · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD (hnot_p1q2 hq5)
        · rw [show wx = p + 3 by omega, h2] at hwD; exact absurd hwD hnot_p3q2
        · rw [h1, show wy = q - 3 by omega]
          exact reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) (by omega))
        · exfalso; apply hw_notU; simp [h1, show wy = q - 1 by omega]
  -- Split on forced_bridge_pq1 outcome:
  rcases hbr with ⟨hq2N, hpq2_DF, hr_pq2⟩ | ⟨hp1q1_DF, hr_p1q1⟩
  · -- (p, q + 2) reaches w_tgt in D \ F: apply h_three_swap with c3_detour_to_pq!
    apply h_three_swap; intro _
    have hpq2_s : (p, q + 2) ∈ D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)} :=
      Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hpq2_DF, by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩
    refine ⟨Or.inl hpq2_s, fun _ => ?_⟩
    have hU_notR : ∀ z ∈ ({(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)),
        z ∉ RegZone M N p' q p := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;>
        exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
    have hRD_sub : RegZone M N p' q p ∩ D ⊆
        (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q), (p + 3, q)} := rd_sub_swap hU_notR
    have hpq_D' := hRD_sub (pq_mem_RD hq)
    have hp1q_D' : (p + 1, q) ∈ (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q), (p + 3, q)} := Finset.mem_union_right _ (by simp)
    have hp2q_D' : (p + 2, q) ∈ (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q), (p + 3, q)} := Finset.mem_union_right _ (by simp)
    have hp3q_D' : (p + 3, q) ∈ (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q), (p + 3, q)} := Finset.mem_union_right _ (by simp)
    have hr_p3q : ReachG gplus _ (p + 3, q) (p, q) :=
      ReachG.step hp3q_D' (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step hp2q_D' (Or.inl (by unfold Adj1; dsimp; omega))
          (reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega))))
    have hsub_DF : (D \ F) \ {(p + 2, q - 1), (p + 2, q - 2)} ⊆
        (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
        {(p + 1, q), (p + 2, q), (p + 3, q)} := by
      intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzD, hzF⟩ := Finset.mem_sdiff.mp hz1
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzD, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2 ⊢
      rintro (rfl | h)
      · exact hzF (by rw [hF_eq]; simp)
      · exact hz2 h
    have hpq2_trim : (p, q + 2) ∈ (D \ F) \ {(p + 2, q - 1), (p + 2, q - 2)} :=
      Finset.mem_sdiff.mpr ⟨hpq2_DF, by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩
    exact c3_detour_to_pq hm.1.1 hq hnot_p1q1 hnot_p2q hnot_p3q1 hnot_p3q2 hnot_p1q2 hp3M hq5
      Finset.sdiff_subset hsub_DF hRD_sub hr_pq2 hpq2_trim
      (fun hw_t => ReachG.step (hsub_DF hw_t) (Or.inl (adj1_symm hw_adj)) hr_p3q)
  · -- (p + 1, q + 1) in D \ F and reaches w_tgt in D \ F
    have hp1q1_D : (p + 1, q + 1) ∈ D := Finset.sdiff_subset hp1q1_DF
    by_cases hp2q1_top : (p + 2, q + 1) ∈ D
    · by_cases hq2N : q + 2 ≤ N
      · -- 4-for-4 swap!
        -- U = {(p, q+1), (p+2, q+1), (p+2, q-1), (p+2, q-2)}
        -- U' = {(p+1, q), (p+2, q), (p+3, q), (p+1, q+2)}
        have hU_sub : ({(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)) ⊆ D := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hcard : ({(p + 1, q), (p + 2, q), (p + 3, q), (p + 1, q + 2)} : Finset (ℕ × ℕ)).card ≤
            ({(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)).card := by
          refine le_trans (card4_le _ _ _ _) ?_
          rw [card4_eq (by intro h; injection h; omega) (by intro h; injection h; omega)
                       (by intro h; injection h; omega) (by intro h; injection h; omega)
                       (by intro h; injection h; omega) (by intro h; injection h; omega)]
        have hU_notR : ∀ z ∈ ({(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)} : Finset (ℕ × ℕ)),
            z ∉ RegZone M N p' q p := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;>
            exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)
        have hU'_notR : ∀ z ∈ ({(p + 1, q), (p + 2, q), (p + 3, q), (p + 1, q + 2)} : Finset (ℕ × ℕ)),
            z ∉ RegZone M N p' q p := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;>
            exact not_mem_RegZone_of_outside hp_lt (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)
        have hRD_sub : RegZone M N p' q p ∩ D ⊆
            (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
            {(p + 1, q), (p + 2, q), (p + 3, q), (p + 1, q + 2)} := rd_sub_swap hU_notR
        have hpq_D' := hRD_sub (pq_mem_RD hq)
        have hp1q_D' : (p + 1, q) ∈
            (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
            {(p + 1, q), (p + 2, q), (p + 3, q), (p + 1, q + 2)} := Finset.mem_union_right _ (by simp)
        have hp2q_D' : (p + 2, q) ∈
            (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
            {(p + 1, q), (p + 2, q), (p + 3, q), (p + 1, q + 2)} := Finset.mem_union_right _ (by simp)
        have hp3q_D' : (p + 3, q) ∈
            (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
            {(p + 1, q), (p + 2, q), (p + 3, q), (p + 1, q + 2)} := Finset.mem_union_right _ (by simp)
        have hp1q2_D' : (p + 1, q + 2) ∈
            (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
            {(p + 1, q), (p + 2, q), (p + 3, q), (p + 1, q + 2)} := Finset.mem_union_right _ (by simp)
        have hp1q1_D' : (p + 1, q + 1) ∈
            (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
            {(p + 1, q), (p + 2, q), (p + 3, q), (p + 1, q + 2)} :=
          Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp1q1_D, by
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
        have hc3_D' : ∀ x, p' + 1 ≤ x → x ≤ M → (x, q - 3) ∈
            (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
            {(p + 1, q), (p + 2, q), (p + 3, q), (p + 1, q + 2)} := by
          intro x hx1 hx2
          exact hRD_sub (Finset.mem_inter.mpr
            ⟨mem_RegZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩, Or.inr (Or.inl (by omega))⟩,
             hq.q5 hq5 x hx1 hx2⟩)
        have hr_p1q : ReachG gplus _ (p + 1, q) (p, q) :=
          reachG_of_adj hp1q_D' hpq_D' (Or.inl (by unfold Adj1; dsimp; omega))
        have hr_p2q : ReachG gplus _ (p + 2, q) (p, q) :=
          ReachG.step hp2q_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q
        have hr_p3q : ReachG gplus _ (p + 3, q) (p, q) :=
          ReachG.step hp3q_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p2q
        have hr_p1q1 : ReachG gplus _ (p + 1, q + 1) (p, q) :=
          ReachG.step hp1q1_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q
        have hr_p1q2 : ReachG gplus _ (p + 1, q + 2) (p, q) :=
          ReachG.step hp1q2_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q1
        refine ⟨_, step_L4_finish_swap hm hq hp_lt hU_sub hcard hU_notR hU'_notR (by simp)
          (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩)
          (fun z hz hcov => ?_)
          (fun v hv' => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
            rcases hv' with rfl | rfl | rfl | rfl
            · exact hr_p1q
            · exact hr_p2q
            · exact hr_p3q
            · exact hr_p1q2)
          (fun w hw ⟨u, hu, hadj⟩ => ?_)⟩
        · rcases hcov with hzU | ⟨u, huU, hadj⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
            rcases hzU with rfl | rfl | rfl | rfl
            · right; exact ⟨(p, q), hpq_D', by unfold Adj1; dsimp; omega⟩
            · right; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
            · right; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
            · right; exact ⟨(p + 2, q - 3), hc3_D' (p + 2) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
          · unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at huU
            rcases huU with rfl | rfl | rfl | rfl
            · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
              · left; rw [← h1, ← h2]; exact hp1q1_D'
              · right; rw [show zx = p - 1 by omega, ← h2]
                exact ⟨(p - 1, q), hRD_sub (qreg_mem_prev_q hq (by omega)), by unfold Adj1; dsimp; omega⟩
              · right; rw [← h1, ← h2]; exact ⟨(p + 1, q + 2), hp1q2_D', by unfold Adj1; dsimp; omega⟩
              · left; rw [← h1, show zy = q by omega]; exact hpq_D'
            · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
              · right; rw [← h1, ← h2]; exact ⟨(p + 3, q), hp3q_D', by unfold Adj1; dsimp; omega⟩
              · left; rw [show zx = p + 1 by omega, ← h2]; exact hp1q1_D'
              · right; rw [← h1, ← h2]; exact ⟨(p + 1, q + 2), hp1q2_D', by unfold Adj1; dsimp; omega⟩
              · left; rw [← h1, show zy = q by omega]; exact hp2q_D'
            · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
              · right; rw [← h1, ← h2]; exact ⟨(p + 3, q), hp3q_D', by unfold Adj1; dsimp; omega⟩
              · right; rw [show zx = p + 1 by omega, ← h2]; exact ⟨(p + 1, q), hp1q_D', by unfold Adj1; dsimp; omega⟩
              · left; rw [← h1, show zy = q by omega]; exact hp2q_D'
              · right; rw [← h1, show zy = q - 2 by omega]
                exact ⟨(p + 2, q - 3), hc3_D' (p + 2) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
            · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
              · right; rw [← h1, ← h2]
                exact ⟨(p + 3, q - 3), hc3_D' (p + 3) (by omega) hp3M, by unfold Adj1; dsimp; omega⟩
              · right; rw [show zx = p + 1 by omega, ← h2]
                exact ⟨(p + 1, q - 3), hc3_D' (p + 1) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
              · right; rw [← h1, show zy = q - 1 by omega]; exact ⟨(p + 2, q), hp2q_D', by unfold Adj1; dsimp; omega⟩
              · left; rw [← h1, show zy = q - 3 by omega]; exact hc3_D' (p + 2) (by omega) (by omega)
        · have hwD := Finset.sdiff_subset hw
          have hw_notU := (Finset.mem_sdiff.mp hw).2
          have hw_D' : w ∈ (D \ {(p, q + 1), (p + 2, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪
              {(p + 1, q), (p + 2, q), (p + 3, q), (p + 1, q + 2)} := Finset.mem_union_left _ hw
          have hwg := hm.1.1 w hwD; unfold InGrid at hwg
          rcases w with ⟨wx, wy⟩; dsimp at hwg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
            · rw [show wx = p - 1 by omega, h2] at hw_D' ⊢
              exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
                (reachG_mono hRD_sub (reach_prev_q_RD hq (by omega)))
            · rw [show wx = p + 1 by omega, h2]; exact hr_p1q1
            · rw [h1, show wy = q by omega]; exact ReachG.refl hpq_D'
            · rw [h1, show wy = q + 2 by omega] at hw_D' ⊢
              exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q2
          · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
            · rw [show wx = p + 1 by omega, h2]; exact hr_p1q1
            · rw [show wx = p + 3 by omega, h2] at hw_D' ⊢
              exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p3q
            · rw [h1, show wy = q by omega] at hwD; exact absurd hwD hnot_p2q
            · rw [h1, show wy = q + 2 by omega] at hw_D' ⊢
              exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega)) hr_p1q2
          · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
            · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD hnot_p1q1
            · rw [show wx = p + 3 by omega, h2] at hwD; exact absurd hwD hnot_p3q1
            · exfalso; apply hw_notU; simp [h1, show wy = q - 2 by omega]
            · rw [h1, show wy = q by omega] at hwD; exact absurd hwD hnot_p2q
          · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
            · rw [show wx = p + 1 by omega, h2] at hwD; exact absurd hwD (hnot_p1q2 hq5)
            · rw [show wx = p + 3 by omega, h2] at hwD; exact absurd hwD hnot_p3q2
            · rw [h1, show wy = q - 3 by omega]
              exact reachG_mono hRD_sub (reach_col_q3_RD hq hq5 (by omega) (by omega))
            · exfalso; apply hw_notU; simp [h1, show wy = q - 1 by omega]
      · -- q + 1 = N: 3-for-3 swap works vacuously for q + 2 <= N!
        apply h_three_swap; intro hq2N'; omega
    · -- (p + 2, q + 1) not in D: forced_p1_q2_of_not_p2q1 gives (p + 1, q + 2) in D!
      obtain ⟨_, hp1q2_D⟩ := forced_p1_q2_of_not_p2q1 hm.1 (by omega) hnot_p1q hp2q1_top hF_eq
        (fun h => by rw [← h] at hw_coords; dsimp at hw_coords; omega) hr_p1q1
      apply h_three_swap; intro _
      have hp1q2_s : (p + 1, q + 2) ∈ D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)} :=
        Finset.mem_sdiff.mpr ⟨hp1q2_D, by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩
      refine ⟨Or.inr hp1q2_s, fun hpq2_s => ?_⟩
      have hp1q1_D' : (p + 1, q + 1) ∈
          (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q), (p + 3, q)} :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp1q1_D, by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
      have hp1q_D' : (p + 1, q) ∈
          (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q), (p + 3, q)} :=
        Finset.mem_union_right _ (by simp)
      have hpq_D' : (p, q) ∈
          (D \ {(p, q + 1), (p + 2, q - 1), (p + 2, q - 2)}) ∪ {(p + 1, q), (p + 2, q), (p + 3, q)} :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq.q1 p hp_lo le_rfl, by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
      exact ReachG.step (Finset.mem_union_left _ hpq2_s) (Or.inl (by unfold Adj1; dsimp; omega))
        (ReachG.step (Finset.mem_union_left _ hp1q2_s) (Or.inl (by unfold Adj1; dsimp; omega))
          (ReachG.step hp1q1_D' (Or.inl (by unfold Adj1; dsimp; omega))
            (ReachG.step hp1q_D' (Or.inl (by unfold Adj1; dsimp; omega)) (ReachG.refl hpq_D'))))

-- Master Lemma step_L4 (LMA:L4): advances QReg from p to p + 1!
theorem step_L4 {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) (hp_lt : p < M) :
    ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q (p + 1) D' := by
  by_cases hp1q : (p + 1, q) ∈ D
  · exact ⟨D, hm, rfl, qreg_advance_of_mem hm.1.1 hq hp_lt hm hp1q (fun _ _ => Iff.rfl)⟩
  by_cases hpq1 : (p, q - 1) ∈ D
  · exact step_L4_swap_pq1 hm hq hp_lt hpq1
  by_cases hp1q2 : 5 ≤ q ∧ (p + 1, q - 2) ∈ D
  · exact step_L4_swap_p1q2 hm hq hp_lt hp1q2.1 hp1q2.2
  have hnot_p1q2 : 5 ≤ q → (p + 1, q - 2) ∉ D := fun h5 hm_in => hp1q2 ⟨h5, hm_in⟩
  obtain ⟨hp2_M, hnot_p1q1, hp2q1_D⟩ := forced_p2_q1 hm hq hp_lt hp1q hpq1 hnot_p1q2
  by_cases hp2q : (p + 2, q) ∈ D
  · classical
    by_cases hav : (2 ≤ p ∨ gplus = true) ∧
        ReachG gplus (D \ {(p, q), (p, q + 1)}) (if 2 ≤ p then (p - 1, q) else (1, 2)) (p + 2, q)
    · exact step_L4_case_a hm hq hp_lt hpq1 hnot_p1q2 rfl rfl hp2q hav.1 hav.2
    · exact step_L4_case_b hm hq hp_lt hp1q hpq1 hnot_p1q2 hp2_M hnot_p1q1 hp2q1_D rfl rfl hp2q hav
  · by_cases hshort : ¬ (5 ≤ q ∧ (p + 2, q - 2) ∈ D) ∨ p + 2 = M
    · exact step_L4_case_c_short hm hq hp_lt hp2_M hnot_p1q1 hp2q1_D hp2q hshort
    push Not at hshort
    obtain ⟨⟨hq5, hp2q2_D⟩, hp2_ne_M⟩ := hshort
    have hp3M : p + 3 ≤ M := by omega
    by_cases hc12 : (p + 3, q - 1) ∈ D ∨
        ((p + 3, q) ∈ D ∨ (p + 3, q - 2) ∈ D ∨ (p + 4 ≤ M ∧ (p + 4, q - 1) ∈ D))
    · exact step_L4_case_c12 hm hq hp_lt hnot_p1q2 hnot_p1q1 hp2q1_D hp2q hp3M hq5 hp2q2_D hc12
    push Not at hc12
    obtain ⟨hnot_p3q1, hnot_p3q, hnot_p3q2, hnot_p4q1'⟩ := hc12
    have hnot_p4q1 : ¬ (p + 4 ≤ M ∧ (p + 4, q - 1) ∈ D) := fun ⟨h1, h2⟩ => hnot_p4q1' h1 h2
    -- Domination of (p + 3, q) forces w_tgt in {(p + 3, q + 1), (p + 4, q)} cap D!
    have hv := hq.vp
    have hq_lo : 2 ≤ q := by have := qreg_q_cases hv; omega
    have hq_hi : q ≤ N := by unfold ValidPass at hv; omega
    rcases hm.1.2.1 (p + 3, q) ⟨by omega, hp3M, by omega, hq_hi⟩ with hm_in | ⟨w_tgt, hw_D, hadj_w⟩
    · exact absurd hm_in hnot_p3q
    have hwg := hm.1.1 w_tgt hw_D; unfold InGrid at hwg
    have hw_coords : p + 3 ≤ w_tgt.1 ∧ q ≤ w_tgt.2 := by
      rcases w_tgt with ⟨wx, wy⟩; dsimp at hwg ⊢
      rcases hadj_w with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · rw [show wx = p + 2 by omega, h2] at hw_D; exact absurd hw_D hp2q
      · omega
      · rw [h1, show wy = q - 1 by omega] at hw_D; exact absurd hw_D hnot_p3q1
      · omega
    classical
    by_cases hav : (2 ≤ p ∨ gplus = true) ∧
        ReachG gplus (D \ {(p, q), (p, q + 1)}) (if 2 ≤ p then (p - 1, q) else (1, 2)) w_tgt
    · exact step_L4_case_c3_avoid hm hq hp_lt hpq1 hnot_p1q2 hnot_p1q1 hp2q1_D hp2q
        hp3M hq5 hp2q2_D hnot_p3q1 hnot_p3q hnot_p3q2 hnot_p4q1
        rfl rfl hw_D (adj1_symm hadj_w) hw_coords hav.1 hav.2
    · exact step_L4_case_c3_bridge hm hq hp_lt hp1q hpq1 hnot_p1q2 hnot_p1q1 hp2q1_D hp2q
        hp3M hq5 hp2q2_D hnot_p3q1 hnot_p3q hnot_p3q2
        rfl rfl hw_D (adj1_symm hadj_w) hw_coords hav

-- Iterate step_L4 from p to M!
theorem run_L4_to_M {M N : ℕ} {gplus : Bool} {p' q p : ℕ} {D : Finset (ℕ × ℕ)}
    (hm : MCDSG M N gplus (SideFor M gplus) D)
    (hq : QReg M N gplus p' q p D) :
    ∃ D', MCDSG M N gplus (SideFor M gplus) D' ∧ D'.card = D.card ∧ QReg M N gplus p' q M D' := by
  induction hk : M - p generalizing p D with
  | zero =>
    have hpM : p = M := by have := hq.vp.2.2.2.1; omega
    subst hpM
    exact ⟨D, hm, rfl, hq⟩
  | succ k ih =>
    have hp_lt : p < M := by omega
    obtain ⟨D1, hm1, hc1, hq1⟩ := step_L4 hm hq hp_lt
    obtain ⟨D2, hm2, hc2, hq2⟩ := ih hm1 hq1 (by omega)
    exact ⟨D2, hm2, hc2.trans hc1, hq2⟩

end OeisA369692Rect


namespace OeisA369692Rect

open OMA.S_oeis_a369692

-- ============================================================================
-- Section 1: Basic Equivalences, Agreement Helpers, and Run-End Lemma
-- ============================================================================

lemma mcds1_iff_mcdsG_false {M N : ℕ} {D : Finset (ℕ × ℕ)} :
    MCDS1 M N D ↔ MCDSG M N false (SideFor M false) D := by
  have hs : ∀ S, SideFor M false S ↔ True := by intro S; unfold SideFor; simp
  constructor
  · rintro ⟨hcds, _, hmin⟩
    exact ⟨hcds, (hs D).mpr trivial, fun D' hc' _ => hmin D' hc' trivial⟩
  · rintro ⟨hcds, _, hmin⟩
    exact ⟨hcds, trivial, fun D' hc' _ => hmin D' hc' ((hs D').mpr trivial)⟩

lemma cornerReg_of_agree {M N p' q : ℕ} {D D' : Finset (ℕ × ℕ)}
    (hD_grid : ∀ z ∈ D, InGrid M N z) (hD'_grid : ∀ z ∈ D', InGrid M N z)
    (hc : CornerReg M N p' q D)
    (hagree : ∀ z ∈ CornerZone M N p' q, (z ∈ D' ↔ z ∈ D)) :
    CornerReg M N p' q D' := by
  have hp'2 : 2 ≤ p' := hc.hp'_lo
  have hp'hi : p' ≤ M - 1 := hc.hp'_hi
  have hq2 : 2 ≤ q := hc.hq_lo
  have hqhi : q ≤ N - 1 := hc.hq_hi
  refine ⟨hp'2, hp'hi, hc.hp'_mod, hq2, hqhi, hc.hq_mod, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hx2
    rw [hagree (x, q) (mem_CornerZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩, Or.inr le_rfl⟩)]
    exact hc.c1 x hx1 hx2
  · intro y hy1 hy2
    rw [hagree (p', y) (mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, hy2⟩, Or.inl le_rfl⟩)]
    exact hc.c2 y hy1 hy2
  · intro x hx1 hx2
    rw [hagree (x, q - 1) (mem_CornerZone.mpr ⟨⟨by omega, hx2, by omega, by omega⟩, Or.inr (by omega)⟩)]
    exact hc.c3 x hx1 hx2
  · intro y hy1 hy2
    rw [hagree (p' - 1, y) (mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, hy2⟩, Or.inl (by omega)⟩)]
    exact hc.c4 y hy1 hy2
  · rw [← hc.c5]; congr 1
    ext z; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hzD', hle⟩
      exact ⟨(hagree z (mem_CornerZone.mpr ⟨hD'_grid z hzD', hle⟩)).mp hzD', hle⟩
    · rintro ⟨hzD, hle⟩
      exact ⟨(hagree z (mem_CornerZone.mpr ⟨hD_grid z hzD, hle⟩)).mpr hzD, hle⟩

lemma qreg_02M_of_agree {M N : ℕ} {D D' : Finset (ℕ × ℕ)}
    (hq : QReg M N false 0 2 M D)
    (hagree : ∀ z ∈ RegZone M N 0 2 M, (z ∈ D' ↔ z ∈ D)) :
    QReg M N false 0 2 M D' := by
  have hv := hq.vp
  have hM4 : 4 ≤ M := hv.1
  have hN4 : 4 ≤ N := hv.2.1
  refine ⟨hv, ?_, ?_, ?_, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩
  · intro x hx1 hx2
    rw [hagree (x, 2) (mem_RegZone.mpr ⟨⟨hx1, hx2, by omega, by omega⟩,
      Or.inr (Or.inr (Or.inl ⟨hx2, rfl⟩))⟩)]
    exact hq.q1 x hx1 hx2
  · intro x hx1 hx2
    rw [hagree (x, 1) (mem_RegZone.mpr ⟨⟨hx1, by omega, by omega, by omega⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hx2, rfl⟩)))⟩)]
    exact hq.q2 x hx1 hx2
  · intro _
    rw [hagree (M, 1) (mem_RegZone.mpr ⟨⟨by omega, le_rfl, by omega, by omega⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, rfl, rfl⟩))))⟩)]
    exact hq.q3 rfl

lemma exists_run_end {lo hi : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hle : lo ≤ hi) (hlo : P lo) :
    ∃ r, lo ≤ r ∧ r ≤ hi ∧ (∀ j, lo ≤ j → j ≤ r → P j) ∧ (r = hi ∨ ¬ P (r + 1)) := by
  induction hk : hi - lo generalizing lo with
  | zero =>
    have heq : lo = hi := by omega
    subst heq
    refine ⟨lo, le_rfl, le_rfl, fun j h1 h2 => ?_, Or.inl rfl⟩
    have hj : j = lo := by omega
    rwa [hj]
  | succ k ih =>
    by_cases h1 : P (lo + 1)
    · obtain ⟨r, hr1, hr2, hall, hstop⟩ := ih (by omega) h1 (by omega)
      refine ⟨r, by omega, hr2, fun j hj1 hj2 => ?_, hstop⟩
      by_cases hj : j = lo
      · subst hj; exact hlo
      · exact hall j (by omega) hj2
    · refine ⟨lo, le_rfl, hle, fun j hj1 hj2 => ?_, Or.inr h1⟩
      have hj : j = lo := by omega
      rwa [hj]

-- Helper: single MV step on CornerReg when (p' + 2, q + 3) in D!
lemma step_L9_mv {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D) (hc : CornerReg M N p' q D)
    (hp'2_M : p' + 2 ≤ M) (hq3_N : q + 3 ≤ N) (hv_irr : (p' + 2, q + 3) ∈ D) :
    ∃ D', MCDS1 M N D' ∧ D'.card = D.card ∧ QReg M N false p' (q + 3) (p' + 1) D' := by
  have hp'2 : 2 ≤ p' := hc.hp'_lo
  have hq2 : 2 ≤ q := hc.hq_lo
  obtain ⟨v_mob, b_v, f_v, hmob, hr_bv, hr_fv⟩ :=
    mobile_on_corner hM hN hm.1 hp'2 hp'2_M hq2 hq3_N hc.c1 hc.c2 hv_irr
  have ha_er : (p', q + 3) ∈ D.erase v_mob :=
    Finset.mem_erase.mpr ⟨fun h => hmob.2.1 (h ▸ mem_CornerZone.mpr
      ⟨⟨by omega, by omega, by omega, hq3_N⟩, Or.inl le_rfl⟩), hc.c2 (q + 3) (by omega) hq3_N⟩
  have hb_er : (p' + 2, q + 3) ∈ D.erase v_mob := by
    by_cases heq : v_mob = (p' + 2, q + 3)
    · rw [heq] at hr_fv; exact absurd (reachG_right_mem hr_fv) (Finset.notMem_erase _ _)
    · exact Finset.mem_erase.mpr ⟨Ne.symm heq, hv_irr⟩
  have hmid_grid : InGrid M N (p' + 1, q + 3) := ⟨by omega, by omega, by omega, hq3_N⟩
  have hmid_notR : (p' + 1, q + 3) ∉ CornerZone M N p' q := by
    rw [mem_CornerZone]; rintro ⟨_, hle⟩; dsimp at hle; omega
  obtain ⟨hm', hcard', hagree⟩ := apply_MV_pair hm hmob hmid_grid hmid_notR trivial
    ha_er hb_er hr_bv hr_fv
    (by unfold Adj1; dsimp; omega) (by unfold Adj1; dsimp; omega)
  have hc' : CornerReg M N p' q ((D \ {v_mob}) ∪ {(p' + 1, q + 3)}) :=
    cornerReg_of_agree hm.1.1 hm'.1.1 hc hagree
  have hmem' : (p' + 1, q + 3) ∈ (D \ {v_mob}) ∪ {(p' + 1, q + 3)} :=
    Finset.mem_union_right _ (Finset.mem_singleton_self _)
  exact ⟨_, hm', hcard', cornerReg_to_qreg_if_mem hM hN hm' hc' hq3_N hmem'⟩

-- ============================================================================
-- Section 2: step_LT_col, step_LT_init, and qreg_02M_to_swap_223
-- ============================================================================

lemma step_LT_col {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D) (hc : CornerReg M N p' q D)
    (hp'2_M : p' + 2 ≤ M) (hq3_N : q + 3 ≤ N)
    (hmem12 : (p' + 1, q + 2) ∈ D) (hnot13 : (p' + 1, q + 3) ∉ D) :
    ∃ D', MCDS1 M N D' ∧ D'.card = D.card ∧ QReg M N false p' (q + 3) (p' + 1) D' := by
  have hp'2 : 2 ≤ p' := hc.hp'_lo
  have hq2 : 2 ≤ q := hc.hq_lo
  classical
  obtain ⟨x_end, hx_lo, hx_hi, hrun, hstop⟩ :=
    exists_run_end (fun j => (j, q + 2) ∈ D ∧ (j, q + 3) ∉ D) (by omega : p' + 1 ≤ M) ⟨hmem12, hnot13⟩
  let U : Finset (ℕ × ℕ) := (Finset.Icc (p' + 1) x_end).image (fun j => (j, q + 2))
  have hmem_U : ∀ x y, (x, y) ∈ U ↔ p' + 1 ≤ x ∧ x ≤ x_end ∧ y = q + 2 := by
    intro x y; simp only [U, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl, rfl⟩; exact ⟨hj1, hj2, rfl⟩
    · rintro ⟨hx1, hx2, rfl⟩; exact ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩
  have hU_sub : U ⊆ D := by
    intro ⟨x, y⟩ hu; obtain ⟨hx1, hx2, rfl⟩ := (hmem_U x y).mp hu; exact (hrun x hx1 hx2).1
  have hU_card : U.card = x_end - p' := by
    rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Nat.card_Icc]; omega
  have hU_notCZ : ∀ z ∈ U, z ∉ CornerZone M N p' q := by
    rintro ⟨x, y⟩ hu hcz
    obtain ⟨hx1, _, rfl⟩ := (hmem_U x y).mp hu
    obtain ⟨_, hle⟩ := mem_CornerZone.mp hcz; dsimp at hle; omega
  have hCZ_sub : ∀ U' : Finset (ℕ × ℕ), CornerZone M N p' q ∩ D ⊆ (D \ U) ∪ U' := by
    intro U' z hz
    obtain ⟨hzCZ, hzD⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzD, fun hu => hU_notCZ z hu hzCZ⟩)
  -- Spine reachability inside CornerZone M N p' q cap D to (p', q + 3):
  have hanc_CZ : (p', q + 3) ∈ CornerZone M N p' q ∩ D :=
    Finset.mem_inter.mpr ⟨mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, hq3_N⟩, Or.inl le_rfl⟩,
      hc.c2 (q + 3) (by omega) hq3_N⟩
  have hr_row_CZ : ∀ y, q ≤ y → y ≤ N → ReachG false (CornerZone M N p' q ∩ D) (p', y) (p', q + 3) := by
    intro y hy1 hy2
    refine reachG_horiz (fun j hj1 hj2 => Finset.mem_inter.mpr ⟨?_, hc.c2 j (by omega) (by omega)⟩)
    exact mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl le_rfl⟩
  have hr_col_CZ : ∀ x, p' ≤ x → x ≤ M → ReachG false (CornerZone M N p' q ∩ D) (x, q) (p', q + 3) := by
    intro x hx1 hx2
    refine reachG_trans ?_ (hr_row_CZ q le_rfl (by omega))
    refine reachG_vert (fun i hi1 hi2 => Finset.mem_inter.mpr ⟨?_, hc.c1 i (by omega) (by omega)⟩)
    exact mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr le_rfl⟩
  by_cases hA : x_end = M ∨ ((x_end + 1, q + 2) ∈ D ∧ (x_end + 1, q + 3) ∈ D)
  · -- Subcase A: shift U right to U' = [p'+1 .. x_end] x {q + 3}
    let U' : Finset (ℕ × ℕ) := (Finset.Icc (p' + 1) x_end).image (fun j => (j, q + 3))
    have hmem_U' : ∀ x y, (x, y) ∈ U' ↔ p' + 1 ≤ x ∧ x ≤ x_end ∧ y = q + 3 := by
      intro x y; simp only [U', Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl, rfl⟩; exact ⟨hj1, hj2, rfl⟩
      · rintro ⟨hx1, hx2, rfl⟩; exact ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩
    have hU'_card : U'.card ≤ U.card := by
      rw [hU_card, Finset.card_image_of_injective _ (fun a b h => by injection h), Nat.card_Icc]; omega
    have hU'_grid : ∀ z ∈ U', InGrid M N z := by
      rintro ⟨x, y⟩ hu'; obtain ⟨hx1, hx2, rfl⟩ := (hmem_U' x y).mp hu'
      exact ⟨by omega, by omega, by omega, hq3_N⟩
    have hU'_notCZ : ∀ z ∈ U', z ∉ CornerZone M N p' q := by
      rintro ⟨x, y⟩ hu' hcz
      obtain ⟨hx1, _, rfl⟩ := (hmem_U' x y).mp hu'
      obtain ⟨_, hle⟩ := mem_CornerZone.mp hcz; dsimp at hle; omega
    have hanc_sdiff : (p', q + 3) ∈ D \ U :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hanc_CZ).2, fun hu => hU_notCZ _ hu (Finset.mem_inter.mp hanc_CZ).1⟩
    have hanc_D' : (p', q + 3) ∈ (D \ U) ∪ U' := Finset.mem_union_left _ hanc_sdiff
    have hcol3_D' : ∀ x, p' ≤ x → x ≤ x_end → (x, q + 3) ∈ (D \ U) ∪ U' := by
      intro x hx1 hx2
      by_cases hxp : x = p'
      · subst hxp; exact hanc_D'
      · exact Finset.mem_union_right _ ((hmem_U' x (q + 3)).mpr ⟨by omega, hx2, rfl⟩)
    have hr_U' : ∀ v ∈ U', ReachG false ((D \ U) ∪ U') v (p', q + 3) := by
      rintro ⟨x, y⟩ hv
      obtain ⟨hx1, hx2, rfl⟩ := (hmem_U' x y).mp hv
      exact reachG_vert (fun i hi1 hi2 => hcol3_D' i (by omega) (by omega))
    have hswap := mcdsG_swap hm hU_sub hU'_card hU'_grid trivial
      (dom1_of_sdiff_union hm.1.2.1 (fun z hz hcov => by
        rcases hcov with hzU | ⟨⟨ux, uy⟩, huU, hadj⟩
        · rcases z with ⟨zx, zy⟩
          obtain ⟨hx1, hx2, rfl⟩ := (hmem_U zx zy).mp hzU
          right; exact ⟨(zx, q + 3), Finset.mem_union_right _ ((hmem_U' zx (q + 3)).mpr ⟨hx1, hx2, rfl⟩),
            by unfold Adj1; dsimp; omega⟩
        · obtain ⟨hux1, hux2, rfl⟩ := (hmem_U ux uy).mp huU
          unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · -- z = (ux + 1, q + 2)
            rw [← h1, ← h2]
            by_cases hlt : ux < x_end
            · right; exact ⟨(ux + 1, q + 3), Finset.mem_union_right _
                ((hmem_U' (ux + 1) (q + 3)).mpr ⟨by omega, by omega, rfl⟩), by unfold Adj1; dsimp; omega⟩
            · have heq_x : ux = x_end := by omega
              rcases hA with hxM | ⟨hx1_in, _⟩
              · omega
              · left; rw [heq_x]
                exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx1_in, fun hm' => by
                  have := (hmem_U (x_end + 1) (q + 2)).mp hm'; omega⟩)
          · -- z = (ux - 1, q + 2)
            by_cases hxp : ux = p' + 1
            · left; rw [show zx = p' by omega, ← h2]
              exact hCZ_sub U' (Finset.mem_inter.mpr
                ⟨mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl le_rfl⟩,
                 hc.c2 (q + 2) (by omega) (by omega)⟩)
            · right; rw [← h2]
              exact ⟨(zx, q + 3), Finset.mem_union_right _
                ((hmem_U' zx (q + 3)).mpr ⟨by omega, by omega, rfl⟩), by unfold Adj1; dsimp; omega⟩
          · -- z = (ux, q + 3)
            left; rw [← h1, ← h2]; exact Finset.mem_union_right _ ((hmem_U' ux (q + 3)).mpr ⟨hux1, hux2, rfl⟩)
          · -- z = (ux, q + 1)
            right; rw [← h1, show zy = q + 1 by omega]
            exact ⟨(ux, q), hCZ_sub U' (Finset.mem_inter.mpr
              ⟨mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr le_rfl⟩,
               hc.c1 ux (by omega) (by omega)⟩), by unfold Adj1; dsimp; omega⟩))
      hanc_sdiff hanc_D' (ReachG.refl hanc_D') hr_U'
      (fun w hw ⟨⟨ux, uy⟩, huU, hadjG⟩ => by
        have hadj := adjG_false.mp hadjG
        obtain ⟨hwD, hw_notU⟩ := Finset.mem_sdiff.mp hw
        have hw_D' : w ∈ (D \ U) ∪ U' := Finset.mem_union_left _ hw
        obtain ⟨hux1, hux2, rfl⟩ := (hmem_U ux uy).mp huU
        have hwg := hm.1.1 w hwD; unfold InGrid at hwg
        rcases w with ⟨wx, wy⟩; dsimp at hwg
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · -- wx = ux - 1, wy = q + 2
          by_cases hxp : ux = p' + 1
          · rw [show wx = p' by omega, h2]
            exact reachG_mono (hCZ_sub U') (hr_row_CZ (q + 2) (by omega) (by omega))
          · exfalso; exact hw_notU ((hmem_U wx wy).mpr ⟨by omega, by omega, h2⟩)
        · -- wx = ux + 1, wy = q + 2
          by_cases hlt : ux < x_end
          · exfalso; exact hw_notU ((hmem_U wx wy).mpr ⟨by omega, by omega, h2⟩)
          · have heq_x : ux = x_end := by omega
            rcases hA with hxM | ⟨_, hx1_3⟩
            · omega
            · have hx1_3_D' : (x_end + 1, q + 3) ∈ (D \ U) ∪ U' :=
                Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx1_3, fun hm' => by
                  have := (hmem_U (x_end + 1) (q + 3)).mp hm'; omega⟩)
              rw [show wx = x_end + 1 by omega, h2] at hw_D' ⊢
              exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
                (ReachG.step hx1_3_D' (Or.inl (by unfold Adj1; dsimp; omega))
                  (hr_U' (x_end, q + 3) ((hmem_U' x_end (q + 3)).mpr ⟨hx_lo, le_rfl, rfl⟩)))
        · -- wx = ux, wy = q + 1
          rw [h1, show wy = q + 1 by omega] at hw_D' ⊢
          have huxq_D' : (ux, q) ∈ (D \ U) ∪ U' :=
            hCZ_sub U' (Finset.mem_inter.mpr
              ⟨mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr le_rfl⟩,
               hc.c1 ux (by omega) (by omega)⟩)
          exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
            (reachG_mono (hCZ_sub U') (hr_col_CZ ux (by omega) (by omega)))
        · -- wx = ux, wy = q + 3: impossible by hrun!
          rw [h1, show wy = q + 3 by omega] at hwD
          exact absurd hwD (hrun ux hux1 hux2).2)
    have hagree : ∀ z ∈ CornerZone M N p' q, (z ∈ (D \ U) ∪ U' ↔ z ∈ D) := by
      intro z hz
      have hnU : z ∉ U := fun h => hU_notCZ z h hz
      have hnU' : z ∉ U' := fun h => hU'_notCZ z h hz
      simp [Finset.mem_union, Finset.mem_sdiff, hnU, hnU']
    have hc' := cornerReg_of_agree hm.1.1 hswap.1.1.1 hc hagree
    have hmem' : (p' + 1, q + 3) ∈ (D \ U) ∪ U' :=
      Finset.mem_union_right _ ((hmem_U' (p' + 1) (q + 3)).mpr ⟨le_rfl, hx_lo, rfl⟩)
    exact ⟨_, hswap.1, hswap.2, cornerReg_to_qreg_if_mem hM hN hswap.1 hc' hq3_N hmem'⟩
  · -- Subcase B: x_end < M and (x_end + 1, q + 2) not in D!
    push Not at hA
    obtain ⟨hx_ne_M, hnot_both⟩ := hA
    have hx_lt : x_end < M := by omega
    have hnot_x1_q2 : (x_end + 1, q + 2) ∉ D := by
      intro hm_in
      rcases hstop with rfl | hnot_run
      · exact hx_ne_M rfl
      · exact hnot_both hm_in (by by_contra hn3; exact hnot_run ⟨hm_in, hn3⟩)
    -- Domination of (x_end + 1, q + 3) in D gives w0 in D \ U with w0 = (x_end + 1, q + 3) or Adj1:
    have hw0_ex : ∃ w0 ∈ D \ U, w0 = (x_end + 1, q + 3) ∨ Adj1 (x_end + 1, q + 3) w0 := by
      rcases hm.1.2.1 (x_end + 1, q + 3) ⟨by omega, by omega, by omega, hq3_N⟩ with hm_in | ⟨w0, hw0D, hadj⟩
      · refine ⟨(x_end + 1, q + 3), Finset.mem_sdiff.mpr ⟨hm_in, fun hu => ?_⟩, Or.inl rfl⟩
        have := (hmem_U (x_end + 1) (q + 3)).mp hu; omega
      · refine ⟨w0, Finset.mem_sdiff.mpr ⟨hw0D, fun hu => ?_⟩, Or.inr (adj1_symm hadj)⟩
        rcases w0 with ⟨wx, wy⟩
        obtain ⟨hwx1, hwx2, rfl⟩ := (hmem_U wx wy).mp hu
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
    obtain ⟨w0, hw0_sdiff, hw0_link⟩ := hw0_ex
    let U' : Finset (ℕ × ℕ) := (Finset.Icc (p' + 1) x_end).image (fun j => (j + 1, q + 3))
    have hmem_U' : ∀ x y, (x, y) ∈ U' ↔ p' + 2 ≤ x ∧ x ≤ x_end + 1 ∧ y = q + 3 := by
      intro x y; simp only [U', Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl, rfl⟩; exact ⟨by omega, by omega, rfl⟩
      · rintro ⟨hx1, hx2, rfl⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega, rfl⟩
    have hU'_card : U'.card ≤ U.card := by
      rw [hU_card, Finset.card_image_of_injective _ (fun a b h => by injection h with h1; omega), Nat.card_Icc]; omega
    have hU'_grid : ∀ z ∈ U', InGrid M N z := by
      rintro ⟨x, y⟩ hu'; obtain ⟨hx1, hx2, rfl⟩ := (hmem_U' x y).mp hu'
      exact ⟨by omega, by omega, by omega, hq3_N⟩
    have hU'_notCZ : ∀ z ∈ U', z ∉ CornerZone M N p' q := by
      rintro ⟨x, y⟩ hu' hcz
      obtain ⟨hx1, _, rfl⟩ := (hmem_U' x y).mp hu'
      obtain ⟨_, hle⟩ := mem_CornerZone.mp hcz; dsimp at hle; omega
    have hanc_sdiff : (p', q + 3) ∈ D \ U :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hanc_CZ).2, fun hu => hU_notCZ _ hu (Finset.mem_inter.mp hanc_CZ).1⟩
    have hanc_D1 : (p', q + 3) ∈ (D \ U) ∪ U' := Finset.mem_union_left _ hanc_sdiff
    -- Every w in D \ U adjacent to U reaches (p', q + 3) inside (D \ U) union U':
    have hbdry_B : ∀ w ∈ D \ U, (∃ u ∈ U, AdjG false w u) → ReachG false ((D \ U) ∪ U') w (p', q + 3) := by
      intro w hw ⟨⟨ux, uy⟩, huU, hadjG⟩
      have hadj := adjG_false.mp hadjG
      obtain ⟨hwD, hw_notU⟩ := Finset.mem_sdiff.mp hw
      have hw_D1 : w ∈ (D \ U) ∪ U' := Finset.mem_union_left _ hw
      obtain ⟨hux1, hux2, rfl⟩ := (hmem_U ux uy).mp huU
      have hwg := hm.1.1 w hwD; unfold InGrid at hwg
      rcases w with ⟨wx, wy⟩; dsimp at hwg
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · by_cases hxp : ux = p' + 1
        · rw [show wx = p' by omega, h2]
          exact reachG_mono (hCZ_sub U') (hr_row_CZ (q + 2) (by omega) (by omega))
        · exfalso; exact hw_notU ((hmem_U wx wy).mpr ⟨by omega, by omega, h2⟩)
      · by_cases hlt : ux < x_end
        · exfalso; exact hw_notU ((hmem_U wx wy).mpr ⟨by omega, by omega, h2⟩)
        · rw [show wx = x_end + 1 by omega, h2] at hwD; exact absurd hwD hnot_x1_q2
      · rw [h1, show wy = q + 1 by omega] at hw_D1 ⊢
        exact ReachG.step hw_D1 (Or.inl (by unfold Adj1; dsimp; omega))
          (reachG_mono (hCZ_sub U') (hr_col_CZ ux (by omega) (by omega)))
      · rw [h1, show wy = q + 3 by omega] at hwD; exact absurd hwD (hrun ux hux1 hux2).2
    -- Hence w0 in D \ U reaches (p', q + 3) in (D \ U) union U'!
    have hr_w0 : ReachG false ((D \ U) ∪ U') w0 (p', q + 3) :=
      reachG_detour Finset.subset_union_left hbdry_B
        (hm.1.2.2.2 w0 (Finset.sdiff_subset hw0_sdiff) (p', q + 3) (Finset.sdiff_subset hanc_sdiff))
        hw0_sdiff (fun _ => ReachG.refl hanc_D1)
    have hx1q3_D1 : (x_end + 1, q + 3) ∈ (D \ U) ∪ U' :=
      Finset.mem_union_right _ ((hmem_U' (x_end + 1) (q + 3)).mpr ⟨by omega, le_rfl, rfl⟩)
    have hr_x1q3 : ReachG false ((D \ U) ∪ U') (x_end + 1, q + 3) (p', q + 3) := by
      rcases hw0_link with rfl | hadj_w0
      · exact hr_w0
      · exact ReachG.step hx1q3_D1 (Or.inl hadj_w0) hr_w0
    have hr_U' : ∀ v ∈ U', ReachG false ((D \ U) ∪ U') v (p', q + 3) := by
      rintro ⟨x, y⟩ hv
      obtain ⟨hx1, hx2, rfl⟩ := (hmem_U' x y).mp hv
      exact reachG_trans (reachG_vert (fun i hi1 hi2 =>
        Finset.mem_union_right _ ((hmem_U' i (q + 3)).mpr ⟨by omega, by omega, rfl⟩))) hr_x1q3
    have hp'q2_D1 : (p', q + 2) ∈ (D \ U) ∪ U' :=
      hCZ_sub U' (Finset.mem_inter.mpr
        ⟨mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl le_rfl⟩,
         hc.c2 (q + 2) (by omega) (by omega)⟩)
    have hswap := mcdsG_swap hm hU_sub hU'_card hU'_grid trivial
      (dom1_of_sdiff_union hm.1.2.1 (fun z hz hcov => by
        rcases hcov with hzU | ⟨⟨ux, uy⟩, huU, hadj⟩
        · rcases z with ⟨zx, zy⟩
          obtain ⟨hx1, hx2, rfl⟩ := (hmem_U zx zy).mp hzU
          by_cases hzx : zx = p' + 1
          · subst hzx; right; exact ⟨(p', q + 2), hp'q2_D1, by unfold Adj1; dsimp; omega⟩
          · right; exact ⟨(zx, q + 3), Finset.mem_union_right _
              ((hmem_U' zx (q + 3)).mpr ⟨by omega, by omega, rfl⟩), by unfold Adj1; dsimp; omega⟩
        · obtain ⟨hux1, hux2, rfl⟩ := (hmem_U ux uy).mp huU
          unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · -- z = (ux + 1, q + 2)
            right; rw [← h1, ← h2]
            exact ⟨(ux + 1, q + 3), Finset.mem_union_right _
              ((hmem_U' (ux + 1) (q + 3)).mpr ⟨by omega, by omega, rfl⟩), by unfold Adj1; dsimp; omega⟩
          · -- z = (ux - 1, q + 2)
            by_cases hux_p1 : ux = p' + 1
            · left; rw [show zx = p' by omega, ← h2]; exact hp'q2_D1
            · by_cases hux_p2 : ux = p' + 2
              · right; rw [show zx = p' + 1 by omega, ← h2]
                exact ⟨(p', q + 2), hp'q2_D1, by unfold Adj1; dsimp; omega⟩
              · right; rw [← h2]
                exact ⟨(zx, q + 3), Finset.mem_union_right _
                  ((hmem_U' zx (q + 3)).mpr ⟨by omega, by omega, rfl⟩), by unfold Adj1; dsimp; omega⟩
          · -- z = (ux, q + 3)
            by_cases hux_p1 : ux = p' + 1
            · right; rw [← h1, ← h2, hux_p1]
              exact ⟨(p', q + 3), hanc_D1, by unfold Adj1; dsimp; omega⟩
            · left; rw [← h1, ← h2]
              exact Finset.mem_union_right _ ((hmem_U' ux (q + 3)).mpr ⟨by omega, by omega, rfl⟩)
          · -- z = (ux, q + 1)
            right; rw [← h1, show zy = q + 1 by omega]
            exact ⟨(ux, q), hCZ_sub U' (Finset.mem_inter.mpr
              ⟨mem_CornerZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr le_rfl⟩,
               hc.c1 ux (by omega) (by omega)⟩), by unfold Adj1; dsimp; omega⟩))
      hanc_sdiff hanc_D1 (ReachG.refl hanc_D1) hr_U' hbdry_B
    have hagree : ∀ z ∈ CornerZone M N p' q, (z ∈ (D \ U) ∪ U' ↔ z ∈ D) := by
      intro z hz
      have hnU : z ∉ U := fun h => hU_notCZ z h hz
      have hnU' : z ∉ U' := fun h => hU'_notCZ z h hz
      simp [Finset.mem_union, Finset.mem_sdiff, hnU, hnU']
    have hc1 := cornerReg_of_agree hm.1.1 hswap.1.1.1 hc hagree
    have hp'2q3 : (p' + 2, q + 3) ∈ (D \ U) ∪ U' :=
      Finset.mem_union_right _ ((hmem_U' (p' + 2) (q + 3)).mpr ⟨le_rfl, by omega, rfl⟩)
    obtain ⟨D2, hm2, hcard2, hq_out⟩ := step_L9_mv hM hN hswap.1 hc1 hp'2_M hq3_N hp'2q3
    exact ⟨D2, hm2, hcard2.trans hswap.2, hq_out⟩

lemma step_LT_init {M N : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D) (hq : QReg M N false 0 2 M D)
    (h13 : (1, 3) ∈ D) (h23 : (2, 3) ∉ D) :
    ∃ D', MCDS1 M N D' ∧ D'.card = D.card ∧ QReg M N false 0 2 M D' ∧ (2, 3) ∈ D' := by
  classical
  obtain ⟨y_end, hy_lo, hy_hi, hrun, hstop⟩ :=
    exists_run_end (fun j => (1, j) ∈ D ∧ (2, j) ∉ D) (by omega : 3 ≤ N) ⟨h13, h23⟩
  let U : Finset (ℕ × ℕ) := (Finset.Icc 3 y_end).image (fun j => (1, j))
  have hmem_U : ∀ x y, (x, y) ∈ U ↔ x = 1 ∧ 3 ≤ y ∧ y ≤ y_end := by
    intro x y; simp only [U, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl, rfl⟩; exact ⟨rfl, hj1, hj2⟩
    · rintro ⟨rfl, hy1, hy2⟩; exact ⟨y, ⟨hy1, hy2⟩, rfl, rfl⟩
  have hU_sub : U ⊆ D := by
    rintro ⟨x, y⟩ hu; obtain ⟨rfl, hy1, hy2⟩ := (hmem_U x y).mp hu; exact (hrun y hy1 hy2).1
  have hU_card : U.card = y_end - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Nat.card_Icc]; omega
  have hU_notR : ∀ z ∈ U, z ∉ RegZone M N 0 2 M := by
    rintro ⟨x, y⟩ hu hr
    obtain ⟨rfl, hy1, _⟩ := (hmem_U x y).mp hu
    obtain ⟨_, hp_r⟩ := mem_RegZone.mp hr; unfold RegZonePred at hp_r; dsimp at hp_r; omega
  have h12_sdiff : (1, 2) ∈ D \ U :=
    Finset.mem_sdiff.mpr ⟨hq.q1 1 le_rfl (by omega), fun hu => by have := (hmem_U 1 2).mp hu; omega⟩
  have h22_sdiff : (2, 2) ∈ D \ U :=
    Finset.mem_sdiff.mpr ⟨hq.q1 2 (by omega) (by omega), fun hu => by have := (hmem_U 2 2).mp hu; omega⟩
  by_cases hA : y_end = N ∨ ((1, y_end + 1) ∈ D ∧ (2, y_end + 1) ∈ D)
  · -- Subcase A: U' = {2} x [3 .. y_end]
    let U' : Finset (ℕ × ℕ) := (Finset.Icc 3 y_end).image (fun j => (2, j))
    have hmem_U' : ∀ x y, (x, y) ∈ U' ↔ x = 2 ∧ 3 ≤ y ∧ y ≤ y_end := by
      intro x y; simp only [U', Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl, rfl⟩; exact ⟨rfl, hj1, hj2⟩
      · rintro ⟨rfl, hy1, hy2⟩; exact ⟨y, ⟨hy1, hy2⟩, rfl, rfl⟩
    have hU'_card : U'.card ≤ U.card := by
      rw [hU_card, Finset.card_image_of_injective _ (fun a b h => by injection h), Nat.card_Icc]; omega
    have hU'_grid : ∀ z ∈ U', InGrid M N z := by
      rintro ⟨x, y⟩ hu'; obtain ⟨rfl, hy1, hy2⟩ := (hmem_U' x y).mp hu'
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hU'_notR : ∀ z ∈ U', z ∉ RegZone M N 0 2 M := by
      rintro ⟨x, y⟩ hu' hr
      obtain ⟨rfl, hy1, _⟩ := (hmem_U' x y).mp hu'
      obtain ⟨_, hp_r⟩ := mem_RegZone.mp hr; unfold RegZonePred at hp_r; dsimp at hp_r; omega
    have h22_D' : (2, 2) ∈ (D \ U) ∪ U' := Finset.mem_union_left _ h22_sdiff
    have h12_D' : (1, 2) ∈ (D \ U) ∪ U' := Finset.mem_union_left _ h12_sdiff
    have hr_U' : ∀ v ∈ U', ReachG false ((D \ U) ∪ U') v (2, 2) := by
      rintro ⟨x, y⟩ hv; obtain ⟨rfl, hy1, hy2⟩ := (hmem_U' x y).mp hv
      refine reachG_horiz (fun j hj1 hj2 => ?_)
      by_cases hj2' : j = 2
      · subst hj2'; exact h22_D'
      · exact Finset.mem_union_right _ ((hmem_U' 2 j).mpr ⟨rfl, by omega, by omega⟩)
    have hswap := mcdsG_swap hm hU_sub hU'_card hU'_grid trivial
      (dom1_of_sdiff_union hm.1.2.1 (fun z hz hcov => by
        rcases hcov with hzU | ⟨⟨ux, uy⟩, huU, hadj⟩
        · rcases z with ⟨zx, zy⟩
          obtain ⟨rfl, hy1, hy2⟩ := (hmem_U zx zy).mp hzU
          right; exact ⟨(2, zy), Finset.mem_union_right _ ((hmem_U' 2 zy).mpr ⟨rfl, hy1, hy2⟩),
            by unfold Adj1; dsimp; omega⟩
        · obtain ⟨rfl, huy1, huy2⟩ := (hmem_U ux uy).mp huU
          unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · left; rw [← h1, ← h2]; exact Finset.mem_union_right _ ((hmem_U' 2 uy).mpr ⟨rfl, huy1, huy2⟩)
          · omega
          · by_cases hlt : uy < y_end
            · right; rw [← h1, ← h2]
              exact ⟨(2, uy + 1), Finset.mem_union_right _ ((hmem_U' 2 (uy + 1)).mpr ⟨rfl, by omega, by omega⟩),
                by unfold Adj1; dsimp; omega⟩
            · have heq_y : uy = y_end := by omega
              rcases hA with hyN | ⟨hy1_in, _⟩
              · omega
              · left; rw [← h1, ← h2, heq_y]
                exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy1_in, fun hm' => by
                  have := (hmem_U 1 (y_end + 1)).mp hm'; omega⟩)
          · by_cases huy3 : uy = 3
            · left; rw [← h1, show zy = 2 by omega]; exact h12_D'
            · right; rw [← h1]
              exact ⟨(2, zy), Finset.mem_union_right _ ((hmem_U' 2 zy).mpr ⟨rfl, by omega, by omega⟩),
                by unfold Adj1; dsimp; omega⟩))
      h22_sdiff h22_D' (ReachG.refl h22_D') hr_U'
      (fun w hw ⟨⟨ux, uy⟩, huU, hadjG⟩ => by
        have hadj := adjG_false.mp hadjG
        obtain ⟨hwD, hw_notU⟩ := Finset.mem_sdiff.mp hw
        have hw_D' : w ∈ (D \ U) ∪ U' := Finset.mem_union_left _ hw
        obtain ⟨rfl, huy1, huy2⟩ := (hmem_U ux uy).mp huU
        have hwg := hm.1.1 w hwD; unfold InGrid at hwg
        rcases w with ⟨wx, wy⟩; dsimp at hwg
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · omega
        · rw [show wx = 2 by omega, h2] at hwD; exact absurd hwD (hrun uy huy1 huy2).2
        · by_cases huy3 : uy = 3
          · rw [h1, show wy = 2 by omega]; exact reachG_of_adj h12_D' h22_D' (Or.inl (by unfold Adj1; dsimp; omega))
          · exfalso; exact hw_notU ((hmem_U wx wy).mpr ⟨h1, by omega, by omega⟩)
        · by_cases hlt : uy < y_end
          · exfalso; exact hw_notU ((hmem_U wx wy).mpr ⟨h1, by omega, by omega⟩)
          · have heq_y : uy = y_end := by omega
            rcases hA with hyN | ⟨_, hy2_in⟩
            · omega
            · have hy2_D' : (2, y_end + 1) ∈ (D \ U) ∪ U' :=
                Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy2_in, fun hm' => by
                  have := (hmem_U 2 (y_end + 1)).mp hm'; omega⟩)
              rw [h1, show wy = y_end + 1 by omega] at hw_D' ⊢
              exact ReachG.step hw_D' (Or.inl (by unfold Adj1; dsimp; omega))
                (ReachG.step hy2_D' (Or.inl (by unfold Adj1; dsimp; omega))
                  (hr_U' (2, y_end) ((hmem_U' 2 y_end).mpr ⟨rfl, hy_lo, le_rfl⟩)))
      )
    have hagree : ∀ z ∈ RegZone M N 0 2 M, (z ∈ (D \ U) ∪ U' ↔ z ∈ D) := by
      intro z hz
      have hnU : z ∉ U := fun h => hU_notR z h hz
      have hnU' : z ∉ U' := fun h => hU'_notR z h hz
      simp [Finset.mem_union, Finset.mem_sdiff, hnU, hnU']
    exact ⟨_, hswap.1, hswap.2, qreg_02M_of_agree hq hagree,
      Finset.mem_union_right _ ((hmem_U' 2 3).mpr ⟨rfl, le_rfl, hy_lo⟩)⟩
  · -- Subcase B: y_end < N and (1, y_end + 1) not in D
    push Not at hA
    obtain ⟨hy_ne_N, hnot_both⟩ := hA
    have hy_lt : y_end < N := by omega
    have hnot_1_y1 : (1, y_end + 1) ∉ D := by
      intro hm_in
      rcases hstop with rfl | hnot_run
      · exact hy_ne_N rfl
      · exact hnot_both hm_in (by by_contra hn2; exact hnot_run ⟨hm_in, hn2⟩)
    -- Domination of (2, y_end + 1) in D gives w0 in D \ U with w0 = (2, y_end + 1) or Adj1:
    have hw0_ex : ∃ w0 ∈ D \ U, w0 = (2, y_end + 1) ∨ Adj1 (2, y_end + 1) w0 := by
      rcases hm.1.2.1 (2, y_end + 1) ⟨by omega, by omega, by omega, by omega⟩ with hm_in | ⟨w0, hw0D, hadj⟩
      · refine ⟨(2, y_end + 1), Finset.mem_sdiff.mpr ⟨hm_in, fun hu => ?_⟩, Or.inl rfl⟩
        have := (hmem_U 2 (y_end + 1)).mp hu; omega
      · refine ⟨w0, Finset.mem_sdiff.mpr ⟨hw0D, fun hu => ?_⟩, Or.inr (adj1_symm hadj)⟩
        rcases w0 with ⟨wx, wy⟩
        obtain ⟨rfl, hwy1, hwy2⟩ := (hmem_U wx wy).mp hu
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
    obtain ⟨w0, hw0_sdiff, hw0_link⟩ := hw0_ex
    let U' : Finset (ℕ × ℕ) := (Finset.Icc 3 y_end).image (fun j => (2, j + 1))
    have hmem_U' : ∀ x y, (x, y) ∈ U' ↔ x = 2 ∧ 4 ≤ y ∧ y ≤ y_end + 1 := by
      intro x y; simp only [U', Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
      · rintro ⟨rfl, hy1, hy2⟩; exact ⟨y - 1, ⟨by omega, by omega⟩, rfl, by omega⟩
    have hU'_card : U'.card ≤ U.card := by
      rw [hU_card, Finset.card_image_of_injective _ (fun a b h => by injection h with _ h2; omega), Nat.card_Icc]; omega
    have hU'_grid : ∀ z ∈ U', InGrid M N z := by
      rintro ⟨x, y⟩ hu'; obtain ⟨rfl, hy1, hy2⟩ := (hmem_U' x y).mp hu'
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hU'_notR : ∀ z ∈ U', z ∉ RegZone M N 0 2 M := by
      rintro ⟨x, y⟩ hu' hr
      obtain ⟨rfl, hy1, _⟩ := (hmem_U' x y).mp hu'
      obtain ⟨_, hp_r⟩ := mem_RegZone.mp hr; unfold RegZonePred at hp_r; dsimp at hp_r; omega
    have h22_D1 : (2, 2) ∈ (D \ U) ∪ U' := Finset.mem_union_left _ h22_sdiff
    have h12_D1 : (1, 2) ∈ (D \ U) ∪ U' := Finset.mem_union_left _ h12_sdiff
    have hbdry_B : ∀ w ∈ D \ U, (∃ u ∈ U, AdjG false w u) → ReachG false ((D \ U) ∪ U') w (2, 2) := by
      intro w hw ⟨⟨ux, uy⟩, huU, hadjG⟩
      have hadj := adjG_false.mp hadjG
      obtain ⟨hwD, hw_notU⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨rfl, huy1, huy2⟩ := (hmem_U ux uy).mp huU
      have hwg := hm.1.1 w hwD; unfold InGrid at hwg
      rcases w with ⟨wx, wy⟩; dsimp at hwg
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · omega
      · rw [show wx = 2 by omega, h2] at hwD; exact absurd hwD (hrun uy huy1 huy2).2
      · by_cases huy3 : uy = 3
        · rw [h1, show wy = 2 by omega]; exact reachG_of_adj h12_D1 h22_D1 (Or.inl (by unfold Adj1; dsimp; omega))
        · exfalso; exact hw_notU ((hmem_U wx wy).mpr ⟨h1, by omega, by omega⟩)
      · by_cases hlt : uy < y_end
        · exfalso; exact hw_notU ((hmem_U wx wy).mpr ⟨h1, by omega, by omega⟩)
        · rw [h1, show wy = y_end + 1 by omega] at hwD; exact absurd hwD hnot_1_y1
    have hr_w0 : ReachG false ((D \ U) ∪ U') w0 (2, 2) :=
      reachG_detour Finset.subset_union_left hbdry_B
        (hm.1.2.2.2 w0 (Finset.sdiff_subset hw0_sdiff) (2, 2) (Finset.sdiff_subset h22_sdiff))
        hw0_sdiff (fun _ => ReachG.refl h22_D1)
    have h2y1_D1 : (2, y_end + 1) ∈ (D \ U) ∪ U' :=
      Finset.mem_union_right _ ((hmem_U' 2 (y_end + 1)).mpr ⟨rfl, by omega, le_rfl⟩)
    have hr_2y1 : ReachG false ((D \ U) ∪ U') (2, y_end + 1) (2, 2) := by
      rcases hw0_link with rfl | hadj_w0
      · exact hr_w0
      · exact ReachG.step h2y1_D1 (Or.inl hadj_w0) hr_w0
    have hr_U' : ∀ v ∈ U', ReachG false ((D \ U) ∪ U') v (2, 2) := by
      rintro ⟨x, y⟩ hv; obtain ⟨rfl, hy1, hy2⟩ := (hmem_U' x y).mp hv
      exact reachG_trans (reachG_horiz (fun j hj1 hj2 =>
        Finset.mem_union_right _ ((hmem_U' 2 j).mpr ⟨rfl, by omega, by omega⟩))) hr_2y1
    have hswap := mcdsG_swap hm hU_sub hU'_card hU'_grid trivial
      (dom1_of_sdiff_union hm.1.2.1 (fun z hz hcov => by
        rcases hcov with hzU | ⟨⟨ux, uy⟩, huU, hadj⟩
        · rcases z with ⟨zx, zy⟩
          obtain ⟨rfl, hy1, hy2⟩ := (hmem_U zx zy).mp hzU
          by_cases hzy3 : zy = 3
          · subst hzy3; right; exact ⟨(1, 2), h12_D1, by unfold Adj1; dsimp; omega⟩
          · right; exact ⟨(2, zy), Finset.mem_union_right _ ((hmem_U' 2 zy).mpr ⟨rfl, by omega, by omega⟩),
              by unfold Adj1; dsimp; omega⟩
        · obtain ⟨rfl, huy1, huy2⟩ := (hmem_U ux uy).mp huU
          unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · by_cases huy3 : uy = 3
            · right; rw [← h1, ← h2, huy3]; exact ⟨(2, 2), h22_D1, by unfold Adj1; dsimp; omega⟩
            · left; rw [← h1, ← h2]
              exact Finset.mem_union_right _ ((hmem_U' 2 uy).mpr ⟨rfl, by omega, by omega⟩)
          · omega
          · right; rw [← h1, ← h2]
            exact ⟨(2, uy + 1), Finset.mem_union_right _ ((hmem_U' 2 (uy + 1)).mpr ⟨rfl, by omega, by omega⟩),
              by unfold Adj1; dsimp; omega⟩
          · by_cases huy3 : uy = 3
            · left; rw [← h1, show zy = 2 by omega]; exact h12_D1
            · by_cases huy4 : uy = 4
              · right; rw [← h1, show zy = 3 by omega]; exact ⟨(1, 2), h12_D1, by unfold Adj1; dsimp; omega⟩
              · right; rw [← h1]
                exact ⟨(2, zy), Finset.mem_union_right _ ((hmem_U' 2 zy).mpr ⟨rfl, by omega, by omega⟩),
                  by unfold Adj1; dsimp; omega⟩))
      h22_sdiff h22_D1 (ReachG.refl h22_D1) hr_U' hbdry_B
    have hagree1 : ∀ z ∈ RegZone M N 0 2 M, (z ∈ (D \ U) ∪ U' ↔ z ∈ D) := by
      intro z hz
      have hnU : z ∉ U := fun h => hU_notR z h hz
      have hnU' : z ∉ U' := fun h => hU'_notR z h hz
      simp [Finset.mem_union, Finset.mem_sdiff, hnU, hnU']
    have hq1 := qreg_02M_of_agree hq hagree1
    have h24_D1 : (2, 4) ∈ (D \ U) ∪ U' :=
      Finset.mem_union_right _ ((hmem_U' 2 4).mpr ⟨rfl, le_rfl, by omega⟩)
    obtain ⟨v_mob, b_v, f_v, hmob, hr_bv, hr_fv⟩ := mobile_on_L6 hM hN hswap.1.1 hq1 h24_D1
    have ha_er : (2, 2) ∈ ((D \ U) ∪ U').erase v_mob :=
      Finset.mem_erase.mpr ⟨fun h => hmob.2.1 (h ▸ mem_RegZone.mpr
        ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩), h22_D1⟩
    have hb_er : (2, 4) ∈ ((D \ U) ∪ U').erase v_mob := by
      by_cases heq : v_mob = (2, 4)
      · rw [heq] at hr_fv; exact absurd (reachG_right_mem hr_fv) (Finset.notMem_erase _ _)
      · exact Finset.mem_erase.mpr ⟨Ne.symm heq, h24_D1⟩
    have h23_notR : (2, 3) ∉ RegZone M N 0 2 M := by
      rw [mem_RegZone]; rintro ⟨_, hp_r⟩; unfold RegZonePred at hp_r; dsimp at hp_r; omega
    obtain ⟨hm2, hcard2, hagree2⟩ := apply_MV_pair hswap.1 hmob ⟨by omega, by omega, by omega, by omega⟩
      h23_notR trivial ha_er hb_er hr_bv hr_fv
      (by unfold Adj1; dsimp; omega) (by unfold Adj1; dsimp; omega)
    exact ⟨_, hm2, hcard2.trans hswap.2, qreg_02M_of_agree hq1 hagree2,
      Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩

lemma qreg_02M_to_swap_223 {M N : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hq : QReg M N false 0 2 M D) (h23 : (2, 3) ∈ D) :
    QReg N M false 2 2 3 (swap1 D) := by
  have hc1_not : ∀ y, 1 ≤ y → y ≤ M → (y, 1) ∉ D := by
    intro y hy1 hy2
    by_cases hyM : y = M
    · subst hyM; exact hq.q3 rfl
    · exact hq.q2 y hy1 (by omega)
  refine ⟨⟨hN, hM, le_rfl, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, le_rfl⟩))⟩,
    ?_, fun _ h1 h2 => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    ?_, ?_, fun h => by omega, fun h => by omega, ?_⟩
  · intro x hx1 hx2; have : x = 3 := by omega
    subst this; exact mem_swap1.mpr h23
  · intro _ y hy1 hy2
    simp only [show ¬ (5 ≤ 2) by decide, ↓reduceIte] at hy1
    exact mem_swap1.mpr (hq.q1 y (by omega) hy2)
  · intro _ y hy1 hy2
    simp only [show ¬ (5 ≤ 2) by decide, ↓reduceIte] at hy1
    rw [mem_swap1]; exact hc1_not y (by omega) hy2
  · intro _
    simp only [show ¬ (5 ≤ 2) by decide, ↓reduceIte]
    intro y hy1 hy2
    exact ⟨mem_swap1.mpr (hq.q1 y hy1 hy2), by rw [mem_swap1]; exact hc1_not y hy1 hy2⟩

-- ============================================================================
-- Section 3: step_L9, step_C9_qN3, step_C9_qN2, and step_corner_advance
-- ============================================================================

lemma step_L9 {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D) (hc : CornerReg M N p' q D)
    (hp'3 : p' + 3 ≤ M) (hq3 : q + 3 ≤ N) :
    (∃ D', MCDS1 M N D' ∧ D'.card = D.card ∧ QReg M N false p' (q + 3) (p' + 1) D') ∨
    (∃ D', MCDS1 N M D' ∧ D'.card = D.card ∧ QReg N M false q (p' + 3) (q + 1) D') := by
  by_cases h13 : (p' + 1, q + 3) ∈ D
  · exact Or.inl ⟨D, hm, rfl, cornerReg_to_qreg_if_mem hM hN hm hc hq3 h13⟩
  by_cases h31 : (p' + 3, q + 1) ∈ D
  · exact Or.inr ⟨swap1 D, mcds1_swap1 hm, card_swap1 D,
      cornerReg_to_qreg_if_mem hN hM (mcds1_swap1 hm) (cornerReg_swap hc) hp'3 (mem_swap1.mpr h31)⟩
  by_cases h12 : (p' + 1, q + 2) ∈ D
  · exact Or.inl (step_LT_col hM hN hm hc (by omega) hq3 h12 h13)
  by_cases h21 : (p' + 2, q + 1) ∈ D
  · obtain ⟨D', hm', hc', hq'⟩ := step_LT_col hN hM (mcds1_swap1 hm) (cornerReg_swap hc)
      (by omega) hp'3 (mem_swap1.mpr h21) (by rw [mem_swap1]; exact h31)
    exact Or.inr ⟨D', hm', hc'.trans (card_swap1 D), hq'⟩
  by_cases h23 : (p' + 2, q + 3) ∈ D
  · exact Or.inl (step_L9_mv hM hN hm hc (by omega) hq3 h23)
  -- Otherwise, domination/connectivity of (p' + 2, q + 2) forces (p' + 3, q + 2) in D!
  have hp'2 : 2 ≤ p' := hc.hp'_lo
  have hq2 : 2 ≤ q := hc.hq_lo
  have h32 : (p' + 3, q + 2) ∈ D := by
    by_cases h22 : (p' + 2, q + 2) ∈ D
    · obtain ⟨W, hne, hhead, hlast, hmem, hchain⟩ :=
        reachG_to_walkG (hm.1.2.2.2 (p' + 2, q + 2) h22 (p', q) (hc.c1 p' le_rfl (by omega)))
      cases W with
      | nil => contradiction
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst a
        cases t with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast; omega
        | cons u t' =>
          have hadj : Adj1 (p' + 2, q + 2) u := adjG_false.mp (by cases hchain with | cons_cons h _ => exact h)
          have huD : u ∈ D := hmem u (List.mem_cons_of_mem _ List.mem_cons_self)
          have hug := hm.1.1 u huD; unfold InGrid at hug
          rcases u with ⟨ux, uy⟩; dsimp at hug
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · rw [show ux = p' + 3 by omega, show uy = q + 2 by omega] at huD; exact huD
          · rw [show ux = p' + 1 by omega, ← h2] at huD; exact absurd huD h12
          · rw [← h1, show uy = q + 3 by omega] at huD; exact absurd huD h23
          · rw [← h1, show uy = q + 1 by omega] at huD; exact absurd huD h21
    · rcases hm.1.2.1 (p' + 2, q + 2) ⟨by omega, by omega, by omega, by omega⟩ with hm_in | ⟨u, huD, hadj⟩
      · exact absurd hm_in h22
      · have hug := hm.1.1 u huD; unfold InGrid at hug
        rcases u with ⟨ux, uy⟩; dsimp at hug
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · rw [show ux = p' + 1 by omega, h2] at huD; exact absurd huD h12
        · rw [show ux = p' + 3 by omega, h2] at huD; exact huD
        · rw [h1, show uy = q + 1 by omega] at huD; exact absurd huD h21
        · rw [h1, show uy = q + 3 by omega] at huD; exact absurd huD h23
  obtain ⟨D', hm', hc', hq'⟩ := step_L9_mv hN hM (mcds1_swap1 hm) (cornerReg_swap hc)
    (by omega) hp'3 (mem_swap1.mpr h32)
  exact Or.inr ⟨D', hm', hc'.trans (card_swap1 D), hq'⟩

-- Boundary C9 when q = N - 3 and p' + 4 <= M: directly produces CornerReg N M (N - 3) (p' + 3)!
lemma step_C9_qN3 {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D) (hc : CornerReg M N p' q D)
    (hp'4 : p' + 4 ≤ M) (hq_eq : q = N - 3) :
    ∃ D', MCDS1 N M D' ∧ D'.card = D.card ∧ CornerReg N M (N - 3) (p' + 3) D' := by
  have hp'2 : 2 ≤ p' := hc.hp'_lo
  have hq2 : 2 ≤ q := hc.hq_lo
  have hN5 : 5 ≤ N := by omega
  have hq3_eq : q + 3 = N := by omega
  rcases step_L9 hM hN hm hc (by omega) (by omega) with
    ⟨D1, hm1, hc1, hq1⟩ | ⟨D1, hm1, hc1, hq1⟩
  · -- QReg M N false p' N (p' + 1) D1: step twice via step_L4 to p' + 3, then 2-for-2 corner swap!
    rw [hq3_eq] at hq1
    obtain ⟨D2, hm2, hc2, hq2_reg⟩ := step_L4 (mcds1_iff_mcdsG_false.mp hm1) hq1 (by omega)
    obtain ⟨D3, hm3_g, hc3, hq3_reg⟩ := step_L4 hm2 hq2_reg (by omega)
    have hm3 : MCDS1 M N D3 := mcds1_iff_mcdsG_false.mpr hm3_g
    let U : Finset (ℕ × ℕ) := {(p' + 1, N), (p' + 2, N)}
    let U' : Finset (ℕ × ℕ) := {(p' + 3, N - 2), (p' + 3, N - 1)}
    have hp1N_D3 : (p' + 1, N) ∈ D3 := hq3_reg.q1 (p' + 1) le_rfl (by omega)
    have hp2N_D3 : (p' + 2, N) ∈ D3 := hq3_reg.q1 (p' + 2) (by omega) (by omega)
    have hp3N_D3 : (p' + 3, N) ∈ D3 := hq3_reg.q1 (p' + 3) (by omega) le_rfl
    have hU_sub : U ⊆ D3 := by
      intro z hz; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard : U'.card ≤ U.card := by
      refine le_trans (card2_le _ _) ?_
      rw [card2_eq (by intro h; injection h; omega)]
    have hU'_grid : ∀ z ∈ U', InGrid M N z := by
      intro z hz; simp only [U', Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩
    have hp3N_sdiff : (p' + 3, N) ∈ D3 \ U :=
      Finset.mem_sdiff.mpr ⟨hp3N_D3, by simp only [U, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega⟩
    have hp3N_D4 : (p' + 3, N) ∈ (D3 \ U) ∪ U' := Finset.mem_union_left _ hp3N_sdiff
    have hp3N1_D4 : (p' + 3, N - 1) ∈ (D3 \ U) ∪ U' := Finset.mem_union_right _ (by simp [U'])
    have hp3N2_D4 : (p' + 3, N - 2) ∈ (D3 \ U) ∪ U' := Finset.mem_union_right _ (by simp [U'])
    have hp'y_D4 : ∀ y, N - 3 ≤ y → y ≤ N → (p', y) ∈ (D3 \ U) ∪ U' := by
      intro y hy1 hy2
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq3_reg.q6 hp'2 y (by simp [hN5]; omega) hy2, ?_⟩)
      simp only [U, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have hcolN3_D4 : ∀ x, p' + 1 ≤ x → x ≤ M → (x, N - 3) ∈ (D3 \ U) ∪ U' := by
      intro x hx1 hx2
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq3_reg.q5 hN5 x hx1 hx2, ?_⟩)
      simp only [U, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have hr_p3N1 : ReachG false ((D3 \ U) ∪ U') (p' + 3, N - 1) (p' + 3, N) :=
      reachG_of_adj hp3N1_D4 hp3N_D4 (Or.inl (by unfold Adj1; dsimp; omega))
    have hr_p3N2 : ReachG false ((D3 \ U) ∪ U') (p' + 3, N - 2) (p' + 3, N) :=
      ReachG.step hp3N2_D4 (Or.inl (by unfold Adj1; dsimp; omega)) hr_p3N1
    have hswap := mcdsG_swap hm3 hU_sub hcard hU'_grid trivial
      (dom1_of_sdiff_union hm3.1.2.1 (fun z hz hcov => by
        rcases hcov with hzU | ⟨u, huU, hadj⟩
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hzU
          rcases hzU with rfl | rfl
          · right; exact ⟨(p', N), hp'y_D4 N (by omega) le_rfl, by unfold Adj1; dsimp; omega⟩
          · right; exact ⟨(p' + 3, N), hp3N_D4, by unfold Adj1; dsimp; omega⟩
        · unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
          rcases huU with rfl | rfl
          · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
            · right; rw [← h1, ← h2]; exact ⟨(p' + 3, N), hp3N_D4, by unfold Adj1; dsimp; omega⟩
            · left; rw [show zx = p' by omega, ← h2]; exact hp'y_D4 N (by omega) le_rfl
            · omega
            · right; rw [← h1, show zy = N - 1 by omega]
              exact ⟨(p', N - 1), hp'y_D4 (N - 1) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
          · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
            · left; rw [← h1, ← h2]; exact hp3N_D4
            · right; rw [show zx = p' + 1 by omega, ← h2]
              exact ⟨(p', N), hp'y_D4 N (by omega) le_rfl, by unfold Adj1; dsimp; omega⟩
            · omega
            · right; rw [← h1, show zy = N - 1 by omega]
              exact ⟨(p' + 3, N - 1), hp3N1_D4, by unfold Adj1; dsimp; omega⟩))
      hp3N_sdiff hp3N_D4 (ReachG.refl hp3N_D4)
      (fun v hv' => by
        simp only [U', Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl
        · exact hr_p3N2
        · exact hr_p3N1)
      (fun w hw ⟨u, huU, hadjG⟩ => by
        have hadj := adjG_false.mp hadjG
        obtain ⟨hwD3, hw_notU⟩ := Finset.mem_sdiff.mp hw
        have hwg := hm3.1.1 w hwD3; unfold InGrid at hwg
        rcases w with ⟨wx, wy⟩; dsimp at hwg
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
        rcases huU with rfl | rfl
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · rw [show wx = p' by omega, h2]
            have hr1 : ReachG false ((D3 \ U) ∪ U') (p', N) (p', N - 3) :=
              reachG_horiz (fun j hj1 hj2 => hp'y_D4 j (by omega) (by omega))
            have hr2 : ReachG false ((D3 \ U) ∪ U') (p', N - 3) (p' + 3, N - 3) :=
              reachG_vert (fun i hi1 hi2 => by
                by_cases hip : i = p'
                · subst hip; exact hp'y_D4 (N - 3) le_rfl (by omega)
                · exact hcolN3_D4 i (by omega) (by omega))
            exact reachG_trans hr1 (reachG_trans hr2
              (ReachG.step (hcolN3_D4 (p' + 3) (by omega) (by omega))
                (Or.inl (by unfold Adj1; dsimp; omega)) hr_p3N2))
          · exfalso; apply hw_notU; simp [U, show wx = p' + 2 by omega, h2]
          · rw [h1, show wy = N - 1 by omega] at hwD3
            exact absurd hwD3 (hq3_reg.q2 (p' + 1) le_rfl (by omega))
          · omega
        · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · exfalso; apply hw_notU; simp [U, show wx = p' + 1 by omega, h2]
          · rw [show wx = p' + 3 by omega, h2]; exact ReachG.refl hp3N_D4
          · rw [h1, show wy = N - 1 by omega] at hwD3
            exact absurd hwD3 (hq3_reg.q2 (p' + 2) (by omega) (by omega))
          · omega)
    let D4 := (D3 \ U) ∪ U'
    refine ⟨swap1 D4, mcds1_swap1 hswap.1,
      (card_swap1 D4).trans (hswap.2.trans (hc3.trans (hc2.trans hc1))), ?_⟩
    -- Prove CornerReg N M (N - 3) (p' + 3) (swap1 D4):
    have hp'_mod : (p' - 2) % 3 = 0 := hc.hp'_mod
    have hq_mod : (q - 2) % 3 = 0 := hc.hq_mod
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy1 hy2; rw [mem_swap1]; dsimp
      have hy_cases : y = N - 3 ∨ y = N - 2 ∨ y = N - 1 ∨ y = N := by omega
      rcases hy_cases with rfl | rfl | rfl | rfl
      · exact hcolN3_D4 (p' + 3) (by omega) (by omega)
      · exact hp3N2_D4
      · exact hp3N1_D4
      · exact hp3N_D4
    · intro x hx1 hx2; rw [mem_swap1]; dsimp
      exact hcolN3_D4 x (by omega) hx2
    · intro y hy1 hy2; rw [mem_swap1]; dsimp
      have hy_cases : y = N - 2 ∨ y = N - 1 ∨ y = N := by omega
      rcases hy_cases with rfl | rfl | rfl
      · intro hm_in
        rcases Finset.mem_union.mp hm_in with hm1 | hm2
        · exact hq3_reg.q4 hN5 (p' + 2) (by omega) (by omega) (Finset.sdiff_subset hm1)
        · simp only [U', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm2; omega
      · intro hm_in
        rcases Finset.mem_union.mp hm_in with hm1 | hm2
        · exact hq3_reg.q2 (p' + 2) (by omega) (by omega) (Finset.sdiff_subset hm1)
        · simp only [U', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm2; omega
      · intro hm_in
        rcases Finset.mem_union.mp hm_in with hm1 | hm2
        · exact (Finset.mem_sdiff.mp hm1).2 (by simp [U])
        · simp only [U', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm2; omega
    · intro x hx1 hx2; rw [mem_swap1]; dsimp
      intro hm_in
      rcases Finset.mem_union.mp hm_in with hm1 | hm2
      · exact hq3_reg.q8 hN5 x (by omega) hx2 (Finset.sdiff_subset hm1)
      · simp only [U', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm2; omega
    · -- Cardinality check:
      have hswap_filt : ((swap1 D4).filter (fun z => z.1 ≤ N - 3 ∨ z.2 ≤ p' + 3)).card =
          (D4.filter (fun z => z.1 ≤ p' + 3 ∨ z.2 ≤ N - 3)).card := by
        have heq : (swap1 D4).filter (fun z => z.1 ≤ N - 3 ∨ z.2 ≤ p' + 3) =
            (D4.filter (fun z => z.1 ≤ p' + 3 ∨ z.2 ≤ N - 3)).image Prod.swap := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, mem_swap1, Finset.mem_image, Prod.swap]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨(b, a), ⟨h1, h2.symm⟩, rfl⟩
          · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, hp⟩
            injection hp with ha hb; subst ha; subst hb; exact ⟨h1, h2.symm⟩
        rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
      rw [hswap_filt]
      let S_old := D3.filter (fun z => z.1 ≤ p' ∨ z.2 ≤ N - 3)
      let S_new : Finset (ℕ × ℕ) := {(p' + 3, N - 2), (p' + 3, N - 1), (p' + 3, N)}
      have hdisj : Disjoint S_old S_new := by
        rw [Finset.disjoint_left]; intro z h1 h2
        obtain ⟨_, hle⟩ := Finset.mem_filter.mp h1
        simp only [S_new, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl <;> (dsimp at hle; omega)
      have hdecomp : D4.filter (fun z => z.1 ≤ p' + 3 ∨ z.2 ≤ N - 3) = S_old ∪ S_new := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_union, S_old]
        constructor
        · rintro ⟨hD4, hle⟩
          have hg4 := hswap.1.1.1 (x, y) hD4; unfold InGrid at hg4; dsimp at hg4 hle
          by_cases hold : x ≤ p' ∨ y ≤ N - 3
          · left; refine ⟨?_, hold⟩
            rcases Finset.mem_union.mp hD4 with hm1 | hm2
            · exact Finset.sdiff_subset hm1
            · simp only [U', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm2; omega
          · right
            have hxp : p' + 1 ≤ x ∧ x ≤ p' + 3 := by omega
            have hyn : y = N - 2 ∨ y = N - 1 ∨ y = N := by omega
            rcases hyn with rfl | rfl | rfl
            · rcases Finset.mem_union.mp hD4 with hm1 | hm2
              · exact absurd (Finset.sdiff_subset hm1) (hq3_reg.q4 hN5 x hxp.1 hxp.2)
              · simp only [U', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm2
                simp [S_new, show x = p' + 3 by omega]
            · by_cases hx3 : x = p' + 3
              · simp [S_new, hx3]
              · rcases Finset.mem_union.mp hD4 with hm1 | hm2
                · exact absurd (Finset.sdiff_subset hm1) (hq3_reg.q2 x hxp.1 (by omega))
                · simp only [U', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm2; omega
            · by_cases hx3 : x = p' + 3
              · simp [S_new, hx3]
              · rcases Finset.mem_union.mp hD4 with hm1 | hm2
                · exfalso; apply (Finset.mem_sdiff.mp hm1).2
                  have h12 : x = p' + 1 ∨ x = p' + 2 := by omega
                  rcases h12 with rfl | rfl <;> simp [U]
                · simp only [U', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm2; omega
        · rintro (⟨hD3, hold⟩ | hnew)
          · refine ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hD3, ?_⟩), by omega⟩
            simp only [U, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
          · simp only [S_new, Finset.mem_insert, Finset.mem_singleton] at hnew
            rcases hnew with h | h | h <;> injection h with hx hy <;> subst hx <;> subst hy
            · exact ⟨hp3N2_D4, Or.inl le_rfl⟩
            · exact ⟨hp3N1_D4, Or.inl le_rfl⟩
            · exact ⟨hp3N_D4, Or.inl le_rfl⟩
      rw [hdecomp, Finset.card_union_of_disjoint hdisj]
      have hcard_old := hq3_reg.q_card hp'2
      simp only [hN5, ↓reduceIte] at hcard_old
      have hcard_new : S_new.card = 3 := card3_eq
        (by intro h; injection h; omega) (by intro h; injection h; omega) (by intro h; injection h; omega)
      rw [hcard_old, hcard_new]
      let a_p := (p' - 2) / 3
      let b_q := (N - 5) / 3
      have hb_eq : (N - 3 - 2) / 3 = b_q := by dsimp [b_q]; omega
      have ha_eq : (p' + 3 - 2) / 3 = a_p + 1 := by dsimp [a_p]; omega
      have h3b : 3 * b_q + 2 = N - 3 := by dsimp [b_q]; omega
      have h3a : 3 * (a_p + 1) + 2 ≤ M := by dsimp [a_p]; omega
      change K_rect M N a_p b_q + 3 = K_rect N M ((N - 3 - 2) / 3) ((p' + 3 - 2) / 3)
      rw [hb_eq, ha_eq, K_rect_step_b (by omega) h3a, K_rect_symm M N a_p b_q, h3b]; omega
  · -- Right branch of step_L9: QReg N M false q (p' + 3) (q + 1) D1, run_L4_to_M -> CornerReg!
    obtain ⟨D2, hm2_g, hc2, hq2_reg⟩ := run_L4_to_M (mcds1_iff_mcdsG_false.mp hm1) hq1
    have hm2 : MCDS1 N M D2 := mcds1_iff_mcdsG_false.mpr hm2_g
    rw [hq_eq] at hq2_reg
    exact ⟨D2, hm2, hc2.trans hc1, qreg_to_cornerReg hm2.1.1 hq2_reg (by omega) (by omega)⟩

-- Boundary C9 when q = N - 2 and p' + 4 <= M: produces CornerReg N M (N - 2) (p' + 3)!
lemma step_C9_qN2 {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D) (hc : CornerReg M N p' q D)
    (hp'4 : p' + 4 ≤ M) (hq_eq : q = N - 2) :
    ∃ D', MCDS1 N M D' ∧ D'.card = D.card ∧ CornerReg N M (N - 2) (p' + 3) D' := by
  have hp'2 : 2 ≤ p' := hc.hp'_lo
  have hq2 : 2 ≤ q := hc.hq_lo
  let D_sw := swap1 D
  have hm_sw : MCDS1 N M D_sw := mcds1_swap1 hm
  have hc_sw : CornerReg N M (N - 2) p' D_sw := by rw [← hq_eq]; exact cornerReg_swap hc
  -- Obtain QReg N M false (N - 2) (p' + 3) (N - 1) D1:
  have hq_mid : ∃ D1, MCDS1 N M D1 ∧ D1.card = D.card ∧ QReg N M false (N - 2) (p' + 3) (N - 1) D1 := by
    rw [show N - 1 = (N - 2) + 1 by omega]
    by_cases h13 : (N - 2 + 1, p' + 3) ∈ D_sw
    · exact ⟨D_sw, hm_sw, card_swap1 D, cornerReg_to_qreg_if_mem hN hM hm_sw hc_sw (by omega) h13⟩
    by_cases h12 : (N - 2 + 1, p' + 2) ∈ D_sw
    · obtain ⟨D1, hm1, hc1, hq1⟩ := step_LT_col hN hM hm_sw hc_sw (by omega) (by omega) h12 h13
      exact ⟨D1, hm1, hc1.trans (card_swap1 D), hq1⟩
    by_cases hN_p1 : (N, p' + 1) ∈ D_sw
    · -- Swap (N, p' + 1) -> (N - 1, p' + 2), then step_LT_col!
      let U : Finset (ℕ × ℕ) := {(N, p' + 1)}
      let U' : Finset (ℕ × ℕ) := {(N - 1, p' + 2)}
      have hanc_sdiff : (N - 2, p' + 2) ∈ D_sw \ U :=
        Finset.mem_sdiff.mpr ⟨hc_sw.c2 (p' + 2) (by omega) (by omega),
          by simp only [U, Finset.mem_singleton, Prod.mk.injEq]; omega⟩
      have hanc_D1 : (N - 2, p' + 2) ∈ (D_sw \ U) ∪ U' := Finset.mem_union_left _ hanc_sdiff
      have hmid_D1 : (N - 1, p' + 2) ∈ (D_sw \ U) ∪ U' := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hNp'_D1 : (N, p') ∈ (D_sw \ U) ∪ U' :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc_sw.c1 N (by omega) le_rfl,
          by simp only [U, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
      have hr1p1_D1 : (N - 2, p' + 1) ∈ (D_sw \ U) ∪ U' :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc_sw.c2 (p' + 1) (by omega) (by omega),
          by simp only [U, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
      have hswap := mcdsG_swap hm_sw (Finset.singleton_subset_iff.mpr hN_p1) (by simp [U'])
        (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨by omega, by omega, by omega, by omega⟩)
        trivial
        (dom1_of_sdiff_union hm_sw.1.2.1 (fun z hz hcov => by
          rcases hcov with hzU | ⟨u, huU, hadj⟩
          · rw [Finset.mem_singleton.mp hzU]
            right; exact ⟨(N, p'), hNp'_D1, by unfold Adj1; dsimp; omega⟩
          · rw [Finset.mem_singleton.mp huU] at hadj
            unfold InGrid at hz; rcases z with ⟨zx, zy⟩; dsimp at hz
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
            · omega
            · right; rw [show zx = N - 1 by omega, ← h2]
              exact ⟨(N - 2, p' + 1), hr1p1_D1, by unfold Adj1; dsimp; omega⟩
            · right; rw [← h1, ← h2]
              exact ⟨(N - 1, p' + 2), hmid_D1, by unfold Adj1; dsimp; omega⟩
            · left; rw [← h1, show zy = p' by omega]; exact hNp'_D1))
        hanc_sdiff hanc_D1 (ReachG.refl hanc_D1)
        (fun v hv' => by
          rw [Finset.mem_singleton.mp hv']
          exact reachG_of_adj hmid_D1 hanc_D1 (Or.inl (by unfold Adj1; dsimp; omega)))
        (fun w hw ⟨u, huU, hadjG⟩ => by
          rw [Finset.mem_singleton.mp huU] at hadjG
          have hadj := adjG_false.mp hadjG
          have hw_D1 : w ∈ (D_sw \ U) ∪ U' := Finset.mem_union_left _ hw
          have hwg := hm_sw.1.1 w (Finset.sdiff_subset hw); unfold InGrid at hwg
          rcases w with ⟨wx, wy⟩; dsimp at hwg
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · rw [show wx = N - 1 by omega, h2] at hw_D1 ⊢
            exact ReachG.step hw_D1 (Or.inl (by unfold Adj1; dsimp; omega))
              (reachG_of_adj hr1p1_D1 hanc_D1 (Or.inl (by unfold Adj1; dsimp; omega)))
          · omega
          · rw [h1, show wy = p' by omega] at hw_D1 ⊢
            have hN1p' : (N - 1, p') ∈ (D_sw \ U) ∪ U' :=
              Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc_sw.c1 (N - 1) (by omega) (by omega),
                by simp only [U, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
            have hN2p' : (N - 2, p') ∈ (D_sw \ U) ∪ U' :=
              Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc_sw.c1 (N - 2) le_rfl (by omega),
                by simp only [U, Finset.mem_singleton, Prod.mk.injEq]; omega⟩)
            exact ReachG.step hw_D1 (Or.inl (by unfold Adj1; dsimp; omega))
              (ReachG.step hN1p' (Or.inl (by unfold Adj1; dsimp; omega))
                (ReachG.step hN2p' (Or.inl (by unfold Adj1; dsimp; omega))
                  (reachG_of_adj hr1p1_D1 hanc_D1 (Or.inl (by unfold Adj1; dsimp; omega)))))
          · rw [h1, show wy = p' + 2 by omega] at hw_D1 ⊢
            exact ReachG.step hw_D1 (Or.inl (by unfold Adj1; dsimp; omega))
              (reachG_of_adj hmid_D1 hanc_D1 (Or.inl (by unfold Adj1; dsimp; omega))))
      have hagree : ∀ z ∈ CornerZone N M (N - 2) p', (z ∈ (D_sw \ U) ∪ U' ↔ z ∈ D_sw) := by
        intro z hz; obtain ⟨_, hle⟩ := mem_CornerZone.mp hz
        have hnU : z ∉ U := by simp only [U, Finset.mem_singleton]; rintro rfl; dsimp at hle; omega
        have hnU' : z ∉ U' := by simp only [U', Finset.mem_singleton]; rintro rfl; dsimp at hle; omega
        simp [Finset.mem_union, Finset.mem_sdiff, hnU, hnU']
      have hc1 := cornerReg_of_agree hm_sw.1.1 hswap.1.1.1 hc_sw hagree
      have hnot13_D1 : (N - 2 + 1, p' + 3) ∉ (D_sw \ U) ∪ U' := by
        rintro hm_in
        rcases Finset.mem_union.mp hm_in with hm1 | hm2
        · exact h13 (Finset.sdiff_subset hm1)
        · simp only [U', Finset.mem_singleton, Prod.mk.injEq] at hm2; omega
      obtain ⟨D2, hm2, hc2, hq2_out⟩ := step_LT_col hN hM hswap.1 hc1 (by omega) (by omega)
        (by rw [show N - 2 + 1 = N - 1 by omega]; exact hmid_D1) hnot13_D1
      exact ⟨D2, hm2, hc2.trans (hswap.2.trans (card_swap1 D)), hq2_out⟩
    · -- Domination/connectivity of (N, p' + 2) forces (N, p' + 3) in D_sw!
      have hN_p3 : (N - 2 + 2, p' + 3) ∈ D_sw := by
        rw [show N - 2 + 2 = N by omega]
        by_cases hNp2 : (N, p' + 2) ∈ D_sw
        · obtain ⟨W, hne, hhead, hlast, hmem, hchain⟩ :=
            reachG_to_walkG (hm_sw.1.2.2.2 (N, p' + 2) hNp2 (N - 2, p') (hc_sw.c1 (N - 2) le_rfl (by omega)))
          cases W with
          | nil => contradiction
          | cons a t =>
            simp only [List.head?_cons, Option.some.injEq] at hhead; subst a
            cases t with
            | nil => simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast; omega
            | cons u t' =>
              have hadj : Adj1 (N, p' + 2) u := adjG_false.mp (by cases hchain with | cons_cons h _ => exact h)
              have huD : u ∈ D_sw := hmem u (List.mem_cons_of_mem _ List.mem_cons_self)
              have hug := hm_sw.1.1 u huD; unfold InGrid at hug
              rcases u with ⟨ux, uy⟩; dsimp at hug
              rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
              · omega
              · rw [show ux = N - 2 + 1 by omega, ← h2] at huD; exact absurd huD h12
              · rw [show ux = N by omega, show uy = p' + 3 by omega] at huD; exact huD
              · rw [← h1, show uy = p' + 1 by omega] at huD; exact absurd huD hN_p1
        · rcases hm_sw.1.2.1 (N, p' + 2) ⟨by omega, le_rfl, by omega, by omega⟩ with hm_in | ⟨u, huD, hadj⟩
          · exact absurd hm_in hNp2
          · have hug := hm_sw.1.1 u huD; unfold InGrid at hug
            rcases u with ⟨ux, uy⟩; dsimp at hug
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
            · rw [show ux = N - 2 + 1 by omega, h2] at huD; exact absurd huD h12
            · omega
            · rw [h1, show uy = p' + 1 by omega] at huD; exact absurd huD hN_p1
            · rw [show ux = N by omega, show uy = p' + 3 by omega] at huD; exact huD
      obtain ⟨D1, hm1, hc1, hq1⟩ := step_L9_mv hN hM hm_sw hc_sw (by omega) (by omega) hN_p3
      exact ⟨D1, hm1, hc1.trans (card_swap1 D), hq1⟩
  obtain ⟨D1, hm1, hc1, hq1⟩ := hq_mid
  obtain ⟨D2, hm2_g, hc2, hq2_reg⟩ := step_L4 (mcds1_iff_mcdsG_false.mp hm1) hq1 (by omega)
  have hm2 : MCDS1 N M D2 := mcds1_iff_mcdsG_false.mpr hm2_g
  rw [show N - 1 + 1 = N by omega] at hq2_reg
  exact ⟨D2, hm2, hc2.trans hc1, qreg_to_cornerReg hm2.1.1 hq2_reg (by omega) (by omega)⟩

-- Combined non-terminal CornerReg advance: increases p' + q by 3 while preserving M + N and gamma_rect!
lemma step_corner_advance {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D) (hc : CornerReg M N p' q D)
    (hnonterm : ¬ (p' = M - 1 ∨ q = N - 1 ∨ (M - 3 ≤ p' ∧ p' ≤ M - 2 ∧ N - 3 ≤ q ∧ q ≤ N - 2))) :
    ∃ M1 N1 p1' q1 D',
      ((M1 = M ∧ N1 = N) ∨ (M1 = N ∧ N1 = M)) ∧
      MCDS1 M1 N1 D' ∧ D'.card = D.card ∧
      CornerReg M1 N1 p1' q1 D' ∧ p1' + q1 = p' + q + 3 := by
  have hp'hi : p' ≤ M - 1 := hc.hp'_hi
  have hqhi : q ≤ N - 1 := hc.hq_hi
  by_cases hp'4 : p' + 4 ≤ M
  · by_cases hq4 : q + 4 ≤ N
    · rcases step_L9 hM hN hm hc (by omega) (by omega) with
        ⟨D1, hm1, hc1, hq1⟩ | ⟨D1, hm1, hc1, hq1⟩
      · obtain ⟨D2, hm2_g, hc2, hq2_reg⟩ := run_L4_to_M (mcds1_iff_mcdsG_false.mp hm1) hq1
        have hm2 := mcds1_iff_mcdsG_false.mpr hm2_g
        exact ⟨M, N, p', q + 3, D2, Or.inl ⟨rfl, rfl⟩, hm2, hc2.trans hc1,
          qreg_to_cornerReg hm2.1.1 hq2_reg hc.hp'_lo (by omega), by omega⟩
      · obtain ⟨D2, hm2_g, hc2, hq2_reg⟩ := run_L4_to_M (mcds1_iff_mcdsG_false.mp hm1) hq1
        have hm2 := mcds1_iff_mcdsG_false.mpr hm2_g
        exact ⟨N, M, q, p' + 3, D2, Or.inr ⟨rfl, rfl⟩, hm2, hc2.trans hc1,
          qreg_to_cornerReg hm2.1.1 hq2_reg hc.hq_lo (by omega), by omega⟩
    · have hq_cases : q = N - 3 ∨ q = N - 2 := by omega
      rcases hq_cases with hq_eq | hq_eq
      · obtain ⟨D', hm', hc', hcr'⟩ := step_C9_qN3 hM hN hm hc hp'4 hq_eq
        exact ⟨N, M, N - 3, p' + 3, D', Or.inr ⟨rfl, rfl⟩, hm', hc', hcr', by omega⟩
      · obtain ⟨D', hm', hc', hcr'⟩ := step_C9_qN2 hM hN hm hc hp'4 hq_eq
        exact ⟨N, M, N - 2, p' + 3, D', Or.inr ⟨rfl, rfl⟩, hm', hc', hcr', by omega⟩
  · have hq4 : q + 4 ≤ N := by omega
    have hp'_cases : p' = M - 3 ∨ p' = M - 2 := by omega
    rcases hp'_cases with hp'_eq | hp'_eq
    · obtain ⟨D', hm', hc', hcr'⟩ := step_C9_qN3 hN hM (mcds1_swap1 hm) (cornerReg_swap hc) hq4 hp'_eq
      exact ⟨M, N, M - 3, q + 3, D', Or.inl ⟨rfl, rfl⟩, hm', hc'.trans (card_swap1 D), hcr', by omega⟩
    · obtain ⟨D', hm', hc', hcr'⟩ := step_C9_qN2 hN hM (mcds1_swap1 hm) (cornerReg_swap hc) hq4 hp'_eq
      exact ⟨M, N, M - 2, q + 3, D', Or.inl ⟨rfl, rfl⟩, hm', hc'.trans (card_swap1 D), hcr', by omega⟩

-- ============================================================================
-- Section 4: Terminal CornerReg Lower Bound (case_3_4_lb & cornerReg_loop_lb)
-- ============================================================================

lemma case_3_4_lb {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hcds : CDS1 M N D) (hc : CornerReg M N p' q D)
    (hterm : p' = M - 1 ∨ q = N - 1 ∨ (M - 3 ≤ p' ∧ p' ≤ M - 2 ∧ N - 3 ≤ q ∧ q ≤ N - 2)) :
    gamma_rect M N ≤ D.card := by
  let CZ := D.filter (fun z => z.1 ≤ p' ∨ z.2 ≤ q)
  let Rem := D.filter (fun z => p' + 1 ≤ z.1 ∧ q + 1 ≤ z.2)
  have hdisj : Disjoint CZ Rem := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨_, hle⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hge⟩ := Finset.mem_filter.mp h2
    omega
  have hu : D = CZ ∪ Rem := by
    ext z; simp only [CZ, Rem, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz; by_cases h : z.1 ≤ p' ∨ z.2 ≤ q
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, by omega⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  let a := (p' - 2) / 3
  let b := (q - 2) / 3
  have hp'2 : 2 ≤ p' := hc.hp'_lo
  have hq2 : 2 ≤ q := hc.hq_lo
  have hp'_mod : (p' - 2) % 3 = 0 := hc.hp'_mod
  have hq_mod : (q - 2) % 3 = 0 := hc.hq_mod
  have h3a : 3 * a + 2 = p' := by dsimp [a]; omega
  have h3b : 3 * b + 2 = q := by dsimp [b]; omega
  have hD_card : D.card = K_rect M N a b + Rem.card := by
    conv_lhs => rw [hu]
    rw [Finset.card_union_of_disjoint hdisj, hc.c5]
  rcases hterm with hp'_last | hq_last | ⟨hp'1, hp'2_le, hq1, hq2_le⟩
  · have := gamma_rect_le_of_p'_last hM hN (h3a.trans hp'_last) (h3b.trans_le hc.hq_hi)
    omega
  · have := gamma_rect_le_of_q_last hM hN (h3a.trans_le hc.hp'_hi) (h3b.trans hq_last)
    omega
  · have hcorn := gamma_rect_le_of_corner (a := a) (b := b) hM hN (by omega) (by omega) (by omega) (by omega)
    rw [h3a, h3b] at hcorn
    -- Domination of (M, N) gives v in {(M, N), (M - 1, N), (M, N - 1)} cap D subset Rem:
    have hv_ex : ∃ v ∈ Rem, v = (M, N) ∨ v = (M - 1, N) ∨ v = (M, N - 1) := by
      rcases hcds.2.1 (M, N) ⟨by omega, le_rfl, by omega, le_rfl⟩ with hm_in | ⟨v, hvD, hadj⟩
      · exact ⟨(M, N), Finset.mem_filter.mpr ⟨hm_in, by omega, by omega⟩, Or.inl rfl⟩
      · have hvg := hcds.1 v hvD; unfold InGrid at hvg
        rcases v with ⟨vx, vy⟩; dsimp at hvg
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · refine ⟨(vx, vy), Finset.mem_filter.mpr ⟨hvD, by dsimp; omega, by dsimp; omega⟩,
            Or.inr (Or.inl (Prod.ext (by omega) h2))⟩
        · omega
        · refine ⟨(vx, vy), Finset.mem_filter.mpr ⟨hvD, by dsimp; omega, by dsimp; omega⟩,
            Or.inr (Or.inr (Prod.ext h1 (by omega)))⟩
        · omega
    obtain ⟨v, hv_Rem, hv_cases⟩ := hv_ex
    -- Helper: first step of walk in D from z != (p', q) to (p', q) gives u in D with Adj1 z u
    have hstep_D : ∀ z ∈ D, z ≠ (p', q) → ∃ u ∈ D, Adj1 z u := by
      intro z hzD hzne
      obtain ⟨W, hne, hhead, hlast, hmem, hchain⟩ :=
        reachG_to_walkG (hcds.2.2.2 z hzD (p', q) (hc.c1 p' le_rfl (by omega)))
      cases W with
      | nil => contradiction
      | cons w0 t =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst w0
        cases t with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlast; exact absurd hlast hzne
        | cons u t' =>
          exact ⟨u, hmem u (List.mem_cons_of_mem _ List.mem_cons_self),
            adjG_false.mp (by cases hchain with | cons_cons h _ => exact h)⟩
    by_cases h22 : M - p' = 2 ∧ N - q = 2
    · rw [if_pos h22] at hcorn
      have h1 : 1 ≤ Rem.card := Finset.card_pos.mpr ⟨v, hv_Rem⟩
      omega
    · rw [if_neg h22] at hcorn
      by_cases h33 : M - p' = 3 ∧ N - q = 3
      · rw [if_pos h33] at hcorn
        -- p' = M - 3, q = N - 3: need 3 <= Rem.card!
        have hvD : v ∈ D := (Finset.mem_filter.mp hv_Rem).1
        have hv_coords : M - 1 ≤ v.1 ∧ N - 1 ≤ v.2 := by
          rcases hv_cases with rfl | rfl | rfl <;> (dsimp; omega)
        obtain ⟨u, huD, hadj_vu⟩ := hstep_D v hvD (by intro h; rw [h] at hv_coords; dsimp at hv_coords; omega)
        have hu_ne_v : u ≠ v := (adj1_ne hadj_vu).symm
        have hu_Rem : u ∈ Rem := by
          refine Finset.mem_filter.mpr ⟨huD, ?_⟩
          rcases hadj_vu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> omega
        -- Show Rem cannot be subset of {v, u}:
        have hex_w : ∃ w ∈ Rem, w ≠ v ∧ w ≠ u := by
          by_contra hno_w; push Not at hno_w
          have hu_hi : M - 1 ≤ u.1 ∧ N - 1 ≤ u.2 := by
            have hug := hcds.1 u huD; unfold InGrid at hug
            rcases hv_cases with rfl | rfl | rfl
            · rcases u with ⟨ux, uy⟩; dsimp at hug hadj_vu ⊢
              rcases hadj_vu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> omega
            · -- v = (M - 1, N): check domination of (M, N - 1)
              rcases hcds.2.1 (M, N - 1) ⟨by omega, le_rfl, by omega, by omega⟩ with hm_in | ⟨z, hzD, hadj_z⟩
              · have hz_Rem : (M, N - 1) ∈ Rem := Finset.mem_filter.mpr ⟨hm_in, by omega, by omega⟩
                have hzu : (M, N - 1) = u := hno_w _ hz_Rem (by intro h; injection h; omega)
                rw [← hzu] at hadj_vu; unfold Adj1 at hadj_vu; dsimp at hadj_vu; omega
              · have hzg := hcds.1 z hzD; unfold InGrid at hzg
                have hz_Rem : z ∈ Rem := by
                  refine Finset.mem_filter.mpr ⟨hzD, ?_⟩
                  rcases hadj_z with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
                have hzne_v : z ≠ (M - 1, N) := by
                  intro h; rw [h] at hadj_z; unfold Adj1 at hadj_z; dsimp at hadj_z; omega
                have hzu : z = u := hno_w z hz_Rem hzne_v
                rw [← hzu] at hadj_vu ⊢
                rcases z with ⟨zx, zy⟩; dsimp at hzg hadj_z hadj_vu ⊢
                rcases hadj_z with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;>
                  (rcases hadj_vu with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g2, g1⟩ | ⟨g2, g1⟩ <;> omega)
            · -- v = (M, N - 1): check domination of (M - 1, N)
              rcases hcds.2.1 (M - 1, N) ⟨by omega, by omega, by omega, le_rfl⟩ with hm_in | ⟨z, hzD, hadj_z⟩
              · have hz_Rem : (M - 1, N) ∈ Rem := Finset.mem_filter.mpr ⟨hm_in, by omega, by omega⟩
                have hzu : (M - 1, N) = u := hno_w _ hz_Rem (by intro h; injection h; omega)
                rw [← hzu] at hadj_vu; unfold Adj1 at hadj_vu; dsimp at hadj_vu; omega
              · have hzg := hcds.1 z hzD; unfold InGrid at hzg
                have hz_Rem : z ∈ Rem := by
                  refine Finset.mem_filter.mpr ⟨hzD, ?_⟩
                  rcases hadj_z with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
                have hzne_v : z ≠ (M, N - 1) := by
                  intro h; rw [h] at hadj_z; unfold Adj1 at hadj_z; dsimp at hadj_z; omega
                have hzu : z = u := hno_w z hz_Rem hzne_v
                rw [← hzu] at hadj_vu ⊢
                rcases z with ⟨zx, zy⟩; dsimp at hzg hadj_z hadj_vu ⊢
                rcases hadj_z with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;>
                  (rcases hadj_vu with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g2, g1⟩ | ⟨g2, g1⟩ <;> omega)
          -- Now both v and u have x >= M - 1 and y >= N - 1, so Rem has NO edge to D \ Rem!
          have hpq_not_Rem : (p', q) ∉ Rem := by simp only [Rem, Finset.mem_filter]; omega
          obtain ⟨a_in, ha_Rem, b_out, hb_out, hadj_ab⟩ :=
            reach1_step_outside (hcds.2.2.2 v hvD (p', q) (hc.c1 p' le_rfl (by omega))) hv_Rem hpq_not_Rem
          have ha_hi : M - 1 ≤ a_in.1 ∧ N - 1 ≤ a_in.2 := by
            by_cases hav : a_in = v
            · rwa [hav]
            · rw [hno_w a_in ha_Rem hav]; exact hu_hi
          have hb_lo : b_out.1 ≤ p' ∨ b_out.2 ≤ q := by
            obtain ⟨hbD, hb_nR⟩ := Finset.mem_sdiff.mp hb_out
            by_contra hgt; exact hb_nR (Finset.mem_filter.mpr ⟨hbD, by omega⟩)
          rcases hadj_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> omega
        obtain ⟨w, hw_Rem, hw_nv, hw_nu⟩ := hex_w
        have hsub3 : ({v, u, w} : Finset (ℕ × ℕ)) ⊆ Rem := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hc3 : ({v, u, w} : Finset (ℕ × ℕ)).card = 3 :=
          card3_eq (Ne.symm hu_ne_v) (Ne.symm hw_nv) (Ne.symm hw_nu)
        have h3_le : 3 ≤ Rem.card := hc3 ▸ Finset.card_le_card hsub3
        omega
      · rw [if_neg h33] at hcorn
        -- (2, 3) or (3, 2): need 2 <= Rem.card!
        have hvD : v ∈ D := (Finset.mem_filter.mp hv_Rem).1
        have hex_u : ∃ u ∈ Rem, u ≠ v := by
          by_cases hp'M2 : M - p' = 2
          · have hqN3 : N - q = 3 := by omega
            rcases hv_cases with rfl | rfl | rfl
            · obtain ⟨u, huD, hadj⟩ := hstep_D (M, N) hvD (by intro h; injection h; omega)
              refine ⟨u, Finset.mem_filter.mpr ⟨huD, ?_⟩, (adj1_ne hadj).symm⟩
              rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
            · rcases hcds.2.1 (M, N - 1) ⟨by omega, le_rfl, by omega, by omega⟩ with hm_in | ⟨u, huD, hadj⟩
              · exact ⟨(M, N - 1), Finset.mem_filter.mpr ⟨hm_in, by omega, by omega⟩,
                  by intro h; injection h; omega⟩
              · refine ⟨u, Finset.mem_filter.mpr ⟨huD, ?_⟩, ?_⟩
                · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
                · rintro rfl; unfold Adj1 at hadj; dsimp at hadj; omega
            · obtain ⟨u, huD, hadj⟩ := hstep_D (M, N - 1) hvD (by intro h; injection h; omega)
              refine ⟨u, Finset.mem_filter.mpr ⟨huD, ?_⟩, (adj1_ne hadj).symm⟩
              rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
          · have hp'M3 : M - p' = 3 := by omega
            have hqN2 : N - q = 2 := by omega
            rcases hv_cases with rfl | rfl | rfl
            · obtain ⟨u, huD, hadj⟩ := hstep_D (M, N) hvD (by intro h; injection h; omega)
              refine ⟨u, Finset.mem_filter.mpr ⟨huD, ?_⟩, (adj1_ne hadj).symm⟩
              rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
            · obtain ⟨u, huD, hadj⟩ := hstep_D (M - 1, N) hvD (by intro h; injection h; omega)
              refine ⟨u, Finset.mem_filter.mpr ⟨huD, ?_⟩, (adj1_ne hadj).symm⟩
              rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
            · rcases hcds.2.1 (M - 1, N) ⟨by omega, by omega, by omega, le_rfl⟩ with hm_in | ⟨u, huD, hadj⟩
              · exact ⟨(M - 1, N), Finset.mem_filter.mpr ⟨hm_in, by omega, by omega⟩,
                  by intro h; injection h; omega⟩
              · refine ⟨u, Finset.mem_filter.mpr ⟨huD, ?_⟩, ?_⟩
                · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
                · rintro rfl; unfold Adj1 at hadj; dsimp at hadj; omega
        obtain ⟨u, hu_Rem, hu_ne_v⟩ := hex_u
        have hsub2 : ({v, u} : Finset (ℕ × ℕ)) ⊆ Rem := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hc2 : ({v, u} : Finset (ℕ × ℕ)).card = 2 := card2_eq (Ne.symm hu_ne_v)
        have h2_le : 2 ≤ Rem.card := hc2 ▸ Finset.card_le_card hsub2
        omega

lemma cornerReg_loop_lb {M N p' q : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D) (hc : CornerReg M N p' q D) :
    gamma_rect M N ≤ D.card := by
  suffices hloop : ∀ k M N p' q D, M + N - (p' + q) = k →
      4 ≤ M → 4 ≤ N → MCDS1 M N D → CornerReg M N p' q D → gamma_rect M N ≤ D.card by
    exact hloop (M + N - (p' + q)) M N p' q D rfl hM hN hm hc
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro M N p' q D hk hM hN hm hc
    by_cases hterm : p' = M - 1 ∨ q = N - 1 ∨ (M - 3 ≤ p' ∧ p' ≤ M - 2 ∧ N - 3 ≤ q ∧ q ≤ N - 2)
    · exact case_3_4_lb hM hN hm.1 hc hterm
    · obtain ⟨M1, N1, p1', q1, D', hMN, hm', hcard', hc', hsum⟩ :=
        step_corner_advance hM hN hm hc hterm
      have hp1_hi := hc'.hp'_hi
      have hq1_hi := hc'.hq_hi
      rcases hMN with ⟨hM1, hN1⟩ | ⟨hM1, hN1⟩ <;> (subst M1; subst N1)
      · rw [← hcard']
        exact ih (M + N - (p1' + q1)) (by omega) M N p1' q1 D' rfl hM hN hm' hc'
      · rw [gamma_rect_symm, ← hcard']
        exact ih (N + M - (p1' + q1)) (by omega) N M p1' q1 D' rfl hN hM hm' hc'

-- ============================================================================
-- Section 5: G+ Reduction for Two-Ended Detached Column-2 (7 <= N)
-- ============================================================================

lemma gplus_reduction {M N : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 7 ≤ N) (hcds : CDS1 M N D) (hq : QReg M N false 0 2 M D)
    (h13 : (1, 3) ∉ D) (h23 : (2, 3) ∉ D) (h24 : (2, 4) ∉ D)
    (hM3 : (M, 3) ∉ D) (hM13 : (M - 1, 3) ∉ D) :
    ∃ E : Finset (ℕ × ℕ), CDS1 M (N - 3) E ∧ E.card + M + 1 ≤ D.card := by
  obtain ⟨_, h15⟩ := detached_col2_end_has_5 hM (by omega) hcds
    (fun x hx1 hx2 => hq.q1 x hx1 hx2) h13 h24
  have h12D : (1, 2) ∈ D := hq.q1 1 le_rfl (by omega)
  have h12R : (1, 2) ∈ RegZone M N 0 2 M :=
    mem_RegZone.mpr ⟨⟨le_rfl, by omega, by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩
  have h15nR : (1, 5) ∉ RegZone M N 0 2 M := by
    rw [mem_RegZone]; rintro ⟨_, hr⟩; unfold RegZonePred at hr; dsimp at hr; omega
  obtain ⟨P, hpP, hminP⟩ := exists_min_irreg_pathG (RegZone M N 0 2 M) false D
    (hcds.2.2.2 (1, 2) h12D (1, 5) h15)
  obtain ⟨P1, w_r, v_mob, P2, rfl, hwrR, hvmR, hp2R, hadj_wv, _, hpost⟩ :=
    split_last_in_R hpP h12R h15nR
  have hwrD : w_r ∈ D := hpP.1.2.2.2.1 w_r (by simp)
  have hvmD : v_mob ∈ D := hpP.1.2.2.2.1 v_mob (by simp)
  obtain ⟨hwr_grid, hwr_pred⟩ := mem_RegZone.mp hwrR
  have hc1_not : ∀ x, 1 ≤ x → x ≤ M → (x, 1) ∉ D := by
    intro x hx1 hx2
    by_cases hxM : x = M
    · subst hxM; exact hq.q3 rfl
    · exact hq.q2 x hx1 (by omega)
  have hwr_y2 : w_r.2 = 2 := by
    unfold InGrid at hwr_grid; unfold RegZonePred at hwr_pred
    rcases w_r with ⟨wx, wy⟩; dsimp at hwr_grid hwr_pred ⊢
    by_cases hy1 : wy = 1
    · subst hy1; exact absurd hwrD (hc1_not wx hwr_grid.1 hwr_grid.2.1)
    · omega
  have hadj1_wv := adjG_false.mp hadj_wv
  have hvm_grid := hcds.1 v_mob hvmD
  have hvm_eq : v_mob = (w_r.1, 3) := by
    by_contra hne
    refine hvmR (mem_RegZone.mpr ⟨hvm_grid, ?_⟩)
    unfold RegZonePred; unfold InGrid at hwr_grid hvm_grid
    rcases w_r with ⟨wx, wy⟩; rcases v_mob with ⟨vx, vy⟩
    dsimp at hadj1_wv hwr_y2 hwr_grid hvm_grid ⊢
    simp only [Prod.mk.injEq] at hne
    rcases hadj1_wv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
  rcases hpost with ⟨_, heq15⟩ | ⟨v_next, P2', rfl, hadj_vn, hvn_mem, hr_vn⟩
  · rw [hvm_eq] at heq15; injection heq15; omega
  have hadj1_vn := adjG_false.mp hadj_vn
  have hvn_notR : v_next ∉ RegZone M N 0 2 M := hp2R v_next List.mem_cons_self
  have hvn_grid := hcds.1 v_next (Finset.mem_of_mem_erase hvn_mem)
  have hreach_col2 : ∀ x, 1 ≤ x → x ≤ M → ReachG false (RegZone M N 0 2 M ∩ D) (1, 2) (x, 2) := by
    intro x hx1 hx2
    refine reachG_vert (fun j hj1 hj2 => Finset.mem_inter.mpr ⟨?_, hq.q1 j (by omega) (by omega)⟩)
    exact mem_RegZone.mpr ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩
  have hvn_eq : v_next = (w_r.1, 4) := by
    rw [hvm_eq] at hadj1_vn
    unfold InGrid at hwr_grid hvn_grid
    rcases v_next with ⟨nx, ny⟩; dsimp at hvn_grid
    rcases hadj1_vn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
    · exfalso
      have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR (hreach_col2 nx hvn_grid.1 hvn_grid.2.1)
      exact hnadj (Or.inl (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, rfl⟩))))
    · exfalso
      have hnadj := not_adj_reg_of_min_irreg hpP.1 hminP hvmR (hreach_col2 nx hvn_grid.1 hvn_grid.2.1)
      exact hnadj (Or.inl (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, rfl⟩))))
    · exact Prod.ext h1.symm h2.symm
    · exfalso
      exact hvn_notR (mem_RegZone.mpr ⟨hvn_grid, Or.inr (Or.inr (Or.inl ⟨hvn_grid.2.1, by dsimp; omega⟩))⟩)
  let x0 := w_r.1
  have hx0_3D : (x0, 3) ∈ D := by rw [← hvm_eq]; exact hvmD
  have hx0_bounds : 3 ≤ x0 ∧ x0 ≤ M - 2 := by
    have hg0 : 1 ≤ x0 ∧ x0 ≤ M := ⟨hwr_grid.1, hwr_grid.2.1⟩
    by_cases hx1 : x0 = 1
    · rw [hx1] at hx0_3D; exact absurd hx0_3D h13
    by_cases hx2 : x0 = 2
    · rw [hx2] at hx0_3D; exact absurd hx0_3D h23
    by_cases hxM : x0 = M
    · rw [hxM] at hx0_3D; exact absurd hx0_3D hM3
    by_cases hxM1 : x0 = M - 1
    · rw [hxM1] at hx0_3D; exact absurd hx0_3D hM13
    omega
  -- Form D0 := D.erase (x0, 3), a valid CDSG M N true with SideFor M true!
  let D0 := D.erase (x0, 3)
  have hD0_card : D0.card + 1 = D.card := Finset.card_erase_add_one hx0_3D
  have hcol2_D0 : ∀ x, 1 ≤ x → x ≤ M → (x, 2) ∈ D0 := fun x hx1 hx2 =>
    Finset.mem_erase.mpr ⟨by intro h; injection h; omega, hq.q1 x hx1 hx2⟩
  have h15_D0 : (1, 5) ∈ D0 :=
    Finset.mem_erase.mpr ⟨by intro h; injection h; omega, h15⟩
  have hx04_D0 : (x0, 4) ∈ D0 := by
    dsimp [D0, x0]; rw [← hvm_eq, ← hvn_eq]; exact hvn_mem
  have hr_x04_15 : ReachG true D0 (x0, 4) (1, 5) := by
    dsimp [D0, x0]; rw [← hvm_eq, ← hvn_eq]; exact reachG_of_false hr_vn
  have h12_D0 : (1, 2) ∈ D0 := hcol2_D0 1 le_rfl (by omega)
  have hr_col2_D0 : ∀ x, 1 ≤ x → x ≤ M → ReachG true D0 (x, 2) (1, 2) := fun x hx1 hx2 =>
    reachG_vert (fun j hj1 hj2 => hcol2_D0 j (by omega) (by omega))
  have hD0_cds : CDSG M N true D0 := by
    refine ⟨fun z hz => hcds.1 z (Finset.mem_of_mem_erase hz), ?_, connG_of_anchor h12_D0 ?_⟩
    · intro z hz
      by_cases hzv : z = (x0, 3)
      · subst hzv; right; exact ⟨(x0, 2), hcol2_D0 x0 (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
      · rcases hcds.2.1 z hz with hzD | ⟨u, huD, hadj⟩
        · left; exact Finset.mem_erase.mpr ⟨hzv, hzD⟩
        · by_cases huv : u = (x0, 3)
          · subst huv
            rcases z with ⟨zx, zy⟩
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
            · right; rw [← h1, ← h2]
              exact ⟨(x0 + 1, 2), hcol2_D0 (x0 + 1) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
            · right; rw [show zx = x0 - 1 by omega, ← h2]
              exact ⟨(x0 - 1, 2), hcol2_D0 (x0 - 1) (by omega) (by omega), by unfold Adj1; dsimp; omega⟩
            · left; rw [← h1, ← h2]; exact hx04_D0
            · left; rw [← h1, show zy = 2 by omega]; exact hcol2_D0 x0 (by omega) (by omega)
          · right; exact ⟨u, Finset.mem_erase.mpr ⟨huv, huD⟩, hadj⟩
    · intro z hz
      have hheq : D0 = D \ {(x0, 3)} := (Finset.sdiff_singleton_eq_erase (x0, 3) D).symm
      have hrD : ReachG true D z (1, 2) :=
        reachG_of_false (hcds.2.2.2 z (Finset.mem_of_mem_erase hz) (1, 2) h12D)
      rw [hheq] at hz h12_D0 ⊢
      refine reachG_detour (fun _ h => h) (fun w hw ⟨u, hu, hadjG⟩ => ?_) hrD hz (fun _ => ReachG.refl h12_D0)
      rw [Finset.mem_singleton] at hu; subst hu
      rw [← hheq] at hw h12_D0 ⊢
      have hadj : Adj1 w (x0, 3) := by
        rcases hadjG with h1 | ⟨_, ⟨_, hv1⟩ | ⟨_, hv1⟩⟩
        · exact h1
        · injection hv1; omega
        · injection hv1; omega
      rcases w with ⟨wx, wy⟩
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
      · rw [show wx = x0 - 1 by omega, h2] at hw ⊢
        exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
          (hr_col2_D0 (x0 - 1) (by omega) (by omega))
      · rw [show wx = x0 + 1 by omega, h2] at hw ⊢
        exact ReachG.step hw (Or.inl (by unfold Adj1; dsimp; omega))
          (hr_col2_D0 (x0 + 1) (by omega) (by omega))
      · rw [h1, show wy = 2 by omega]; exact hr_col2_D0 x0 (by omega) (by omega)
      · rw [h1, show wy = 4 by omega]
        exact reachG_trans hr_x04_15
          (reachG_of_adj h15_D0 h12_D0 (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩))
  have hD0_side : SideFor M true D0 := by
    unfold SideFor; simp only [↓reduceIte, GPlusSide]
    exact ⟨fun x hx1 hx2 => ⟨hcol2_D0 x hx1 hx2, fun hm => hc1_not x hx1 hx2 (Finset.mem_of_mem_erase hm)⟩,
      h15_D0, fun hm => h13 (Finset.mem_of_mem_erase hm)⟩
  -- Minimize in G+ and regularize Column 5 via run_L4_to_M!
  obtain ⟨D_star, hm_star, hcard_star⟩ := exists_min_cdsG hD0_cds hD0_side
  have hs_star : GPlusSide M D_star := by
    have := hm_star.2.1; unfold SideFor at this; simpa using this
  have hq_star : QReg M N true 0 5 1 D_star := by
    refine ⟨⟨hM, by omega, le_rfl, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl, hN⟩)⟩,
      ?_, fun _ h1 h2 => by omega, fun h => by omega, ?_, ?_,
      fun h => by omega, fun h => by omega, ?_, fun h => by omega, fun h => by omega⟩
    · intro x hx1 hx2; have : x = 1 := by omega
      subst this; exact hs_star.2.1
    · intro _ x hx1 hx2; have : x = 1 := by omega
      subst this; exact hs_star.2.2
    · intro _ x hx1 hx2; exact (hs_star.1 x hx1 hx2).1
    · intro _ x hx1 hx2; exact (hs_star.1 x hx1 hx2).2
  obtain ⟨D_end, hm_end, hcard_end, hq_end⟩ := run_L4_to_M hm_star hq_star
  -- Decompose D_end into Column 2 and D_right (y >= 5):
  let C2 : Finset (ℕ × ℕ) := (Finset.Icc 1 M).image (fun x => (x, 2))
  let D_right := D_end.filter (fun z => 5 ≤ z.2)
  have hdisj_end : Disjoint C2 D_right := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
    have := (Finset.mem_filter.mp h2).2; dsimp at this; omega
  have hD_end_eq : D_end = C2 ∪ D_right := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, C2, D_right, Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hm_in
      have hg := hm_end.1.1 (x, y) hm_in; unfold InGrid at hg; dsimp at hg
      by_cases hy5 : 5 ≤ y
      · exact Or.inr ⟨hm_in, hy5⟩
      · have hy_cases : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
        rcases hy_cases with rfl | rfl | rfl | rfl
        · exact absurd hm_in (hq_end.q8 (by omega) x hg.1 hg.2.1)
        · exact Or.inl ⟨x, ⟨hg.1, hg.2.1⟩, rfl⟩
        · exact absurd hm_in (hq_end.q4 (by omega) x hg.1 hg.2.1)
        · by_cases hxM : x = M
          · subst hxM; exact absurd hm_in (hq_end.q3 rfl)
          · exact absurd hm_in (hq_end.q2 x hg.1 (by omega))
    · rintro (⟨x', ⟨hx1, hx2⟩, hp⟩ | ⟨hm_in, _⟩)
      · injection hp with hx hy; subst hx; subst hy
        exact hq_end.q5 (by omega) x' hx1 hx2
      · exact hm_in
  have hC2_card : C2.card = M := by
    rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Nat.card_Icc]; omega
  have hcard_split : D_end.card = M + D_right.card := by
    conv_lhs => rw [hD_end_eq]
    rw [Finset.card_union_of_disjoint hdisj_end, hC2_card]
  -- Shift D_right left by 3 columns to E on M x (N - 3)!
  let E := D_right.image (fun z => (z.1, z.2 - 3))
  have hE_card : E.card = D_right.card := by
    apply Finset.card_image_of_injOn
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
    have ha5 := (Finset.mem_filter.mp ha).2
    have hb5 := (Finset.mem_filter.mp hb).2
    dsimp at ha5 hb5 heq; injection heq; ext <;> omega
  refine ⟨E, ⟨?_, ?_, ?_⟩, by omega⟩
  · -- E subset InGrid M (N - 3):
    intro z hz
    obtain ⟨⟨x, y⟩, hmem, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hD_in, hy5⟩ := Finset.mem_filter.mp hmem
    have hg := hm_end.1.1 (x, y) hD_in; unfold InGrid at hg ⊢; dsimp at hg hy5 ⊢
    omega
  · -- Dom1 M (N - 3) E:
    intro ⟨x, y⟩ hz
    unfold InGrid at hz; dsimp at hz
    by_cases hy2 : y ≤ 2
    · have hx5_r : (x, 5) ∈ D_right :=
        Finset.mem_filter.mpr ⟨hq_end.q1 x hz.1 hz.2.1, by dsimp; omega⟩
      have hx2_E : (x, 2) ∈ E := Finset.mem_image.mpr ⟨(x, 5), hx5_r, rfl⟩
      by_cases hy_eq2 : y = 2
      · subst hy_eq2; exact Or.inl hx2_E
      · have hy_eq1 : y = 1 := by omega
        subst hy_eq1; exact Or.inr ⟨(x, 2), hx2_E, by unfold Adj1; dsimp; omega⟩
    · rcases hm_end.1.2.1 (x, y + 3) ⟨hz.1, hz.2.1, by omega, by omega⟩ with hm_in | ⟨⟨ux, uy⟩, huD, hadj⟩
      · left
        exact Finset.mem_image.mpr ⟨(x, y + 3), Finset.mem_filter.mpr ⟨hm_in, by dsimp; omega⟩,
          Prod.ext rfl (by omega)⟩
      · right
        have huy5 : 5 ≤ uy := by
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
        refine ⟨(ux, uy - 3), Finset.mem_image.mpr ⟨(ux, uy), Finset.mem_filter.mpr ⟨huD, huy5⟩, rfl⟩, ?_⟩
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;>
          (unfold Adj1; dsimp; omega)
  · -- ConnG false E via anchor (1, 2) = shift((1, 5)):
    have h15_r : (1, 5) ∈ D_right :=
      Finset.mem_filter.mpr ⟨hq_end.q1 1 le_rfl (by omega), by dsimp; omega⟩
    have h12_E : (1, 2) ∈ E := Finset.mem_image.mpr ⟨(1, 5), h15_r, rfl⟩
    refine connG_of_anchor h12_E ?_
    intro z hz
    obtain ⟨w, hw_r, rfl⟩ := Finset.mem_image.mp hz
    -- Step 1: ReachG true D_right w (1, 5) via reachG_detour removing C2!
    have hsdiff_eq : D_end \ C2 = D_right := by
      rw [hD_end_eq, Finset.union_sdiff_cancel_left hdisj_end]
    have hr_end : ReachG true D_end w (1, 5) :=
      hm_end.1.2.2.2 w (Finset.mem_filter.mp hw_r).1 (1, 5) (Finset.mem_filter.mp h15_r).1
    have hr_r_true : ReachG true D_right w (1, 5) := by
      refine reachG_detour (U := C2) (by rw [hsdiff_eq]) (fun a ha ⟨b, hbC2, hadjG⟩ => ?_)
        hr_end (by rwa [hsdiff_eq]) (fun _ => ReachG.refl h15_r)
      rw [hsdiff_eq] at ha
      have ha5 : 5 ≤ a.2 := (Finset.mem_filter.mp ha).2
      obtain ⟨xb, _, rfl⟩ := Finset.mem_image.mp hbC2
      rcases hadjG with hadj1 | ⟨_, ⟨ha12, _⟩ | ⟨ha15, _⟩⟩
      · exfalso
        rcases hadj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2 <;> omega
      · rw [ha12] at ha5; dsimp at ha5; omega
      · rw [ha15]; exact ReachG.refl h15_r
    -- Step 2: ReachG true D_right -> ReachG false D_right (since (1, 2) not in D_right)
    have htrue_to_false : ∀ {u v}, ReachG true D_right u v → ReachG false D_right u v := by
      intro u v hr
      induction hr with
      | refl hu => exact ReachG.refl hu
      | @step a b c ha hadj hrest ih =>
        have hb : b ∈ D_right := reachG_left_mem hrest
        have hadj1 : Adj1 a b := by
          rcases hadj with h1 | ⟨_, ⟨ha12, _⟩ | ⟨_, hb12⟩⟩
          · exact h1
          · have ha5 := (Finset.mem_filter.mp ha).2; rw [ha12] at ha5; dsimp at ha5; omega
          · have hb5 := (Finset.mem_filter.mp hb).2; rw [hb12] at hb5; dsimp at hb5; omega
        exact ReachG.step ha (Or.inl hadj1) ih
    -- Step 3: Shift ReachG false D_right -> ReachG false E!
    have hshift : ∀ {u v}, ReachG false D_right u v → ReachG false E (u.1, u.2 - 3) (v.1, v.2 - 3) := by
      intro u v hr
      induction hr with
      | refl hu => exact ReachG.refl (Finset.mem_image_of_mem _ hu)
      | @step a b c ha hadj hrest ih =>
        have hb : b ∈ D_right := reachG_left_mem hrest
        have ha5 := (Finset.mem_filter.mp ha).2
        have hb5 := (Finset.mem_filter.mp hb).2
        have hadj1 := adjG_false.mp hadj
        have hadj_sh : Adj1 (a.1, a.2 - 3) (b.1, b.2 - 3) := by
          rcases hadj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;>
            (unfold Adj1; dsimp; omega)
        exact ReachG.step (Finset.mem_image_of_mem _ ha) (Or.inl hadj_sh) ih
    exact hshift (htrue_to_false hr_r_true)

-- ============================================================================
-- Section 6: Initial Regularization (init_to_qreg_02M) and Flip Preservation
-- ============================================================================

lemma qreg_021_of_12 {M N : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (h12 : (1, 2) ∈ D) :
    QReg M N false 0 2 1 D := by
  refine ⟨⟨hM, hN, le_rfl, by omega, Or.inl ⟨rfl, rfl, rfl⟩⟩,
    ?_, fun _ h1 h2 => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  intro x hx1 hx2; have : x = 1 := by omega
  subst this; exact h12

lemma init_to_qreg_02M {M N : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D) :
    ∃ M1 N1 D1, ((M1 = M ∧ N1 = N) ∨ (M1 = N ∧ N1 = M)) ∧
      MCDS1 M1 N1 D1 ∧ D1.card = D.card ∧ QReg M1 N1 false 0 2 M1 D1 := by
  have h12_or_21 : (1, 2) ∈ D ∨ (2, 1) ∈ D := by
    by_cases h11 : (1, 1) ∈ D
    · -- Domination of (M, N) gives w in D with w != (1, 1), then walk from (1, 1) steps to (1, 2) or (2, 1)
      have hw_ex : ∃ w ∈ D, w ≠ (1, 1) := by
        rcases hm.1.2.1 (M, N) ⟨by omega, le_rfl, by omega, le_rfl⟩ with hm_in | ⟨w, hwD, hadj⟩
        · exact ⟨(M, N), hm_in, by intro h; injection h; omega⟩
        · refine ⟨w, hwD, ?_⟩
          rintro rfl; unfold Adj1 at hadj; dsimp at hadj; omega
      obtain ⟨w, hwD, hw_ne⟩ := hw_ex
      obtain ⟨W, hne, hhead, hlast, hmem, hchain⟩ := reachG_to_walkG (hm.1.2.2.2 (1, 1) h11 w hwD)
      cases W with
      | nil => contradiction
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst a
        cases t with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlast; exact absurd hlast.symm hw_ne
        | cons u t' =>
          have hadj : Adj1 (1, 1) u := adjG_false.mp (by cases hchain with | cons_cons h _ => exact h)
          have huD : u ∈ D := hmem u (List.mem_cons_of_mem _ List.mem_cons_self)
          have hug := hm.1.1 u huD; unfold InGrid at hug
          rcases u with ⟨ux, uy⟩; dsimp at hug
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
          · right; rw [show ux = 2 by omega, ← h2] at huD; exact huD
          · omega
          · left; rw [← h1, show uy = 2 by omega] at huD; exact huD
          · omega
    · rcases hm.1.2.1 (1, 1) ⟨le_rfl, by omega, le_rfl, by omega⟩ with hm_in | ⟨u, huD, hadj⟩
      · exact absurd hm_in h11
      · have hug := hm.1.1 u huD; unfold InGrid at hug
        rcases u with ⟨ux, uy⟩; dsimp at hug
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> dsimp at h1 h2
        · omega
        · right; rw [show ux = 2 by omega, h2] at huD; exact huD
        · omega
        · left; rw [h1, show uy = 2 by omega] at huD; exact huD
  rcases h12_or_21 with h12 | h21
  · obtain ⟨D1, hm1_g, hc1, hq1⟩ :=
      run_L4_to_M (mcds1_iff_mcdsG_false.mp hm) (qreg_021_of_12 hM hN h12)
    exact ⟨M, N, D1, Or.inl ⟨rfl, rfl⟩, mcds1_iff_mcdsG_false.mpr hm1_g, hc1, hq1⟩
  · obtain ⟨D1, hm1_g, hc1, hq1⟩ :=
      run_L4_to_M (mcds1_iff_mcdsG_false.mp (mcds1_swap1 hm)) (qreg_021_of_12 hN hM (mem_swap1.mpr h21))
    exact ⟨N, M, D1, Or.inr ⟨rfl, rfl⟩, mcds1_iff_mcdsG_false.mpr hm1_g, hc1.trans (card_swap1 D), hq1⟩

lemma qreg_02M_flip {M N : ℕ} {D : Finset (ℕ × ℕ)}
    (hD_grid : ∀ z ∈ D, InGrid M N z) (hq : QReg M N false 0 2 M D) :
    QReg M N false 0 2 M (flip1 M D) := by
  have hv := hq.vp
  have hM4 : 4 ≤ M := hv.1
  have hN4 : 4 ≤ N := hv.2.1
  refine ⟨hv, ?_, ?_, ?_, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega⟩
  · intro x hx1 hx2
    rw [mem_flip1_of_grid hD_grid ⟨hx1, hx2, by omega, by omega⟩]
    exact hq.q1 (M + 1 - x) (by omega) (by omega)
  · intro x hx1 hx2
    rw [mem_flip1_of_grid hD_grid ⟨hx1, by omega, by omega, by omega⟩]
    unfold flipPt; dsimp
    by_cases hx1_eq : x = 1
    · rw [show M + 1 - x = M by omega]; exact hq.q3 rfl
    · exact hq.q2 (M + 1 - x) (by omega) (by omega)
  · intro _
    rw [mem_flip1_of_grid hD_grid ⟨by omega, le_rfl, by omega, by omega⟩]
    unfold flipPt; dsimp
    rw [show M + 1 - M = 1 by omega]
    exact hq.q2 1 le_rfl (by omega)

-- ============================================================================
-- Section 7: Master Lower Bound Theorem (rect_mcds_lb) and Square Grid Bounds
-- ============================================================================

lemma finish_attached {M N : ℕ} {D : Finset (ℕ × ℕ)}
    (hM : 4 ≤ M) (hN : 4 ≤ N) (hm : MCDS1 M N D) (hq : QReg M N false 0 2 M D)
    (hatt : (2, 3) ∈ D ∨ (1, 3) ∈ D ∨ (2, 4) ∈ D) :
    gamma_rect M N ≤ D.card := by
  have hex_23 : ∃ D2, MCDS1 M N D2 ∧ D2.card = D.card ∧ QReg M N false 0 2 M D2 ∧ (2, 3) ∈ D2 := by
    by_cases h23 : (2, 3) ∈ D
    · exact ⟨D, hm, rfl, hq, h23⟩
    by_cases h13 : (1, 3) ∈ D
    · exact step_LT_init hM hN hm hq h13 h23
    have h24 : (2, 4) ∈ D := by rcases hatt with h | h | h; exact absurd h h23; exact absurd h h13; exact h
    obtain ⟨v_mob, b_v, f_v, hmob, hr_bv, hr_fv⟩ := mobile_on_L6 hM hN hm.1 hq h24
    have ha_er : (2, 2) ∈ D.erase v_mob :=
      Finset.mem_erase.mpr ⟨fun h => hmob.2.1 (h ▸ mem_RegZone.mpr
        ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩),
        hq.q1 2 (by omega) (by omega)⟩
    have hb_er : (2, 4) ∈ D.erase v_mob := by
      by_cases heq : v_mob = (2, 4)
      · rw [heq] at hr_fv; exact absurd (reachG_right_mem hr_fv) (Finset.notMem_erase _ _)
      · exact Finset.mem_erase.mpr ⟨Ne.symm heq, h24⟩
    have h23_notR : (2, 3) ∉ RegZone M N 0 2 M := by
      rw [mem_RegZone]; rintro ⟨_, hp_r⟩; unfold RegZonePred at hp_r; dsimp at hp_r; omega
    obtain ⟨hm', hcard', hagree⟩ := apply_MV_pair hm hmob ⟨by omega, by omega, by omega, by omega⟩
      h23_notR trivial ha_er hb_er hr_bv hr_fv
      (by unfold Adj1; dsimp; omega) (by unfold Adj1; dsimp; omega)
    exact ⟨_, hm', hcard', qreg_02M_of_agree hq hagree,
      Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  obtain ⟨D2, hm2, hc2, hq2, h23⟩ := hex_23
  have hq_sw := qreg_02M_to_swap_223 hM hN hq2 h23
  obtain ⟨D3, hm3_g, hc3, hq3⟩ := run_L4_to_M (mcds1_iff_mcdsG_false.mp (mcds1_swap1 hm2)) hq_sw
  have hm3 : MCDS1 N M D3 := mcds1_iff_mcdsG_false.mpr hm3_g
  have hcr3 : CornerReg N M 2 2 D3 := qreg_to_cornerReg hm3.1.1 hq3 le_rfl (by omega)
  have hlb := cornerReg_loop_lb hN hM hm3 hcr3
  rw [gamma_rect_symm, ← hc2, ← card_swap1 D2, ← hc3]
  exact hlb

theorem rect_mcds_lb : ∀ s M N D, M + N = s → 4 ≤ M → 4 ≤ N → MCDS1 M N D →
    gamma_rect M N ≤ D.card := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro M N D hs hM hN hm
    obtain ⟨M1, N1, D1, hMN, hm1, hc1, hq1⟩ := init_to_qreg_02M hM hN hm
    have hM1 : 4 ≤ M1 := by rcases hMN with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hN1 : 4 ≤ N1 := by rcases hMN with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    have hs1 : M1 + N1 = s := by rcases hMN with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hgam_eq : gamma_rect M N = gamma_rect M1 N1 := by
      rcases hMN with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, gamma_rect_symm]
    rw [hgam_eq, ← hc1]
    by_cases hatt_top : (2, 3) ∈ D1 ∨ (1, 3) ∈ D1 ∨ (2, 4) ∈ D1
    · exact finish_attached hM1 hN1 hm1 hq1 hatt_top
    push Not at hatt_top
    obtain ⟨h23, h13, h24⟩ := hatt_top
    by_cases hatt_bot : (M1 - 1, 3) ∈ D1 ∨ (M1, 3) ∈ D1 ∨ (M1 - 1, 4) ∈ D1
    · -- Flip vertically so bottom attachment becomes top attachment!
      let D2 := flip1 M1 D1
      have hm2 : MCDS1 M1 N1 D2 := mcds1_flip1 hm1
      have hc2 : D2.card = D1.card := card_flip1 hm1.1.1
      have hq2 : QReg M1 N1 false 0 2 M1 D2 := qreg_02M_flip hm1.1.1 hq1
      have hatt2 : (2, 3) ∈ D2 ∨ (1, 3) ∈ D2 ∨ (2, 4) ∈ D2 := by
        rcases hatt_bot with hb1 | hb2 | hb3
        · left; rw [mem_flip1_of_grid hm1.1.1 ⟨by omega, by omega, by omega, by omega⟩]
          unfold flipPt; dsimp; rwa [show M1 + 1 - 2 = M1 - 1 by omega]
        · right; left; rw [mem_flip1_of_grid hm1.1.1 ⟨le_rfl, by omega, by omega, by omega⟩]
          unfold flipPt; dsimp; exact hb2
        · right; right; rw [mem_flip1_of_grid hm1.1.1 ⟨by omega, by omega, by omega, by omega⟩]
          unfold flipPt; dsimp; rwa [show M1 + 1 - 2 = M1 - 1 by omega]
      rw [← hc2]
      exact finish_attached hM1 hN1 hm2 hq2 hatt2
    push Not at hatt_bot
    obtain ⟨hM13, hM3, hM14⟩ := hatt_bot
    -- Two-ended detached Column 2!
    by_cases hN1_4 : N1 = 4
    · subst hN1_4
      exact False.elim (detached_col2_N4_false hM1 hm1.1 (fun x hx1 hx2 => hq1.q1 x hx1 hx2) h13 h24)
    by_cases hN1_56 : N1 = 5 ∨ N1 = 6
    · have hc1_not : ∀ x, 1 ≤ x → x ≤ M1 → (x, 1) ∉ D1 := by
        intro x hx1 hx2
        by_cases hxM : x = M1
        · subst hxM; exact hq1.q3 rfl
        · exact hq1.q2 x hx1 (by omega)
      have h2M2 := detached_col2_N56_lb hM1 hN1_56 hm1.1
        (fun x hx1 hx2 => hq1.q1 x hx1 hx2) hc1_not h13 h23 h24 hM3 hM13 hM14
      exact le_trans (gamma_rect_le_2M_add_2 hM1 hN1_56) h2M2
    -- 7 <= N1: G+ reduction to M1 x (N1 - 3)!
    have hN1_7 : 7 ≤ N1 := by omega
    obtain ⟨E, hE_cds, hE_card⟩ := gplus_reduction hM1 hN1_7 hm1.1 hq1 h13 h23 h24 hM3 hM13
    obtain ⟨E_min, hEm_mcds, hEm_card⟩ := exists_min_cdsG (Side := fun _ => True) hE_cds trivial
    have hih := ih (M1 + (N1 - 3)) (by omega) M1 (N1 - 3) E_min rfl hM1 (by omega) hEm_mcds
    have hind := gamma_rect_ind_step hM1 hN1_7
    omega

theorem lb_3n (n : ℕ) (hn : 2 ≤ n) : n * (3 * n + 1) ≤ a (3 * n) := by
  obtain ⟨D, hm, hle⟩ := exists_mcds_le_a (3 * n) (by omega)
  have hlb := rect_mcds_lb (3 * n + 3 * n) (3 * n) (3 * n) D rfl (by omega) (by omega) hm
  rw [gamma_rect_3n n hn] at hlb
  exact le_trans hlb hle

theorem lb_3n_sub_1 (n : ℕ) (hn : 2 ≤ n) : 3 * n ^ 2 - 1 ≤ a (3 * n - 1) := by
  obtain ⟨D, hm, hle⟩ := exists_mcds_le_a (3 * n - 1) (by omega)
  have hlb := rect_mcds_lb ((3 * n - 1) + (3 * n - 1)) (3 * n - 1) (3 * n - 1) D rfl
    (by omega) (by omega) hm
  rw [gamma_rect_3n_sub_1 n hn] at hlb
  exact le_trans hlb hle

theorem lb_3n_sub_2 (n : ℕ) (hn : 2 ≤ n) : (n - 1) * (3 * n + 1) ≤ a (3 * n - 2) := by
  obtain ⟨D, hm, hle⟩ := exists_mcds_le_a (3 * n - 2) (by omega)
  have hlb := rect_mcds_lb ((3 * n - 2) + (3 * n - 2)) (3 * n - 2) (3 * n - 2) D rfl
    (by omega) (by omega) hm
  rw [gamma_rect_3n_sub_2 n hn] at hlb
  exact le_trans hlb hle

end OeisA369692Rect

theorem OMA.solution : type_of% @OMA.S_oeis_a369692.main := by
  intro n hn
  exact ⟨le_antisymm (OeisA369692UB.ub_3n n hn) (OeisA369692Rect.lb_3n n hn),
    le_antisymm (OeisA369692UB.ub_3n_sub_1 n hn) (OeisA369692Rect.lb_3n_sub_1 n hn),
    le_antisymm (OeisA369692UB.ub_3n_sub_2 n hn) (OeisA369692Rect.lb_3n_sub_2 n hn)⟩
