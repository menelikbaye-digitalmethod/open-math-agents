import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R1

/-! Directed cut regularization for sampling from a dense fourfold arrangement. -/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators
open OMA.R_Erdos101_erdos_101_R6_H2_R2 (dual_unique_inter dual_card_le_sq)

/-- A bipartite graph of four-point secants with linear minimum degree on both
sides has linearly many left endpoints on a bounded-degree algebraic curve.
The two endpoint families are disjoint, and the secants are distinct. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (U : Finset ℝ²) (E : Finset (ℝ² × ℝ²)), N ≤ U.card → E.Nonempty →
    E ⊆ U ×ˢ U →
    Disjoint (E.image Prod.fst) (E.image Prod.snd) →
    (∀ q : ℝ², (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
    (∃ z : ↥E → ℝ², Function.Injective z ∧
      ∀ p : ↥E, (z p) 1 = p.1.1 0 * (z p) 0 - p.1.1 1 ∧
        (z p) 1 = p.1.2 0 * (z p) 0 - p.1.2 1 ∧
        (U.filter (fun a => (z p) 1 = a 0 * (z p) 0 - a 1)).card = 4) →
    (∀ a ∈ E.image Prod.fst, δ * (U.card : ℝ) ≤
      (E.filter (fun p => p.1 = a)).card) →
    (∀ b ∈ E.image Prod.snd, δ * (U.card : ℝ) ≤
      (E.filter (fun p => p.2 = b)).card) →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      c * (U.card : ℝ) ≤
        ((E.image Prod.fst).filter (fun a => eval (fun j => a j) P = 0)).card

/-- A dense loopless directed graph contains a subgraph supported on a
directed cut with linear minimum degree on both sides. A random cut retains
one quarter of the edges in expectation. Peeling low-degree vertices in
that cut costs less than the degree threshold per vertex. -/
def H2 : Prop :=
  ∀ {α : Type} [DecidableEq α] (U : Finset α) (E : Finset (α × α)) (δ : ℝ), 0 < δ →
    E ⊆ U ×ˢ U → (∀ p ∈ E, p.1 ≠ p.2) → 8 * δ * (U.card : ℝ) ^ 2 ≤ E.card →
    ∃ G ⊆ E, δ * (U.card : ℝ) ^ 2 ≤ G.card ∧
      Disjoint (G.image Prod.fst) (G.image Prod.snd) ∧
      (∀ a ∈ G.image Prod.fst, δ * (U.card : ℝ) ≤
        (G.filter (fun p => p.1 = a)).card) ∧
      (∀ b ∈ G.image Prod.snd, δ * (U.card : ℝ) ≤
        (G.filter (fun p => p.2 = b)).card)

lemma sum_left_fibers {α : Type*} [DecidableEq α] (G : Finset (α × α)) (A : Finset α)
    (hA : A ⊆ G.image Prod.fst) (t : ℝ)
    (hdeg : ∀ a ∈ G.image Prod.fst, t ≤ (G.filter (fun p => p.1 = a)).card) :
    t * (A.card : ℝ) ≤ (G.filter (fun p => p.1 ∈ A)).card := by
  let F := G.filter (fun p => p.1 ∈ A)
  have hcard := Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (s := F) (t := A) (fun p hp => (Finset.mem_filter.mp hp).2)
  change t * (A.card : ℝ) ≤ (F.card : ℝ)
  rw [hcard, Nat.cast_sum]
  calc
    _ = ∑ a ∈ A, t := by simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      have hf : F.filter (fun p => p.1 = a) = G.filter (fun p => p.1 = a) := by
        ext p
        simp only [F, Finset.mem_filter]
        constructor
        · exact fun ⟨⟨hp, _⟩, heq⟩ => ⟨hp, heq⟩
        · exact fun ⟨hp, heq⟩ => ⟨⟨hp, heq.symm ▸ ha⟩, heq⟩
      rw [hf]
      exact hdeg a (hA ha)

lemma count_samples {α : Type*} [Fintype α] (T : Finset α) (k : ℕ)
    (p : (Fin k → α) → Prop)
    (hp : ∀ s, (∀ i, s i ∈ T) → p s) :
    T.card ^ k ≤ (Finset.univ.filter p).card := by
  rw [← Fintype.card_piFinset_const T k]
  apply Finset.card_le_card
  intro s hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp s (Fintype.mem_piFinset.mp hs)⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1.H1 := by
  intro concentration core ρ hρ
  let δ := ρ / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨d, c, hc, N, hcurve⟩ := concentration δ hδ
  let k := (d + 1) ^ 2
  refine ⟨d, (δ * c) ^ k, pow_pos (mul_pos hδ hc) _, max N 1, ?_⟩
  intro U Q hN hcap hfour hdense f hf
  have hn : (0 : ℝ) < U.card := by
    exact_mod_cast (le_max_right N 1).trans hN
  have hother (q : ↥Q) :
      ∃ b ∈ U, f q ≠ b ∧ q.1 1 = b 0 * q.1 0 - b 1 := by
    let S := U.filter (fun a => q.1 1 = a 0 * q.1 0 - a 1)
    have hS : S.card = 4 := hfour q.1 q.2
    have hgt : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    by_cases h : f q = a
    · exact ⟨b, (Finset.mem_filter.mp hb).1, h.trans_ne hab, (Finset.mem_filter.mp hb).2⟩
    · exact ⟨a, (Finset.mem_filter.mp ha).1, h, (Finset.mem_filter.mp ha).2⟩
  choose b hbU hbne hbinc using hother
  let edge (q : ↥Q) : ℝ² × ℝ² := (f q, b q)
  have hedge : Function.Injective edge := by
    intro q r he
    have h₁ : f q = f r := congrArg Prod.fst he
    have h₂ : b q = b r := congrArg Prod.snd he
    apply Subtype.ext
    exact dual_unique_inter (hbne q) (hf q.1 q.2).2 (hbinc q)
      (h₁.symm ▸ (hf r.1 r.2).2) (h₂.symm ▸ hbinc r)
  let E := Finset.univ.image edge
  have hEU : E ⊆ U ×ˢ U := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(hf q.1 q.2).1, hbU q⟩
  have hEcard : E.card = Q.card := by
    simp [E, Finset.card_image_of_injective _ hedge]
  have hloopless (p : ℝ² × ℝ²) (hp : p ∈ E) : p.1 ≠ p.2 := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact hbne q
  obtain ⟨G, hGE, hGcard, hdisj, hleft, hright⟩ := core U E δ hδ hEU hloopless (by
    rw [hEcard]
    convert hdense using 1
    dsimp [δ]
    ring)
  have hG : G.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (show (0 : ℝ) < G.card from
      lt_of_lt_of_le (by positivity) hGcard)
  have hpreimage (p : ↥G) : ∃ q : ↥Q, edge q = p.1 := by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (hGE p.2)
    exact ⟨q, hq⟩
  choose r hr using hpreimage
  have hrinj : Function.Injective (fun p : ↥G => (r p : ℝ²)) := by
    intro p p' h
    have he : r p = r p' := Subtype.ext h
    exact Subtype.ext ((hr p).symm.trans ((congrArg edge he).trans (hr p')))
  have hrinc (p : ↥G) :
      (r p : ℝ²) 1 = p.1.1 0 * (r p : ℝ²) 0 - p.1.1 1 ∧
      (r p : ℝ²) 1 = p.1.2 0 * (r p : ℝ²) 0 - p.1.2 1 ∧
      (U.filter (fun a => (r p : ℝ²) 1 = a 0 * (r p : ℝ²) 0 - a 1)).card = 4 := by
    rw [← hr p]
    exact ⟨(hf (r p).1 (r p).2).2, hbinc (r p), hfour (r p).1 (r p).2⟩
  obtain ⟨P, hP, hd, hmass⟩ := hcurve U G ((le_max_left ..).trans hN) hG
    (hGE.trans hEU) hdisj hcap ⟨_, hrinj, hrinc⟩ hleft hright
  let A := (G.image Prod.fst).filter (fun a => eval (fun j => a j) P = 0)
  let T : Finset ↥Q := Finset.univ.filter (fun q => eval (fun j => f q j) P = 0)
  have hAT : (G.filter (fun p => p.1 ∈ A)).card ≤ T.card := by
    apply Finset.card_le_card_of_surjOn edge
    intro p hp
    obtain ⟨hpG, hpa⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (hGE hpG)
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpa).2⟩, rfl⟩
  have hmany : δ * c * (U.card : ℝ) ^ 2 ≤ T.card := by
    calc
      _ = (δ * (U.card : ℝ)) * (c * (U.card : ℝ)) := by ring
      _ ≤ (δ * (U.card : ℝ)) * A.card :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ (G.filter (fun p => p.1 ∈ A)).card :=
        sum_left_fibers G A (Finset.filter_subset ..) _ hleft
      _ ≤ _ := by exact_mod_cast hAT
  have hQ : (Q.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
    rw [pow_two, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (dual_card_le_sq (by
      intro q hq
      rw [hfour q hq]
      decide))
  have hT : δ * c * (Q.card : ℝ) ≤ T.card :=
    (mul_le_mul_of_nonneg_left hQ (mul_nonneg hδ.le hc.le)).trans hmany
  calc
    _ = (δ * c * (Q.card : ℝ)) ^ k := (mul_pow ..).symm
    _ ≤ (T.card : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hT _
    _ ≤ _ := by
      rw [← Nat.cast_pow]
      apply Nat.cast_le.mpr
      apply count_samples T k
      intro s hs
      exact ⟨P, hP, hd, fun i => (Finset.mem_filter.mp (hs i)).2⟩

end OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1
