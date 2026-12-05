import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2

/-!
# From constant-multiple popularity to unit-multiple popularity

Separate the planar problem (few exceptionally large initial gain fibres) from an
unweighted finite sampling estimate. Each nontrivial supported triple has three
distinct certificate records. Independent thinning at rate 1/q scales its mean by
1/q³, versus 1/q for the retained records. Disjoint certificates have zero covariance.
The aggregate squared excess estimate below only needs to hold for one sample.

The conditional variance argument was first recorded in desk note 361843, and
the earlier common-record count by @AlbertYe2 (note 278780) explains why the variance is small.
-/
namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H1_R2
open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Geometric input. The allowed multiplicity factor C is uniform at each input density. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ C k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      (∀ e ∈ T₀,
        (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
        (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
      (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) →
      η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S,
        η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
        ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T₀.filter (fun e => e.2.1 = y₀)).card) →
    let seen (W : Finset (S × S × S)) (p : S × S × S) :=
      (∃ z, (p.1,p.2.1,z) ∈ W) ∧ (∃ y, (p.1,y,p.2.2) ∈ W) ∧ (∃ x, (x,p.2.1,p.2.2) ∈ W)
    let gain (p : S × S × S) := a p.1 p.2.2 * d p.1 p.2.1 / b p.2.1 p.2.2
    let count (W : Finset (S × S × S)) (v : ℝˣ) :=
      ((univ : Finset (S × S × S)).filter fun p => seen W p ∧ gain p = v).card
    ∃ W ⊆ T₀, η * (S.card : ℝ)^2 ≤ W.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
      ∀ v : ℝˣ, C * W.card < count W v → v ∈ K

/-- Sampling input for an arbitrary labelled system of edge-disjoint triples. The
nonnegative excess is written with natural subtraction. For a Bernoulli sample its
square is bounded by the square of the centered, rescaled count. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ q : ℕ, 2 ≤ q → ∃ K N : ℕ,
    ∀ (A : Type) [Fintype A] [DecidableEq A], N ≤ Fintype.card A →
    ∀ W : Finset (A × A × A), ExplicitDisjoint W →
      ρ * (Fintype.card A : ℝ)^2 ≤ W.card →
      ∀ g : A × A × A → ℝˣ, (∀ p ∈ W, g p = 1) →
      ∀ seen : Finset (A × A × A) → A × A × A → Prop,
      (∀ V p, seen V p ↔ (∃ z, (p.1,p.2.1,z) ∈ V) ∧ (∃ y, (p.1,y,p.2.2) ∈ V) ∧ (∃ x, (x,p.2.1,p.2.2) ∈ V)) →
      ∀ cnt : Finset (A × A × A) → ℝˣ → ℕ,
      (∀ V v, cnt V v = (univ.filter fun p => seen V p ∧ g p = v).card) →
      ∃ U ⊆ W, W.card ≤ (2*q)*U.card ∧
        ∑ v ∈ (univ.image g).erase 1, (q^3 * cnt U v - cnt W v)^2 ≤ K * W.card^2

lemma excess_tail {D : Finset ℝˣ} {m K : ℕ} (hm : 0 < m) (f : ℝˣ → ℕ)
    (h : ∑ v ∈ D, (f v)^2 ≤ K * m^2) :
    (D.filter (fun v => m ≤ f v)).card ≤ K := by
  classical
  let B := D.filter (fun v => m ≤ f v)
  have hle : ∑ v ∈ B, m^2 ≤ ∑ v ∈ B, (f v)^2 :=
    sum_le_sum (fun v hv => Nat.pow_le_pow_left (mem_filter.mp hv).2 2)
  have hsub : ∑ v ∈ B, (f v)^2 ≤ ∑ v ∈ D, (f v)^2 :=
    sum_le_sum_of_subset (filter_subset _ _)
  have hmul : B.card * m^2 ≤ K * m^2 := by
    simpa using hle.trans (hsub.trans h)
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

lemma scale_excess {C q u m x y : ℕ} (hq : q = 2*(C+1)) (hm : m ≤ (2*q)*u)
    (hu : u < x) (hy : y ≤ C*m) : m ≤ q^3 * x - y := by
  have hq2 : (C+1)*(2*q) ≤ q^3 := by subst q; nlinarith [Nat.zero_le (C^3), Nat.zero_le (C^2)]
  have hb : (C+1)*m ≤ q^3*x := calc
    (C+1)*m ≤ (C+1)*((2*q)*u) := Nat.mul_le_mul_left _ hm
    _ = ((C+1)*(2*q))*u := (Nat.mul_assoc ..).symm
    _ ≤ q^3*x := Nat.mul_le_mul hq2 (Nat.le_of_lt hu)
  rw [Nat.add_mul, Nat.one_mul] at hb
  omega

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2.H1 := by
  classical
  intro geo thin ρ hρ
  obtain ⟨C,k,η,hη,N₀,hgeo⟩ := geo ρ hρ
  let q := 2*(C+1)
  have hq : 2 ≤ q := by dsimp [q]; omega
  obtain ⟨K,N₁,hthin⟩ := thin η hη q hq
  have hqr : 0 < ((2*q : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*q by omega)
  refine ⟨k+1+K, η/((2*q : ℕ) : ℝ), div_pos hη hqr, max 1 (max N₀ N₁), ?_⟩
  intro S hS hcap T hT hd hinj hline a b d hac hac' hf hmass hy
  let seen (V : Finset (S × S × S)) (p : S × S × S) :=
    (∃ z, (p.1,p.2.1,z) ∈ V) ∧ (∃ y, (p.1,y,p.2.2) ∈ V) ∧ (∃ x, (x,p.2.1,p.2.2) ∈ V)
  let g (p : S × S × S) := a p.1 p.2.2 * d p.1 p.2.1 / b p.2.1 p.2.2
  let cnt (V : Finset (S × S × S)) (v : ℝˣ) := (univ.filter fun p => seen V p ∧ g p = v).card
  obtain ⟨W,hWT,hw,K₀,hK₀,hrare⟩ := hgeo S (by omega) hcap T hT hd hinj hline a b d hac hac' hf hmass hy
  have ed : ExplicitDisjoint W := {
    inj₀ := fun {_ _ _ _} hx hy => hT.inj₀ (hWT hx) (hWT hy)
    inj₁ := fun {_ _ _ _} hx hy => hT.inj₁ (hWT hx) (hWT hy)
    inj₂ := fun {_ _ _ _} hx hy => hT.inj₂ (hWT hx) (hWT hy) }
  have unit : ∀ p ∈ W, g p = 1 := by
    intro p hp
    dsimp [g]
    rw [(hac p (hWT hp)).2.2]
    simp [div_eq_mul_inv]
  obtain ⟨U,hUW,hu,hvar⟩ := hthin S (by simpa using (show N₁ ≤ S.card by omega)) W ed
    (by simpa using hw) g unit seen (fun _ _ => Iff.rfl) cnt (by intro V v; unfold cnt; congr 1; ext p; simp only [mem_filter, mem_univ, true_and])
  let D := (univ.image g).erase 1
  let f (v : ℝˣ) := q^3 * cnt U v - cnt W v
  change ∑ v ∈ D, (f v)^2 ≤ K*W.card^2 at hvar
  have hn : 0 < S.card := by omega
  have hn' : 0 < (S.card : ℝ) := by exact_mod_cast hn
  have hwm : 0 < W.card := by
    have : (0:ℝ) < W.card := lt_of_lt_of_le (mul_pos hη (sq_pos_of_pos hn')) hw
    exact_mod_cast this
  let Bad := D.filter fun v => W.card ≤ f v
  have hbad : Bad.card ≤ K := excess_tail hwm f hvar
  refine ⟨U,hUW.trans hWT,?_,insert 1 K₀ ∪ Bad,?_,?_⟩
  · have hureal : (W.card : ℝ) ≤ ((2*q : ℕ) : ℝ) * U.card := by exact_mod_cast hu
    calc
      η / ((2*q : ℕ) : ℝ) * (S.card : ℝ)^2 = (η*(S.card : ℝ)^2) / ((2*q : ℕ) : ℝ) := by simp only [div_eq_mul_inv]; ring
      _ ≤ (U.card : ℝ) := (div_le_iff₀ hqr).mpr (by simpa [mul_comm] using hw.trans hureal)
  · calc
      _ ≤ (insert 1 K₀).card + Bad.card := card_union_le _ _
      _ ≤ k+1+K := by have := card_insert_le 1 K₀; omega
  · intro v hv
    change U.card < cnt U v at hv
    by_cases hv₀ : v ∈ insert 1 K₀
    · exact mem_union_left _ hv₀
    apply mem_union_right
    apply mem_filter.mpr
    have hr : cnt W v ≤ C*W.card := by
      by_contra! h
      exact hv₀ (mem_insert_of_mem (hrare v h))
    have hv1 : v ≠ 1 := fun eq => hv₀ (eq ▸ mem_insert_self 1 K₀)
    have hcnt : 0 < cnt U v := by omega
    obtain ⟨p,hp⟩ := card_pos.mp hcnt
    exact ⟨mem_erase.mpr ⟨hv1,mem_image.mpr ⟨p,mem_univ _, (mem_filter.mp hp).2.2⟩⟩,
      scale_excess rfl hu hv hr⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H1_R2
