import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Spectral obstruction and residual augmentation regime.
Credit: @AmfixXx (Certyfikat). Parent reduction by @sanchan, PR #24900.
The spectral witness is a separate hypothesis: it comes from a maximal
Tutte–Berge barrier, the incidence Gram matrix, and the second and third
moments of the normalized adjacency matrix of an exceptional component.
The arithmetic adapter and ordered-pair/cross-intersection budgets below are unconditional.
The refined witness also implies a linear upper bound on the ground-set size n.
-/
namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped Classical

/-- Two distinct blocks cannot contain the same two distinct points. -/
lemma no_two_common {n : ℕ} {K : Finset (Finset (Fin n))}
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A B : Finset (Fin n)} (hA : A ∈ K) (hB : B ∈ K) (hAB : A ≠ B)
    {x y : Fin n} (hxy : x ≠ y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hxB : x ∈ B) (hyB : y ∈ B) : False := by
  have hsub : ({x,y} : Finset (Fin n)) ⊆ A ∩ B := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxA,hxB⟩
    · exact Finset.mem_inter.mpr ⟨hyA,hyB⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at hcard
  have hlin := linear A hA B hB hAB
  omega

/-- If every block of F meets two disjoint blocks A and B, its two
intersection points identify it uniquely. No matching theory is needed here. -/
lemma cross_intersection_budget {n : ℕ} (K F : Finset (Finset (Fin n)))
    (sub : F ⊆ K) (A B : Finset (Fin n)) (hd : Disjoint A B)
    (meetA : ∀ X ∈ F, (X ∩ A).Nonempty)
    (meetB : ∀ X ∈ F, (X ∩ B).Nonempty)
    (linear : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1) :
    F.card ≤ A.card * B.card := by
  classical
  let P : Finset (Fin n) → Finset (Fin n × Fin n) :=
    fun X => (X ∩ A) ×ˢ (X ∩ B)
  have disj : (F : Set (Finset (Fin n))).PairwiseDisjoint P := by
    intro X hX Y hY hXY
    change Disjoint (P X) (P Y)
    rw [Finset.disjoint_left]
    intro p hpX hpY
    change p ∈ (X ∩ A) ×ˢ (X ∩ B) at hpX
    change p ∈ (Y ∩ A) ×ˢ (Y ∩ B) at hpY
    obtain ⟨hxX,hyX⟩ := Finset.mem_product.mp hpX
    obtain ⟨hxY,hyY⟩ := Finset.mem_product.mp hpY
    have hne : p.1 ≠ p.2 := by
      intro heq
      have hb : p.1 ∈ B := by rw [heq]; exact (Finset.mem_inter.mp hyX).2
      exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hxX).2 hb
    exact no_two_common linear (sub hX) (sub hY) hXY hne
      (Finset.mem_inter.mp hxX).1 (Finset.mem_inter.mp hyX).1
      (Finset.mem_inter.mp hxY).1 (Finset.mem_inter.mp hyY).1
  have covers : F.biUnion P ⊆ A ×ˢ B := by
    intro p hp
    obtain ⟨X,hX,hpX⟩ := Finset.mem_biUnion.mp hp
    change p ∈ (X ∩ A) ×ˢ (X ∩ B) at hpX
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hpX
    exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hy).2⟩
  have hsum : (∑ _X ∈ F, (1 : ℕ)) ≤ ∑ X ∈ F, (P X).card := by
    apply Finset.sum_le_sum
    intro X hX
    obtain ⟨x,hx⟩ := meetA X hX
    obtain ⟨y,hy⟩ := meetB X hX
    have hn : (P X).Nonempty := ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩⟩
    have hpos : 0 < (P X).card := Finset.card_pos.mpr hn
    omega
  calc F.card = ∑ _X ∈ F, (1 : ℕ) := by simp
    _ ≤ ∑ X ∈ F, (P X).card := hsum
    _ = (F.biUnion P).card := (Finset.card_biUnion disj).symm
    _ ≤ (A ×ˢ B).card := Finset.card_le_card covers
    _ = A.card * B.card := Finset.card_product A B

/-- Every ordered pair of distinct points is counted by at most one block. -/
lemma ordered_pair_budget {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (∑ A ∈ K, (A.card * A.card - A.card)) ≤ n*n-n := by
  classical
  have hdis : (K : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.offDiag) := by
    intro A hA B hB hAB
    change Disjoint A.offDiag B.offDiag
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨hxA,hyA,hxy⟩ := Finset.mem_offDiag.mp hpA
    obtain ⟨hxB,hyB,_⟩ := Finset.mem_offDiag.mp hpB
    exact no_two_common linear hA hB hAB hxy hxA hyA hxB hyB
  have hsub : K.biUnion (fun A => A.offDiag) ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro p hp
    obtain ⟨A,hA,hpA⟩ := Finset.mem_biUnion.mp hp
    exact Finset.offDiag_mono (Finset.subset_univ A) hpA
  calc (∑ A ∈ K, (A.card * A.card - A.card))
      = ∑ A ∈ K, A.offDiag.card := by simp only [Finset.offDiag_card]
    _ = (K.biUnion (fun A => A.offDiag)).card := (Finset.card_biUnion hdis).symm
    _ ≤ (Finset.univ : Finset (Fin n)).offDiag.card := Finset.card_le_card hsub
    _ = n*n-n := by simp

/-- Integer version of the ordered-pair budget, suitable for arithmetic certificates. -/
lemma ordered_pair_budget_int {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (∑ A ∈ K, (A.card : ℤ)*((A.card : ℤ)-1)) ≤ (n : ℤ)*((n : ℤ)-1) := by
  have h := ordered_pair_budget K linear
  have hcast : ((↑(∑ A ∈ K, (A.card*A.card-A.card)) : ℤ)) ≤
      (↑(n*n-n) : ℤ) := by exact_mod_cast h
  have heq (a : ℕ) : (↑(a*a-a) : ℤ) = (a : ℤ)*((a : ℤ)-1) := by
    rw [Nat.cast_sub (Nat.le_mul_self a), Nat.cast_mul]
    ring
  rw [Nat.cast_sum, heq n] at hcast
  simpa only [heq] using hcast


/-- General spectral certificate extraction in a triangle-free disjointness graph. -/
def H1 : Prop :=
  ∀ (n r m : ℕ) (K : Finset (Finset (Fin n))),
    3 ≤ r → (∀ A ∈ K, r ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    (¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
    K.card = n + m + 1 → ¬ (∃ l r' : Fin (m + 1) → Finset (Fin n), (∀ i, l i ∈ K) ∧ (∀ i, r' i ∈ K) ∧
    Function.Injective l ∧ Function.Injective r' ∧ (∀ i j, l i ≠ r' j) ∧ ∀ i, Disjoint (l i) (r' i)) → (∃ a b : ℕ, 2 ≤ a ∧ a+b ≤ m ∧ b < a ∧
    ((r : ℤ)-1)^2*((a : ℤ)+(b : ℤ)+1) ≤ (m : ℤ)*((a : ℤ)-(b : ℤ)) ∧
    ((r : ℤ)-1)^2*(2*(a : ℤ)+1)*((a : ℤ)+(b : ℤ)+1) ≤
      2*((a : ℤ)^2+1)*((a : ℤ)-(b : ℤ)) ∧
    ((r : ℤ)-1)^2*(2*(a : ℤ)+1)*((a : ℤ)+1) ≤ 2*(a : ℤ)*((a : ℤ)^2+1) ∧
    ((r : ℤ)-1)^2*(100*(a : ℤ)^2+323*(a : ℤ)+150) < 100*(a : ℤ)*((a : ℤ)^2+1) ∧
    ((r : ℤ)-1)^2*(n : ℤ) < (((r : ℤ)-1)^2+(r : ℤ)^2)*((a : ℤ)-(b : ℤ)))

lemma component_lower (R a : ℤ) (hR : 4 ≤ R) (ha : 2 ≤ a)
    (h2 : R*(2*a+1)*(a+1) ≤ 2*a*(a^2+1))
    (h3 : R*(100*a^2+323*a+150) < 100*a*(a^2+1)) : R+3 ≤ a := by
  have hbase : R+2 ≤ a := by
    by_contra hn
    have hle : a ≤ R+1 := by omega
    by_cases har : a ≤ R
    · have hpos : 0 ≤ (2*a+1)*(a+1) := mul_nonneg (by omega) (by omega)
      have hp := mul_nonneg (show 0 ≤ R-a by omega) hpos
      have hs := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a-1 by omega)
      nlinarith only [h2,hp,hs,ha]
    · have heq : R=a-1 := by omega
      rw [heq] at h2
      have h5 : 5 ≤ a := by omega
      have hs := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a-5 by omega)
      nlinarith only [h2,hs,h5]
  by_contra hn
  have heq : R=a-2 := by omega
  rw [heq] at h3
  have h6 : 6 ≤ a := by omega
  have hs := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a-6 by omega)
  nlinarith only [h3,hs,h6]

lemma component_lower_large (R a : ℤ) (hR : 49 ≤ R) (ha : R+3 ≤ a)
    (h3 : R*(100*a^2+323*a+150) < 100*a*(a^2+1)) : R+4 ≤ a := by
  by_contra hn
  have heq : a=R+3 := by omega
  rw [heq] at h3
  have hs := mul_nonneg (show 0 ≤ R by omega) (show 0 ≤ R-49 by omega)
  nlinarith only [h3,hs,hR]

lemma matching_lower {n r m : ℕ} (hr : 3 ≤ r) (hw : ∃ a b : ℕ, 2 ≤ a ∧ a+b ≤ m ∧ b < a ∧
    ((r : ℤ)-1)^2*((a : ℤ)+(b : ℤ)+1) ≤ (m : ℤ)*((a : ℤ)-(b : ℤ)) ∧
    ((r : ℤ)-1)^2*(2*(a : ℤ)+1)*((a : ℤ)+(b : ℤ)+1) ≤
      2*((a : ℤ)^2+1)*((a : ℤ)-(b : ℤ)) ∧
    ((r : ℤ)-1)^2*(2*(a : ℤ)+1)*((a : ℤ)+1) ≤ 2*(a : ℤ)*((a : ℤ)^2+1) ∧
    ((r : ℤ)-1)^2*(100*(a : ℤ)^2+323*(a : ℤ)+150) < 100*(a : ℤ)*((a : ℤ)^2+1) ∧
    ((r : ℤ)-1)^2*(n : ℤ) < (((r : ℤ)-1)^2+(r : ℤ)^2)*((a : ℤ)-(b : ℤ))) :
    ((r : ℤ)-1)^2+3 ≤ (m : ℤ) ∧
    (8 ≤ r → ((r : ℤ)-1)^2+4 ≤ (m : ℤ)) := by
  obtain ⟨a,b,ha,hab,hba,hdeg,hcross,hmant,hcube,hdensity⟩ := hw
  have hrI : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have haI : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have ham : a ≤ m := by omega
  have hamI : (a : ℤ) ≤ (m : ℤ) := by exact_mod_cast ham
  have hR : 4 ≤ ((r : ℤ)-1)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (r : ℤ)-3 by omega) (show 0 ≤ (r : ℤ)+1 by omega)]
  have hl := component_lower _ _ hR haI hmant hcube
  refine ⟨hl.trans hamI, ?_⟩
  intro hr8
  have hr8I : (8 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr8
  have h49 : 49 ≤ ((r : ℤ)-1)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (r : ℤ)-8 by omega) (show 0 ≤ (r : ℤ)+6 by omega)]
  exact (component_lower_large _ _ h49 hl hcube).trans hamI

/-- Arithmetic adapter from the cross-component trace bound. -/
lemma cross_trace_to_density (R r n a b t : ℤ)
    (hR : 0 < R) (hr : 0 < r) (ha : 2 ≤ a) (hb : 0 ≤ b) (hba : b < a)
    (ht : n-a+b ≤ t) (htpos : 0 ≤ t)
    (hcross : R*t*((2*a+1)*(a+b+1)) ≤ 2*r^2*(a^2+1)*(a-b)) :
    R*n < (R+r^2)*(a-b) := by
  have hF : 0 < (2*a+1)*(a+b+1) := mul_pos (by omega) (by omega)
  have hD : 0 < (2*a+1)*(a+b+1)-2*(a^2+1) := by
    nlinarith only [mul_nonneg (show 0 ≤ a by omega) hb,ha,hb]
  have hc : 0 < r^2*(a-b) := mul_pos (pow_pos hr _) (by omega)
  have hstrict : R*t*((2*a+1)*(a+b+1)) < (r^2*(a-b))*((2*a+1)*(a+b+1)) := by
    calc R*t*((2*a+1)*(a+b+1)) ≤ 2*r^2*(a^2+1)*(a-b) := hcross
      _ = (r^2*(a-b))*(2*(a^2+1)) := by ring
      _ < (r^2*(a-b))*((2*a+1)*(a+b+1)) :=
        mul_lt_mul_of_pos_left (sub_pos.mp hD) hc
  have hsmall : R*t < r^2*(a-b) := by
    by_contra! hn
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hn (le_of_lt hF))) hstrict
  have hnt := mul_le_mul_of_nonneg_left ht (le_of_lt hR)
  nlinarith only [hsmall,hnt]

lemma matching_density {n r m : ℕ} (hw : ∃ a b : ℕ, 2 ≤ a ∧ a+b ≤ m ∧ b < a ∧
    ((r : ℤ)-1)^2*((a : ℤ)+(b : ℤ)+1) ≤ (m : ℤ)*((a : ℤ)-(b : ℤ)) ∧
    ((r : ℤ)-1)^2*(2*(a : ℤ)+1)*((a : ℤ)+(b : ℤ)+1) ≤
      2*((a : ℤ)^2+1)*((a : ℤ)-(b : ℤ)) ∧
    ((r : ℤ)-1)^2*(2*(a : ℤ)+1)*((a : ℤ)+1) ≤ 2*(a : ℤ)*((a : ℤ)^2+1) ∧
    ((r : ℤ)-1)^2*(100*(a : ℤ)^2+323*(a : ℤ)+150) < 100*(a : ℤ)*((a : ℤ)^2+1) ∧
    ((r : ℤ)-1)^2*(n : ℤ) < (((r : ℤ)-1)^2+(r : ℤ)^2)*((a : ℤ)-(b : ℤ))) :
    ((r : ℤ)-1)^2*(n : ℤ) < (((r : ℤ)-1)^2+(r : ℤ)^2)*(m : ℤ) := by
  obtain ⟨a,b,ha,hab,hba,hdeg,hcross,hmant,hcube,hdensity⟩ := hw
  have ham : a ≤ m := by omega
  have hamI : (a : ℤ) ≤ (m : ℤ) := by exact_mod_cast ham
  have hbI : 0 ≤ (b : ℤ) := by positivity
  have hmono : (a : ℤ)-(b : ℤ) ≤ (m : ℤ) := by omega
  have hc : 0 ≤ ((r : ℤ)-1)^2+(r : ℤ)^2 := by positivity
  exact hdensity.trans_le (mul_le_mul_of_nonneg_left hmono hc)

lemma uniform_pair_budget {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (K.card : ℤ)*(r : ℤ)*((r : ℤ)-1) ≤ (n : ℤ)*((n : ℤ)-1) := by
  have hrI : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hp : ∀ A ∈ K, (r : ℤ)*((r : ℤ)-1) ≤ (A.card : ℤ)*((A.card : ℤ)-1) := by
    intro A hA
    have hs : (r : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast (size A hA)
    have hh := mul_nonneg (show 0 ≤ (A.card : ℤ)-(r : ℤ) by omega)
      (show 0 ≤ (A.card : ℤ)+(r : ℤ)-1 by omega)
    nlinarith only [hh]
  have hsum := Finset.sum_le_sum hp
  have hconst : (∑ _A ∈ K, (r : ℤ)*((r : ℤ)-1)) = (K.card : ℤ)*((r : ℤ)*((r : ℤ)-1)) := by
    simp [nsmul_eq_mul]
  rw [hconst] at hsum
  simpa only [mul_assoc] using hsum.trans (ordered_pair_budget_int K linear)

/-- The remaining augmentation problem. The original size-count and matching
conditions are retained, together with the explicit spectral certificate.
The two redundant cardinality bounds follow from the other assumptions;
matching_lower, matching_density and uniform_pair_budget can recover the
arithmetic constraints for the residual step. -/
def H2 : Prop :=
  ∀ (n r m : ℕ) (K U : Finset (Finset (Fin n)))
    (L R : Fin m → Finset (Fin n)),
    (3 ≤ r ∧ r * r + r - 1 ≤ n ∧ n ≤ r * ((n - r) / (r - 1)) ∧ (∃ T ∈ K, T.card = r) ∧ (∀ A ∈ K, r ≤ A.card) ∧
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) ∧ (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩
    A).Nonempty).card) ∧ (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ K.image (Finset.map e.toEmbedding), 3 ≤ A.card → ∃ l r
    : Fin n, A = Finset.Icc l r) ∧ (¬ ∃ L R : Finset (Finset (Fin n)), L ∪ R = K ∧ Disjoint L R ∧ (∀ A ∈ L, ∀
    B ∈ L, A ≠ B → (A ∩ B).Nonempty) ∧ (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).Nonempty)) ∧ (¬ ∃ T ⊆ K, T.card = 3
    ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) ∧ (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧ Function.Injective L ∧
    Function.Injective R ∧ (∀ i j, L i ≠ R j) ∧ (∀ i, Disjoint (L i) (R i)) ∧ U ⊆ K ∧ 2 ≤ U.card ∧ (∀ A ∈ U, ∀
    B ∈ U, ¬ Disjoint A B) ∧ (∀ i, ∀ A ∈ U, ¬ Disjoint (L i) A) ∧ (∀ i, L i ∉ U) ∧ (∀ i, R i ∉ U) ∧ K.card =
    U.card + 2 * m ∧ U.card + m = n + 1 ∧ (¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ i ∈ A, w i = 1) ∧ (∀ a
    b, a ≠ b → Disjoint (L a) (L b) → ∀ y₁ ∈ U, ∀ y₂ ∈ U, y₁ ≠ y₂ → ¬ (Disjoint y₁ (R a) ∧ Disjoint y₂ (R b)))
    ∧ (∃ i j, i ≠ j ∧ Disjoint (L i) (L j) ∧ (∀ x ∈ U, ¬ Disjoint x (R i) ∧ ¬ Disjoint x (R j)) ∧ ((∃ k, k ≠ i
    ∧ k ≠ j ∧ Disjoint (L k) (R i)) ∨ (∃ a b, a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ Disjoint (L a) (L b))))) → (∃ a b : ℕ, 2
    ≤ a ∧ a+b ≤ m ∧ b < a ∧ ((r : ℤ)-1)^2*((a : ℤ)+(b : ℤ)+1) ≤ (m : ℤ)*((a : ℤ)-(b : ℤ)) ∧ ((r :
    ℤ)-1)^2*(2*(a : ℤ)+1)*((a : ℤ)+(b : ℤ)+1) ≤ 2*((a : ℤ)^2+1)*((a : ℤ)-(b : ℤ)) ∧ ((r : ℤ)-1)^2*(2*(a :
    ℤ)+1)*((a : ℤ)+1) ≤ 2*(a : ℤ)*((a : ℤ)^2+1) ∧ ((r : ℤ)-1)^2*(100*(a : ℤ)^2+323*(a : ℤ)+150) < 100*(a :
    ℤ)*((a : ℤ)^2+1) ∧ ((r : ℤ)-1)^2*(n : ℤ) < (((r : ℤ)-1)^2+(r : ℤ)^2)*((a : ℤ)-(b : ℤ))) → (∃ l r' : Fin (m
    + 1) → Finset (Fin n), (∀ i, l i ∈ K) ∧ (∀ i, r' i ∈ K) ∧ Function.Injective l ∧ Function.Injective r' ∧
    (∀ i j, l i ≠ r' j) ∧ ∀ i, Disjoint (l i) (r' i))

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n r K hr gap pack witness size linear degree many disorder nonsplit tri
    m L R U lk rk il ir apart matched sub hu2 um lm lo ro count total band weight five deadPair
  by_contra hn
  have hk : K.card = n+m+1 := by omega
  have hs := h1 n r m K hr size linear degree tri hk hn
  exact hn (h2 n r m K U L R
    ⟨hr,gap,pack,witness,size,linear,degree,disorder,nonsplit,tri,
     lk,rk,il,ir,apart,matched,sub,hu2,um,lm,lo,ro,count,total,weight,five,deadPair⟩ hs)

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
