import FormalConjectures.ErdosProblems.«875»

/-! Block construction with a digit decoder.

Block n consists of the multiples (j + K² + 1) Q of Q = Q n with j < K = K n, where
K n = ⌊Q n ^ (1/√6)⌋ + 1 and Q (n+1) = (K n + 1)³ Q n.  By induction on n there is one function f
that recovers the cardinality of every finite set of elements of the first n blocks from its sum:
f at the next stage sends x to f (x mod Q) + (x / Q) / (K² + 1).  Since Q n ≤ K n ^ √6, the sizes
of consecutive blocks are comparable up to the power 5 + 2√6, which gives the counting bound.

Reused from the incumbent proof: the idea of encoding the number of selected elements from each
block in its sum, with blocks of multiples (K² + j) Q; the induction over prefixes of blocks with
the invariant that sums stay below Q, the splitting of a set into its part in the last block and
the rest, with the lower part read off modulo Q and the block count from the top digit; the cubic
growth of Q in K; a single block as lower bound for the counting function; choosing the index i
with the height of block i at most x and that of block i+1 above x; the growth ratio 1 + √6/2 of
the scales (here implicit in the recursion) and the final raising to the power 5 - 2√6.
New here: the explicit decoding function (instead of comparing two sets), the recursive choice of
K from Q by a floor (instead of separate floor sequences of exponents), and the induction that
replaces the search for i. -/

open Finset Real
theorem OMA.solution : type_of% @Erdos875.erdos_875.variants.erdos_nicolas_sarkozy := by
  have h := sq_sqrt (by simp : (0:ℝ) ≤ 6)
  have p : 0 < √6 := by simp
  generalize √6 = s at *
  obtain ⟨Q,K,O,E,R⟩ : ∃ Q K : ℕ → ℕ, 0 < Q 0 ∧ (∀ n, K n = ⌊(Q n:ℝ)^s⁻¹⌋₊+1) ∧ ∀ n, Q (n+1) = (K n+1)^3*Q n :=
    ⟨Nat.rec 1 fun _ q => (⌊(q:ℝ)^s⁻¹⌋₊+2)^3*q,_,one_pos,fun _ => rfl,fun _ => rfl⟩
  let B (n : ℕ) := (range (K n)).image fun j => (j+(K n^2+1))*Q n
  let A : Set ℕ := {x | ∃ i, x ∈ B i}
  have q (n : ℕ) : n < Q n := n.rec O fun n i => by
    rw [R]
    nlinarith [Nat.pow_le_pow_left (show 2 ≤ K n+1 by simp [E]) 3]
  have I n : Function.Injective fun j => (j+(K n^2+1))*Q n := fun a b e => by
    simpa [(q n).pos.ne'] using e
  have b {n z} (g : z ∈ B n) : n < z ∧ z ≤ (K n+1)^2*Q n := by
    obtain ⟨j,h,rfl⟩ := mem_image.1 g
    have := mem_range.1 h
    constructor <;> nlinarith [q n]
  have P (n : ℕ) : ∃ f : ℕ → ℕ, ∀ S ⊆ (range n).biUnion B, ∑ x ∈ S, x < Q n ∧ f (∑ x ∈ S, x) = #S :=
    n.rec ⟨0, fun S h => by simp [show S = ∅ by simpa using h, O]⟩ fun n ⟨f,i⟩ => by
      refine ⟨fun x => f (x%Q n)+x/Q n/(K n^2+1), fun S h => ?_⟩
      rw [range_add_one,biUnion_insert] at h
      obtain ⟨v,l⟩ := i _ (sdiff_le_iff.2 h)
      obtain ⟨W,w,e⟩ := subset_image_iff.1 (inter_subset_right : S ∩ B n ⊆ B n)
      have c := card_sdiff_add_card_inter S (B n)
      have d := sum_inter_add_sum_sdiff S (B n) fun x => x
      have a := (card_le_card w).trans_eq (card_range _)
      have t : ∑ x ∈ W, x ≤ #W*K n := sum_le_card_nsmul W _ _ fun j g => (mem_range.1 (w g)).le
      rw [← e,card_image_of_injective _ (I n)] at c
      rw [add_comm,← e,sum_image (I n).injOn,← sum_mul,sum_add_distrib,sum_const,smul_eq_mul] at d
      have u : ∑ x ∈ W, x < K n^2+1 := by nlinarith
      rw [← d,← c,← l]
      constructor
      · rw [R]
        nlinarith [Nat.mul_le_mul_right (Q n) (show ∑ x ∈ W, x+#W*(K n^2+1)+1 ≤ (K n+1)^3 by nlinarith)]
      · simp [Nat.add_mul_div_right, (q n).pos, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, v, u]
  have D S (g : ↑S ⊆ A) : S ⊆ (range (∑ x ∈ S, x)).biUnion B := fun x y =>
    let ⟨i,h⟩ := g y
    mem_biUnion.2 ⟨i,mem_range.2 ((b h).1.trans_le (single_le_sum (f := fun x => x) (by simp) y)),h⟩
  have m n : _ ∈ B n := mem_image_of_mem _ (mem_range.2 (by simp [E] : 0 < K n))
  refine ⟨A,Set.infinite_of_forall_exists_gt fun n => ⟨_,⟨n,m n⟩,(b (m n)).1⟩,?_,
    (9^(5-2*s)*8^((s⁻¹+s⁻¹+1)*(5-2*s)))⁻¹,by positivity,?_⟩
  · refine fun r _ t _ n => Set.disjoint_left.2 ?_
    rintro _ ⟨S,g,rfl,rfl⟩ ⟨T,h,rfl,e⟩
    obtain ⟨f,i⟩ := P (∑ x ∈ S, x)
    exact n ((i S (D S g)).2.symm.trans (e ▸ (i T (e ▸ D T h)).2))
  filter_upwards [Filter.eventually_ge_atTop ((K 0+1)^2*Q 0)] with x y
  by_contra H
  have L (i : ℕ) : (K i+1)^2*Q i ≤ x := i.rec y fun i l => by
    by_contra! n
    have C := Set.ncard_le_ncard (s := B i) (t := A ∩ Set.Iic x) fun z g => ⟨⟨i,g⟩,(b g).2.trans l⟩
    rw [Set.ncard_coe_finset,card_image_of_injective _ (I i),card_range] at C
    refine H (le_trans ?_ (Nat.cast_le.2 C))
    have k : 1 ≤ (K i:ℝ) := by simp [E]
    let u := 8*(K i:ℝ)^(3+s)
    have U : 0 < u := by positivity
    have f : (Q (i+1):ℝ) ≤ u := by
      have : (Q i:ℝ) ≤ K i^s := (rpow_inv_le_iff_of_pos (by simp) (by simp) p).1 (by simpa [E] using (Nat.lt_floor_add_one _).le)
      rw [R]
      push_cast
      calc
        _ ≤ (2*K i:ℝ)^3*K i^s := by gcongr; linarith
        _ = _ := by simp only [u]; rw [rpow_add (by positivity),rpow_ofNat]; ring
    have v : 0 ≤ s⁻¹ := by positivity
    have w := one_le_rpow (Nat.one_le_cast.2 (q (i+1)).pos) v
    have g : (K (i+1):ℝ)+1 ≤ 3*u^s⁻¹ := by
      push_cast [E]
      linarith [Nat.floor_le (zero_le_one.trans w), rpow_le_rpow (by simp) f v]
    have z : (x:ℝ) ≤ 9*u^(s⁻¹+s⁻¹+1) := calc
      _ ≤ ((K (i+1)+1)^2*Q (i+1):ℝ) := by exact_mod_cast n.le
      _ ≤ (3*u^s⁻¹)^2*u := by gcongr
      _ = _ := by rw [rpow_add_one U.ne',rpow_add U]; ring
    have z := rpow_le_rpow (by simp) z (by nlinarith : 0 ≤ 5-2*s)
    simp (disch := positivity) only [u,mul_rpow,← rpow_mul,show (3+s)*((s⁻¹+s⁻¹+1)*(5-2*s)) = 1 by field_simp; linear_combination (-2*s-5)*h,rpow_one,mul_assoc] at z
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  exact ((b (m x)).1.trans_le ((b (m x)).2.trans (L x))).false
