import FormalConjectures.ErdosProblems.«875»

/-! Block construction with a digit decoder; the n-th element is bounded directly.

Block n consists of the multiples w Q of Q = Q n with K² < w ≤ K² + K, K = K n = ⌊Q n ^ (1/√6)⌋ + 1,
and Q (n+1) = 4 K³ Q.  By induction on n there is one function f that recovers the cardinality of
every finite set of elements of the first n blocks from its sum: the next stage sends x to
f (x mod Q) + x / ((K² + 1) Q).  For the gaps, let a be the n-th element and suppose a > n ^ c.  With
u = 4 n ^ (3 + √6), induction on i gives Q i ≤ u for all i: then K i ≤ 2 u ^ (1/√6), so block i lies
below 8 u ^ (1 + 2/√6) = C n ^ (5 + 2√6) ≤ n ^ c < a, hence K i ≤ n and Q (i+1) ≤ 4 n³ n ^ √6 = u.
This contradicts i < Q i.

Reused from the incumbent proof (by @OrangeHeadz, in the style of Erdős, Nicolas and Sárközy): blocks
of multiples of D with quotients just above K², each D exceeding the sum of all earlier elements and
growing like a constant times D K³; the splitting of a finite set into the part in the last block and
the rest; the recursive decoder for the number of terms, reading the lower part modulo D and the
block count from the quotient; comparing n with the sizes of consecutive blocks, with the exponent
identity giving 5 + 2√6; bounding a gap by the n-th element.
Reused from our own proof of the sibling erdos_nicolas_sarkozy, which this adapts: the recursive
choice of K from Q by a floor, the form of the decoder induction, the bound Q ≤ K ^ √6, the use of the
sum itself as a bound on the block index, and the induction replacing the search for a block index.
New here: the decoder step uses only divisibility by Q and bounds on elements of a block (no
reindexing of the sum), and the induction Q i ≤ u with the direct bound on the n-th element. -/

open Finset Real
theorem OMA.solution : type_of% @Erdos875.erdos_875.variants.polynomial_gaps := by
  intro c r
  have h := sq_sqrt (by simp : (0:ℝ) ≤ 6)
  have p : 0 < √6 := by simp
  generalize √6 = s at *
  obtain ⟨Q,K,O,E,R⟩ : ∃ Q K : ℕ → ℕ, Q 0 = 1 ∧ (∀ n, K n = ⌊(Q n:ℝ)^s⁻¹⌋₊+1) ∧ ∀ n, Q (n+1) = 4*K n^3*Q n :=
    ⟨Nat.rec 1 fun _ q => 4*(⌊(q:ℝ)^s⁻¹⌋₊+1)^3*q,_,rfl,fun _ => rfl,fun _ => rfl⟩
  let B (n : ℕ) := (Ioc (K n^2) (K n^2+K n)).image (·*Q n)
  let A : Set ℕ := {x | ∃ i, x ∈ B i}
  have k n : 1 ≤ K n := by simp [E]
  have q (n : ℕ) : n < Q n := n.rec (by simp [O]) fun n i => by
    rw [R]
    nlinarith [Nat.one_le_pow 3 _ (k n)]
  have I n : #(B n) = K n := by simp [B,card_image_of_injective _ (mul_left_injective₀ (q n).ne_bot)]
  have b {n z} (g : z ∈ B n) : Q n ∣ z ∧ (K n^2+1)*Q n ≤ z ∧ z ≤ (K n^2+K n)*Q n := by
    obtain ⟨j,h,rfl⟩ := mem_image.1 g
    have h := mem_Ioc.1 h
    exact ⟨dvd_mul_left ..,mul_le_mul_left h.1 _,mul_le_mul_left h.2 _⟩
  have l {n z} (g : z ∈ B n) : n < z := by nlinarith [b g,q n]
  have P (n : ℕ) : ∃ f : ℕ → ℕ, ∀ S ⊆ (range n).biUnion B, ∑ x ∈ S, x < Q n ∧ f (∑ x ∈ S, x) = #S :=
    n.rec ⟨0, by simp [O]⟩ fun n ⟨f,i⟩ => by
      refine ⟨fun x => f (x%Q n)+x/((K n^2+1)*Q n), fun S h => ?_⟩
      rw [range_add_one,biUnion_insert] at h
      obtain ⟨v,l⟩ := i _ (sdiff_le_iff.2 h)
      have a := I n ▸ card_le_card (inter_subset_right : S ∩ B n ⊆ B n)
      have g x (h : x ∈ S ∩ B n) := b (mem_inter.1 h).2
      have d := sum_le_card_nsmul _ _ _ fun x h => (g x h).2.2
      have e := card_nsmul_le_sum _ _ _ fun x h => (g x h).2.1
      obtain ⟨t,T⟩ := dvd_sum fun x h => (g x h).1
      rw [← card_sdiff_add_card_inter S (B n),← sum_inter_add_sum_sdiff S (B n),← l]
      rw [T,smul_eq_mul] at d e
      rw [T]
      have w x := Nat.mul_le_mul_right (x*Q n) (k n)
      constructor
      · rw [R]
        grw [a] at d
        nlinarith [w 1,w (K n),w (K n^2)]
      · simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt v]
        rw [Nat.div_eq_of_lt_le (e.trans (Nat.le_add_right ..)) (by nlinarith [Nat.mul_le_mul_right (K n*Q n) a])]
  choose f i using P
  have D S (g : ↑S ⊆ A) : f (∑ x ∈ S, x) (∑ x ∈ S, x) = #S := (i _ S fun x y =>
    let ⟨i,h⟩ := g y
    mem_biUnion.2 ⟨i,mem_range.2 ((l h).trans_le (single_le_sum (f := fun x => x) (by simp) y)),h⟩).2
  have J : A.Infinite := Set.infinite_of_forall_exists_gt fun n =>
    have ⟨z,g⟩ := card_pos.1 (I n ▸ k n)
    ⟨z,⟨n,g⟩,l g⟩
  refine ⟨A,J,fun _ _ _ _ n => Set.disjoint_left.2 ?_,?_⟩
  · rintro _ ⟨S,g,rfl,rfl⟩ ⟨T,h,rfl,e⟩
    exact n ((D S g).symm.trans (e ▸ D T h))
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 r)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (8*4^(s⁻¹+s⁻¹+1)),Filter.eventually_ge_atTop 1] with n x y
  refine (Nat.cast_le.2 (Nat.sub_le _ _)).trans (le_of_not_gt fun H => ?_)
  have y : 1 ≤ (n:ℝ) := by simpa
  let u := 4*(n:ℝ)^(3+s)
  have w : 1 ≤ u := by linarith [one_le_rpow y (by positivity : 0 ≤ 3+s)]
  have U : 0 < u := by linarith
  have v : 0 ≤ s⁻¹ := by positivity
  have z := one_le_rpow w v
  have F : 8*(u^s⁻¹)^2*u ≤ n^c := calc
    _ = 8*u^(s⁻¹+s⁻¹+1) := by rw [rpow_add_one U.ne',rpow_add U]; ring
    _ = _*(n:ℝ)^(5+2*s) := by
      rw [mul_rpow (by simp) (by positivity),← rpow_mul (by simp),show (3+s)*(s⁻¹+s⁻¹+1) = 5+2*s by field_simp; linear_combination -h]
      exact (mul_assoc ..).symm
    _ ≤ (n:ℝ)^(c-(5+2*s))*n^(5+2*s) := by gcongr; exact x
    _ = _ := by rw [← rpow_add (by positivity),sub_add_cancel]
  have L (i : ℕ) : Q i ≤ u := i.rec (by simpa [O]) fun i l => by
    have t : K i ≤ 2*u^s⁻¹ := by
      push_cast [E]
      linarith [Nat.floor_le (by positivity : 0 ≤ (Q i:ℝ)^s⁻¹),rpow_le_rpow (by simp) l v]
    have : (K i^2+K i:ℝ) ≤ 8*(u^s⁻¹)^2 := by nlinarith
    have C : K i ≤ n := by
      classical
      rw [← I,← Nat.count_nth_of_infinite J n,Nat.count_eq_card_filter_range]
      refine card_le_card fun z g => mem_filter.2 ⟨mem_range.2 (Nat.cast_lt.1 ((le_trans ?_ ((mul_le_mul this l (by simp) (by positivity)).trans F)).trans_lt H)),i,g⟩
      exact_mod_cast (b g).2.2
    have : (Q i:ℝ) ≤ K i^s := (rpow_inv_le_iff_of_pos (by simp) (by simp) p).1 (by simpa [E] using (Nat.lt_floor_add_one _).le)
    rw [R]
    push_cast
    calc
      _ ≤ 4*(n:ℝ)^3*n^s := by grw [this]; gcongr
      _ = u := by simp only [u]; rw [rpow_add (by positivity),rpow_ofNat]; ring
  exact (Nat.cast_le.1 ((L _).trans (Nat.le_ceil u))).not_gt (q _)
