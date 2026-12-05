import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3

/-! At a first crossing of three-term density, compare the number of parallel
triples a four-free set can maintain at every small shift with the number at
one shift chosen using the crossing. Uniform lower exponent two is sharp by
averaging ordinary pairs. A saving over the first power of the crossing density
would yield the desired strict comparison exponent. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2

open Erdos142 Finset

/-- Count ordered pairs of selected points with a prescribed displacement. -/
theorem pair_shift_sum (T : Finset ℕ) (I : Finset ℕ) :
    ∑ d ∈ I, (T.filter fun x => x+d ∈ T).card ≤ T.card^2 := by
  classical
  rw [← Finset.card_sigma, pow_two, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p : (d : ℕ) × ℕ => (p.2, p.2+p.1))
  · intro p hp
    obtain ⟨_, hm⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_product.mpr (Finset.mem_filter.mp hm)
  · rintro ⟨d,x⟩ _ ⟨e,y⟩ _ h
    change (x,x+d) = (y,y+e) at h
    have ⟨hxy, hsum⟩ := Prod.mk.inj h
    obtain rfl := hxy
    obtain rfl : d=e := by omega
    rfl

/-- A single shift attains the averaging bound simultaneously at all four spacings. -/
theorem common_shift (A : Finset ℕ) (Q : ℕ) (hQ : 0<Q) :
    ∃ d : ℕ, 0<d ∧ d≤Q ∧ ∀ s : ℕ, 0<s → s≤4 →
      Q*(1+(A.filter fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧
        x+d+s∈A ∧ x+d+2*s∈A).card) ≤
      Q+∑ i ∈ Icc 1 4, ((A.filter fun x => x+i∈A ∧ x+2*i∈A).card)^2 := by
  classical
  let I := Icc 1 Q
  let J := Icc 1 4
  let T (i : ℕ) := A.filter fun x => x+i∈A ∧ x+2*i∈A
  let w (d i : ℕ) := ((T i).filter fun x => x+d∈T i).card
  have hI : I.card = Q := by simp [I, Nat.card_Icc]
  have hi : I.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl,hQ⟩⟩
  have ht : ∑ d ∈ I, (∑ i ∈ J, w d i) ≤ ∑ i ∈ J, (T i).card^2 := by
    rw [sum_comm]
    exact sum_le_sum fun i _ => pair_shift_sum (T i) I
  have hm : ∑ d ∈ I, Q * (∑ i ∈ J, w d i) ≤ ∑ _d ∈ I, (∑ i ∈ J, (T i).card^2) := by
    rw [← mul_sum, sum_const, hI, Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_left _ ht
  obtain ⟨d,hd,h⟩ := exists_le_of_sum_le hi hm
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  refine ⟨d,hd₁,hd₂,?_⟩
  intro s hs hs'
  have hsingle : w d s ≤ ∑ i ∈ J, w d i :=
    single_le_sum (fun i _ => Nat.zero_le (w d i)) (mem_Icc.mpr ⟨hs,hs'⟩)
  have heq : (A.filter fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧
      x+d+s∈A ∧ x+d+2*s∈A) = (T s).filter (fun x => x+d∈T s) := by
    ext x
    simp only [T, mem_filter]
    tauto
  rw [heq, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left Q hsingle).trans h) Q


/-- In some four-free set, every short translation yields many parallel pairs
of triples with the same spacing at most four. The cost exponent can be made
arbitrarily close to the pair-counting exponent two. The added one handles
small intervals. A construction uses cyclic digits with uniformly many
representations of every difference, then independent affine images in
prime fibers, followed by six-point residue templates. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ d : ℕ, 0 < d → d ≤ max 1 (n / 1000000) →
        ∃ s : ℕ, 0 < s ∧ s ≤ 4 ∧
        c * n * ((r 4 n : ℝ) / n) ^ (2 + ε) ≤ (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2*s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2*s ∈ A).card : ℝ))

/-- At a first crossing, find one translation that suppresses all four local
patterns in a four-free set rich in short triples. Sparse short triples
are handled by the proved averaging lemma. A saving by a fixed positive power
over the three-term density is the remaining structural question. -/
def H2 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 0 < n →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      (max 1 (n/1000000) : ℕ) * ((n : ℝ) * ((1 : ℝ)/2^m)^(1+δ)) <
        ((max 1 (n/1000000) + ∑ i ∈ Icc 1 4,
          ((A.filter fun x => x+i∈A ∧ x+2*i∈A).card)^2 : ℕ) : ℝ) →
      ∃ d : ℕ, 0 < d ∧ d ≤ max 1 (n / 1000000) ∧
        ∀ s : ℕ, 0 < s → s ≤ 4 →
        (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2*s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2*s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H1 := by
  rintro construct ⟨δ, D, hδ, hD₁, suppress⟩
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD₁
  obtain ⟨c, hc, construct⟩ := construct δ hδ
  have ha : 0 < 2 + δ := by linarith
  have hu : 0 < 1 / (2 + δ) := by positivity
  have hθ : 1 / 2 < (1 + δ) / (2 + δ) := by
    apply (lt_div_iff₀ ha).mpr
    linarith
  refine ⟨(1 + δ) / (2 + δ), (D/c) ^ (1/(2+δ)), hθ, by positivity, ?_⟩
  intro m n hn heq hfirst
  obtain ⟨A, hA, hfree, lower⟩ := construct n hn

  let x := (r 4 n : ℝ) / n
  let y := (1 : ℝ) / 2 ^ m
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  let Q : ℕ := max 1 (n/1000000)
  let W := Q + ∑ i ∈ Icc 1 4, ((A.filter fun x => x+i∈A ∧ x+2*i∈A).card)^2
  let weight (d s : ℕ) : ℕ := 1+(A.filter fun x => x+s∈A ∧ x+2*s∈A ∧
    x+d∈A ∧ x+d+s∈A ∧ x+d+2*s∈A).card
  have hQ : 0 < Q := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  obtain ⟨d, hd, hlim, upper⟩ : ∃ d : ℕ, 0<d ∧ d≤Q ∧ ∀ s : ℕ, 0<s → s≤4 →
      (weight d s : ℝ) ≤ D*n*y^(1+δ) := by
    by_cases rich : (Q : ℝ) * (n * y^(1+δ)) < W
    · obtain ⟨d, hd, hlim, hh⟩ := suppress m n hn heq hfirst A hA hfree rich
      refine ⟨d,hd,hlim,?_⟩
      intro s hs hs'
      simpa only [weight, Nat.cast_add, Nat.cast_one] using hh s hs hs'
    · obtain ⟨d, hd, hlim, hh⟩ := common_shift A Q hQ
      refine ⟨d,hd,hlim,?_⟩
      intro s hs hs'
      have hnats : Q * weight d s ≤ W := hh s hs hs'
      have hreals : (Q : ℝ) * weight d s ≤ W := by exact_mod_cast hnats
      calc
        _ ≤ n*y^(1+δ) := (mul_le_mul_iff_right₀ hQ').mp (hreals.trans (le_of_not_gt rich))
        _ = 1*n*y^(1+δ) := by ring
        _ ≤ D*n*y^(1+δ) := by gcongr
  obtain ⟨s, hs, hfour, hmass⟩ := lower d hd hlim
  have hlower : c*n*x^(2+δ) ≤ (weight d s : ℝ) := by
    simpa only [weight, Nat.cast_add, Nat.cast_one] using hmass
  have hraw : c * n * x^(2+δ) ≤ D * n * y^(1+δ) := hlower.trans (upper s hs hfour)
  have hscaled : x^(2+δ) * c ≤ D * y^(1+δ) := by
    apply (mul_le_mul_iff_left₀ hn').mp
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hraw
  have hp : x^(2+δ) ≤ (D/c) * y^(1+δ) := by
    calc
      _ ≤ (D * y^(1+δ)) / c := (le_div_iff₀ hc).mpr hscaled
      _ = _ := by ring
  have hroot : x ≤ (D/c)^(1/(2+δ)) * y^((1+δ)/(2+δ)) := by
    calc
      x = (x^(2+δ))^(1/(2+δ)) := by
        rw [← Real.rpow_mul hx, mul_one_div_cancel ha.ne', Real.rpow_one]
      _ ≤ ((D/c)*y^(1+δ))^(1/(2+δ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hx _) hp hu.le
      _ = _ := by
        rw [Real.mul_rpow (by positivity : 0 ≤ D/c) (Real.rpow_nonneg hy _),
          ← Real.rpow_mul hy]
        congr 2
        ring
  have hfinal := (div_le_iff₀ hn').mp hroot
  dsimp [y] at hfinal
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hfinal

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2
