import OMAStatements.S_oeis_a204215

/-! Count six-step excursions by their middle height. The three-step
prefix has three counting regimes. Summing the squares of the counts gives
R. H. Hardin's quintic and proves Colin Barker's generating function and
recurrence from OEIS A204215. The series has its constant term set to zero
as required by the offset. -/

namespace ExcursionPrefix

open Finset OMA.S_oeis_a204215

def fibre (n h : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1) ×ˢ range (2*n+1)).filter fun p =>
    p.1 ≤ p.2+n ∧ p.2 ≤ p.1+n ∧ p.2 ≤ h+n ∧ h ≤ p.2+n)

def F (n h : ℕ) : ℕ := (fibre n h).card

def weight (n v : ℕ) : ℚ := (n:ℚ)+1-((v-n : ℕ):ℚ)
def cumulative (n m : ℕ) : ℚ := ∑ v ∈ range m, weight n v

theorem prefix_sum (n h : ℕ) (hh : h ≤ 3*n) :
    (F n h : ℚ) = cumulative n (min (2*n) (h+n) + 1) - cumulative n (h-n) := by
  let s := Icc (h-n) (min (2*n) (h+n))
  have hm : (fibre n h : Set (ℕ × ℕ)).MapsTo Prod.snd s := by
    rintro ⟨u,v⟩ hp
    simp only [fibre, coe_filter, Set.mem_ofPred_eq, mem_product, mem_range] at hp
    simp only [s, coe_Icc, Set.mem_Icc, le_min_iff]
    omega
  have hc : (F n h : ℚ) = ∑ v ∈ s, weight n v := by
    rw [F, card_eq_sum_card_fiberwise hm]
    push_cast
    refine sum_congr rfl fun v hv => ?_
    have hv' : h-n ≤ v ∧ v ≤ 2*n ∧ v ≤ h+n := by simpa [s, le_min_iff] using hv
    rw [show (fibre n h).filter (fun p => p.2 = v) = Icc (v-n) n ×ˢ {v} by
      ext ⟨a,b⟩
      simp only [fibre,mem_filter,mem_product,mem_range,mem_Icc,mem_singleton]
      omega, card_product, card_singleton, mul_one, Nat.card_Icc,
      Nat.cast_sub (by omega : v-n ≤ n+1)]
    simp [weight]
  rw [hc, show s = Ico (h-n) (min (2*n) (h+n)+1) by ext v; simp [s],
    sum_Ico_eq_sub _ (by omega)]
  rfl

theorem cumulative_low (n m : ℕ) (hm : m ≤ n+1) :
    cumulative n m = (m:ℚ)*(n+1) := by
  rw [cumulative, sum_congr rfl fun v hv => show weight n v = n+1 by
    simp [weight, show v - n = 0 by simp at hv; omega]]
  simp
  ring

theorem cumulative_high (n t : ℕ) :
    cumulative n (n+t) = ((n:ℚ)+t)*(n+1) - (t:ℚ)*(t-1)/2 := by
  induction t with
  | zero => simpa using cumulative_low n n (by omega)
  | succ t ih =>
    rw [← add_assoc, cumulative, sum_range_succ, ← cumulative, ih]
    simp only [weight, Nat.add_sub_cancel_left, Nat.cast_succ]
    ring

theorem low (n h : ℕ) (hh : h ≤ n) :
    (F n h : ℚ) = ((n:ℚ)+1)^2 + h*((n:ℚ)+1) - (h:ℚ)*(h+1)/2 := by
  rw [prefix_sum n h (by omega), min_eq_right (by omega), show h-n=0 by omega,
    show h+n+1 = n+(h+1) by omega, cumulative_high, cumulative_low n 0 (by omega)]
  push_cast
  ring

theorem middle (n t : ℕ) (ht : t ≤ n) :
    (F n (n+t) : ℚ) = ((n:ℚ)+1)*(3*n+2-2*t)/2 := by
  rw [prefix_sum n (n+t) (by omega), min_eq_left (by omega), Nat.add_sub_cancel_left,
    show 2*n+1=n+(n+1) by omega, cumulative_high, cumulative_low n t (by omega)]
  push_cast
  ring

theorem high (n t : ℕ) (ht : t ≤ n) :
    (F n (2*n+t) : ℚ) = ((n:ℚ)-t+1)*(n-t+2)/2 := by
  rw [prefix_sum n (2*n+t) (by omega), min_eq_left (by omega),
    show 2*n+t-n=n+t by omega, show 2*n+1=n+(n+1) by omega, cumulative_high, cumulative_high]
  push_cast
  ring

theorem steps {x y n : ℕ} :
    |(x : ℤ) - y| ≤ (n : ℤ) ↔ x ≤ y+n ∧ y ≤ x+n := by
  rw [abs_le]
  omega

theorem fibre_member {n h x y : ℕ} :
    (x,y) ∈ fibre n h ↔
      x ≤ n ∧ y ≤ 2*n ∧ x ≤ y+n ∧ y ≤ x+n ∧ y ≤ h+n ∧ h ≤ y+n := by
  simp [fibre, and_assoc]

def build (z : Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) : Fin 7 → ℕ :=
  ![0, z.2.1.1, z.2.1.2, z.1, z.2.2.2, z.2.2.1, 0]

theorem count_by_height (n : ℕ) : a n = ∑ h ∈ range (3*n+1), (F n h)^2 := by
  classical
  have eq : (↑(((range (3*n+1)).sigma fun h => fibre n h ×ˢ fibre n h).image build) :
      Set (Fin 7 → ℕ)) = arrays n := by
    ext v
    simp only [coe_image, Set.mem_image, mem_coe, mem_sigma, mem_range, mem_product]
    constructor
    · rintro ⟨⟨h,⟨⟨x,y⟩,⟨z,w⟩⟩⟩,⟨_,l,r⟩,rfl⟩
      dsimp only at l r
      obtain ⟨xN,yN,xy,yx,yh,hy⟩ := fibre_member.mp l
      obtain ⟨zN,wN,zw,wz,wh,hw⟩ := fibre_member.mp r
      refine ⟨rfl,rfl,fun i j eq => steps.mpr ?_⟩
      fin_cases i <;> fin_cases j <;> norm_num at eq <;> norm_num [build] <;> omega
    · rintro ⟨e0,e6,ls⟩
      have l := fun i j e => steps.mp (ls i j e)
      have := l 0 1 rfl
      have := l 1 2 rfl
      have := l 2 3 rfl
      have := l 3 4 rfl
      have := l 4 5 rfl
      have := l 5 6 rfl
      refine ⟨⟨v 3,(v 1,v 2),(v 5,v 4)⟩,⟨by dsimp; omega, fibre_member.mpr (by dsimp; omega),
        fibre_member.mpr (by dsimp; omega)⟩,?_⟩
      funext i
      fin_cases i <;> simp [build, e0, e6]
  unfold a
  rw [← eq, Set.ncard_coe_finset, card_image_of_injective]
  · simp [card_sigma, F, pow_two]
  rintro ⟨h,⟨⟨x,y⟩,⟨z,w⟩⟩⟩ ⟨h',⟨⟨x',y'⟩,⟨z',w'⟩⟩⟩ eq
  simp_all [build, funext_iff, Fin.forall_fin_succ]

def squareTotal (x t : ℚ) : ℚ :=
  ((x+1)^2 + t*(x+1) - t*(t+1)/2)^2 +
  ((x+1)*(3*x+2-2*t)/2)^2 + ((x-t+1)*(x-t+2)/2)^2

def P (x : ℚ) : ℚ :=
  (176*x^5+665*x^4+1020*x^3+805*x^2+334*x+60)/60

theorem quartic (n : ℕ) : (a n : ℚ) = P n := by
  have hs (m : ℕ) : ∑ k ∈ range m, squareTotal n ((k:ℚ)+1) =
      (m*(94+490*n+910*n^2+720*n^3+210*n^4) - m^2*(45+150*n+150*n^2+60*n^3)
        + m^3*(20+50*n+50*n^2) - m^4*(15+30*n) + 6*m^5)/60 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,squareTotal]
      push_cast
      ring
  rw [count_by_height, show 3*n+1 = (1+n+n)+n by omega, sum_range_add, sum_range_add,
    sum_range_add, sum_range_one]
  push_cast
  rw [add_assoc, add_assoc, ← sum_add_distrib, ← sum_add_distrib,
    show ∑ k ∈ range n, _ = ∑ k ∈ range n, squareTotal n ((k:ℚ)+1) from sum_congr rfl fun k hk => by
      have hkn : k+1 ≤ n := mem_range.mp hk
      rw [show 1+k = k+1 by omega, low n (k+1) hkn,
        show 1+n+k = n+(k+1) by omega, middle n (k+1) hkn,
        show 1+n+n+k = 2*n+(k+1) by omega, high n (k+1) hkn, squareTotal]
      push_cast
      ring, hs, low n 0 (by omega), P]
  push_cast
  ring

end ExcursionPrefix

open PowerSeries OMA.S_oeis_a204215 ExcursionPrefix in
theorem OMA.solution : type_of% @OMA.S_oeis_a204215.main := by
  refine ⟨?_,fun n hn => ?_⟩
  · have expand (f : PowerSeries ℚ) : f * (1 - X)^6 =
        f - (6:ℕ) • (f*X^1) + (15:ℕ) • (f*X^2) - (20:ℕ) • (f*X^3) +
          (15:ℕ) • (f*X^4) - (6:ℕ) • (f*X^5) + f*X^6 := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have right : X * (51 + 167*X + 135*X^2 - 6*X^3 + 6*X^4 - X^5) =
        (51:ℕ) • (X:PowerSeries ℚ)^1 + (167:ℕ) • X^2 + (135:ℕ) • X^3 -
          (6:ℕ) • X^4 + (6:ℕ) • X^5 - X^6 := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [expand, right]
    ext k
    simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,coeff_mk, quartic]
    by_cases low : k ≤ 6
    · interval_cases k <;> norm_num [P]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 7 := ⟨k - 7, by omega⟩
      simp [P]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    apply Rat.intCast_injective
    simp [quartic, P]
    ring
