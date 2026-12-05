import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2

/-!
Use the least prime factor of 2q - 1 to describe the Buchstab transition
layer exactly. Repeated least factors are negligible: above a cutoff K,
their square multiples number at most 2N/K. Taking K = floor(log(N)^3)
makes this o(N/log(N)^2), while K^6 ≤ 2N eventually. The two remaining
bounds concern simple least factors in the two nonzero classes modulo 3.
-/

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H2_R1

open Finset Filter

private theorem reciprocal_tail (K L : ℕ) (hK : 0 < K) :
    (∑ j ∈ range L, 1 / (((K+j+1 : ℕ) : ℝ)^2)) ≤
      1/(K:ℝ) - 1/((K+L : ℕ) : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let x : ℝ := ((K+L : ℕ) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have step : 1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
      field_simp [hx.ne', (by positivity : x+1 ≠ 0)]
      nlinarith
    have hl := add_le_add ih step
    push_cast at hl ⊢
    dsimp [x] at hl
    push_cast at hl
    simp only [add_assoc] at hl ⊢
    linarith

private theorem square_block (N r : ℕ) (hr : 0 < r) :
    (((Icc 1 N).filter (fun q => r^2 ∣ 2*q-1)).card : ℝ) ≤
      (2*(N:ℝ))/(r:ℝ)^2 := by
  let B := (Icc 1 N).filter (fun q => r^2 ∣ 2*q-1)
  let e (q : ℕ) := (2*q-1)/r^2
  have eprod (q : ℕ) (hq : q ∈ B) : e q * r^2 = 2*q-1 :=
    Nat.div_mul_cancel (mem_filter.mp hq).2
  have count : B.card ≤ (Icc 1 ((2*N)/r^2)).card := by
    apply card_le_card_of_injOn e
    · intro q hq
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_filter.mp hq).1
      refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩
      by_contra! h
      have hz : e q = 0 := by omega
      have hp := eprod q hq
      rw [hz,zero_mul] at hp
      omega
    · intro q hq t ht he
      have hq' := eprod q hq
      have ht' := eprod t ht
      have hq0 := (mem_Icc.mp (mem_filter.mp hq).1).1
      have ht0 := (mem_Icc.mp (mem_filter.mp ht).1).1
      rw [he,ht'] at hq'
      omega
  have hcount : B.card ≤ (2*N)/r^2 := by simpa [Nat.card_Icc] using count
  change (B.card : ℝ) ≤ _
  apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
  exact_mod_cast (Nat.mul_le_mul_right (r^2) hcount).trans (Nat.div_mul_le_self _ _)

open scoped Classical in
private theorem square_layer (N K : ℕ) (hK : 0 < K) :
    (((Icc 1 N).filter (fun q => ∃ r : ℕ, K < r ∧ r ≤ 2*N ∧ r^2 ∣ 2*q-1)).card : ℝ)
      ≤ (2*(N:ℝ))/(K:ℝ) := by
  classical
  let B (j : ℕ) := (Icc 1 N).filter (fun q => (K+j+1)^2 ∣ 2*q-1)
  have sub : (Icc 1 N).filter (fun q => ∃ r : ℕ, K < r ∧ r ≤ 2*N ∧ r^2 ∣ 2*q-1) ⊆
      (range (2*N)).biUnion B := by
    intro q hq
    obtain ⟨hq, r, hrK, hrN, hqd⟩ := mem_filter.mp hq
    refine mem_biUnion.mpr ⟨r-K-1, mem_range.mpr (by omega), mem_filter.mpr ⟨hq,?_⟩⟩
    simpa only [show K+(r-K-1)+1 = r by omega] using hqd
  have hcard := (card_le_card sub).trans card_biUnion_le
  calc _ ≤ ∑ j ∈ range (2*N), ((B j).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ j ∈ range (2*N), (2*(N:ℝ))/(((K+j+1 : ℕ):ℝ)^2) :=
      sum_le_sum (fun j _ => square_block N (K+j+1) (by omega))
    _ = (2*(N:ℝ)) * ∑ j ∈ range (2*N), 1/(((K+j+1 : ℕ):ℝ)^2) := by
      rw [mul_sum]
      simp_rw [mul_one_div]
    _ ≤ _ := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := reciprocal_tail K (2*N) hK
      have hz : 0 ≤ 1/((K+2*N : ℕ):ℝ) := by positivity
      linarith

private theorem cutoff :
    ∀ᶠ N : ℕ in atTop, ∃ K : ℕ, 0 < K ∧ K^6 ≤ 2*N ∧
      (2*(N:ℝ))/(K:ℝ) ≤ (1:ℝ)/100 * (N:ℝ) / Real.log (N:ℝ)^2 := by
  have asym := (Real.isLittleO_pow_log_id_atTop (n := 18)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := asym.bound (show (0:ℝ) < 1 by norm_num)
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 202
  filter_upwards [hpow, hlog] with N hN hL
  let x := Real.log (N:ℝ)
  let K := ⌊x^3⌋₊
  have hx : 202 ≤ x := hL
  have hp : 0 < x := by linarith
  have hsmall : x^18 ≤ (N:ℝ) := by
    simpa [Function.comp_def, x, Real.norm_of_nonneg (show 0 ≤ x^18 by positivity)] using hN
  have hKlo := Nat.lt_floor_add_one (x^3)
  have hKhi : (K:ℝ) ≤ x^3 := Nat.floor_le (by positivity)
  have hcount : 200*x^2 ≤ (K:ℝ) := by
    change x^3 < (K:ℝ)+1 at hKlo
    have h1 : 1 ≤ x^2 := by nlinarith
    have h2 : 202*x^2 ≤ x^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]
    linarith
  have hKpos : 0 < K := by exact_mod_cast ((by positivity : 0 < 200*x^2).trans_le hcount)
  refine ⟨K,hKpos,?_,?_⟩
  · have h : (K:ℝ)^6 ≤ (x^3)^6 := pow_le_pow_left₀ (by positivity) hKhi _
    rw [← pow_mul] at h
    have : (K:ℝ)^6 ≤ (N:ℝ) := h.trans hsmall
    exact (show K^6 ≤ N by exact_mod_cast this).trans (by omega)
  · calc
      (2*(N:ℝ))/(K:ℝ) ≤ (2*(N:ℝ))/(200*x^2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcount
      _ = (1:ℝ)/100 * (N:ℝ) / Real.log (N:ℝ)^2 := by
        change _ = (1:ℝ)/100*(N:ℝ)/x^2
        ring

/-- Simple least factors congruent to one modulo three. -/
def H1 : Prop :=
  ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
    (((Icc ((N+2)/2) N).filter (fun q =>
      let a := 2*q-1
      let r := a.minFac
      Nat.Prime q ∧ q%3 = 1 ∧ 2*N < r^6 ∧ r^3 ≤ 2*N ∧ ¬ r^2 ∣ a ∧ r%3 = 1)).card : ℝ) ≤
      (119:ℝ)/200 * (N:ℝ) / Real.log (N:ℝ)^2

/-- Simple least factors congruent to two modulo three. -/
def H2 : Prop :=
  ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
    (((Icc ((N+2)/2) N).filter (fun q =>
      let a := 2*q-1
      let r := a.minFac
      Nat.Prime q ∧ q%3 = 1 ∧ 2*N < r^6 ∧ r^3 ≤ 2*N ∧ ¬ r^2 ∣ a ∧ r%3 = 2)).card : ℝ) ≤
      (119:ℝ)/200 * (N:ℝ) / Real.log (N:ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2.H2 := by
  classical
  rintro ⟨N₁,h₁⟩ ⟨N₂,h₂⟩
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp cutoff
  refine ⟨max (max N₀ 1000) (max N₁ N₂),?_⟩
  intro N hN
  have hN₀ : N₀ ≤ N := by omega
  have hN₁ : N₁ ≤ N := by omega
  have hN₂ : N₂ ≤ N := by omega
  have hN3 : 1000 ≤ N := by omega
  obtain ⟨K,hK,hK6,hKan⟩ := h₀ N hN₀
  let I := Icc ((N+2)/2) N
  let S := I.filter (fun q => q.Prime ∧
    (∀ r : ℕ, r.Prime → r^6 ≤ 2*N → ¬ r ∣ 2*q-1) ∧
    (∃ r : ℕ, r.Prime ∧ r^3 ≤ 2*N ∧ r ∣ 2*q-1))
  let A (j : ℕ) := I.filter (fun q =>
    let a := 2*q-1
    let r := a.minFac
    q.Prime ∧ q%3 = 1 ∧ 2*N < r^6 ∧ r^3 ≤ 2*N ∧ ¬ r^2 ∣ a ∧ r%3 = j)
  let R := (Icc 1 N).filter (fun q => ∃ r : ℕ, K < r ∧ r ≤ 2*N ∧ r^2 ∣ 2*q-1)
  have sub : S ⊆ R ∪ (A 1 ∪ A 2) := by
    intro q hq
    obtain ⟨hqI,hqP,hrough,⟨s,hsP,hs3,hsD⟩⟩ := mem_filter.mp hq
    obtain ⟨hql,hqh⟩ := mem_Icc.mp hqI
    let a := 2*q-1
    let r := a.minFac
    have ha : 2 ≤ a := by dsimp [a]; omega
    have hrP : r.Prime := Nat.minFac_prime (by omega)
    have hrD : r ∣ a := Nat.minFac_dvd a
    have hr6 : 2*N < r^6 := by
      by_contra! h
      exact hrough r hrP h hrD
    have hrs : r ≤ s := Nat.minFac_le_of_dvd hsP.two_le hsD
    have hr3 : r^3 ≤ 2*N := (Nat.pow_le_pow_left hrs 3).trans hs3
    have hm3 : ¬ 3 ∣ a := hrough 3 (by decide) (by omega)
    have hrmod : r%3 = 1 ∨ r%3 = 2 := by
      by_contra! h
      have hd : 3 ∣ r := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      exact hm3 (hd.trans hrD)
    have hqmod : q%3 = 1 := by
      have hqn : ¬ 3 ∣ q := fun hd => by
        have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp hd
        omega
      have ha3 := mt Nat.dvd_iff_mod_eq_zero.mpr hm3
      have hq3 := mt Nat.dvd_iff_mod_eq_zero.mpr hqn
      dsimp [a] at ha3
      omega
    by_cases hsq : r^2 ∣ a
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hqh⟩,r,?_,?_,hsq⟩
      · by_contra! h
        exact (Nat.not_lt_of_ge (le_trans (Nat.pow_le_pow_left h 6) hK6)) hr6
      · exact (Nat.le_of_dvd (by omega) hrD).trans (by dsimp [a]; omega)
    · apply mem_union_right
      rcases hrmod with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hqI,hqP,hqmod,hr6,hr3,hsq,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hqI,hqP,hqmod,hr6,hr3,hsq,h⟩)
  have hcount : S.card ≤ R.card + (A 1).card + (A 2).card := by
    have h := (card_le_card sub).trans (card_union_le _ _)
    have hh := card_union_le (A 1) (A 2)
    omega
  have hcount' : (S.card:ℝ) ≤ (R.card:ℝ) + ((A 1).card:ℝ) + ((A 2).card:ℝ) := by
    exact_mod_cast hcount
  have hR : (R.card:ℝ) ≤ (1:ℝ)/100 * (N:ℝ) / Real.log (N:ℝ)^2 :=
    (square_layer N K hK).trans hKan
  have hA₁ : ((A 1).card:ℝ) ≤ (119:ℝ)/200 * (N:ℝ) / Real.log (N:ℝ)^2 :=
    h₁ N hN₁
  have hA₂ : ((A 2).card:ℝ) ≤ (119:ℝ)/200 * (N:ℝ) / Real.log (N:ℝ)^2 :=
    h₂ N hN₂
  change (S.card:ℝ) ≤ _
  calc
    _ ≤ (R.card:ℝ) + ((A 1).card:ℝ) + ((A 2).card:ℝ) := hcount'
    _ ≤ (1:ℝ)/100 * (N:ℝ) / Real.log (N:ℝ)^2 +
        (119:ℝ)/200 * (N:ℝ) / Real.log (N:ℝ)^2 +
        (119:ℝ)/200 * (N:ℝ) / Real.log (N:ℝ)^2 :=
      add_le_add (add_le_add hR hA₁) hA₂
    _ = _ := by ring

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H2_R1

