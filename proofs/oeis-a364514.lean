import OMAStatements.S_oeis_a364514
import Mathlib

/-! Peter Bala's supercongruence for OEIS A364514. The binomial formula and factorial evaluation are due to Bala (https://oeis.org/A364514). We check the recurrence by telescoping and clear the prime-to-p factors using signed doubling. -/

namespace OMA.A364514
open Finset OMA.S_oeis_a364514

private def C (n j : ℕ) : ℤ := n.choose j

private theorem right (n j : ℕ) : C n (j+1) * (j+1 : ℤ) = C n j * (n-j : ℤ) := by
  by_cases h : j ≤ n
  · have t := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n j)
    simpa [C, Nat.cast_sub h] using t
  · simp [C,Nat.choose_eq_zero_of_lt (by omega : n<j),Nat.choose_eq_zero_of_lt (by omega : n<j+1)]

private theorem up (n j : ℕ) : C n j * (n+1 : ℤ) = C (n+1) j * ((n:ℤ)+1-j) := by
  by_cases h : j ≤ n+1
  · have t := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq n j)
    simpa [C, Nat.cast_sub h] using t
  · simp [C,Nat.choose_eq_zero_of_lt (by omega : n<j),Nat.choose_eq_zero_of_lt (by omega : n+1<j)]

private theorem upTwo (n j : ℕ) : C n j * (((n:ℤ)+1)*(n+2)) =
    C (n+2) j * ((n:ℤ)+2-j) * ((n:ℤ)+1-j) := by
  have t := up (n+1) j
  push_cast at t
  linear_combination ((n:ℤ)+2) * up n j + ((n:ℤ)+1-j) * t

private def f (n j : ℕ) : ℤ := (-1)^(j+1) * C n j ^ 2 * C (n+2) (j+1)

private theorem along (n j : ℕ) : f n (j+1) * ((j:ℤ)+1)^2 * (j+2) =
    -f n j * ((n:ℤ)-j)^2 * ((n:ℤ)+1-j) := by
  have h := right (n+2) (j+1)
  push_cast at h
  calc
    _ = -((-1:ℤ)^(j+1)) * (C n (j+1) * ((j:ℤ)+1))^2 *
          (C (n+2) (j+1+1) * ((j:ℤ)+1+1)) := by unfold f; rw [pow_succ (-1:ℤ) (j+1)]; ring
    _ = _ := by rw [right, h]; unfold f; ring

private def den (n : ℤ) : ℤ := (n-1)^2*(n-2)^2*n*(n+1)

private theorem across (m j : ℕ) : f m j * den (m+3) =
    f (m+2) j * ((m:ℤ)+2-j)^3 * ((m:ℤ)+1-j)^2 * ((m:ℤ)+3-j) := by
  have h := upTwo (m+2) (j+1)
  push_cast at h
  calc
    _ = (-1:ℤ)^(j+1) * (C m j * (((m:ℤ)+1)*(m+2)))^2 *
          (C (m+2) (j+1) * (((m:ℤ)+2+1)*(m+2+2))) := by unfold f den; ring
    _ = _ := by rw [upTwo, h]; unfold f; ring

private def q (n u : ℤ) : ℤ :=
  2*n-3*n^2-n^3+3*n^4-n^5 + (2-7*n+n^2+7*n^3-3*n^4)*u +
  (-2+3*n+11*n^2-6*n^3)*u^2 + (-3+12*n-9*n^2)*u^3 + (3-9*n)*u^4

private def A (n : ℤ) : ℤ := n*(n-1)^2
private def B (n : ℤ) : ℤ := (3*n-1)*(3*n-5)*(3*n-6)

private theorem polynomial (n k : ℤ) : (n-2)*
    (-((n-k)^2*(n+1-k))*q n (n-k-1) - (k-1)^2*k*q n (n-k)) =
    den n * A n + B n * ((n-k)^3*(n-k-1)^2*(n+1-k)) := by unfold q den A B; ring

private def g (m j : ℕ) : ℤ :=
  f (m+2) j * (j:ℤ)^2 * (j+1) * ((m:ℤ)+1) * q (m+3) ((m:ℤ)+2-j)

private theorem localDiff (m j : ℕ) : g m (j+1) - g m j =
    den (m+3) * (A (m+3)*f (m+2) j + B (m+3)*f m j) := by
  have h := along (m+2) j
  push_cast at h
  have d := polynomial ((m:ℤ)+3) ((j:ℤ)+1)
  unfold g
  push_cast
  have x : ((m:ℤ)+3)-((j:ℤ)+1) = (m:ℤ)+2-j := by ring
  have z : ((m:ℤ)+2-j)-1 = (m:ℤ)+1-j := by ring
  rw [x,z] at d
  rw [show (m:ℤ)+2-((j:ℤ)+1) = (m:ℤ)+1-j by ring]
  linear_combination (f (m+2) j) * d + (((m:ℤ)+1)*q (m+3) ((m:ℤ)+1-j))*h - B (m+3)*(across m j)

private theorem sum_as (n : ℕ) : a (n+1) = ∑ j ∈ range (n+1), f n j := by
  rw [a, Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.choose_succ_self, Nat.cast_zero, pow_two,
    mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa using hj
  simp [f,C,Nat.choose_symm hj',pow_two]

private theorem lower_sum (m : ℕ) : (∑ j ∈ range (m+3), f m j) = a (m+1) := by
  rw [sum_as, sum_range_succ, sum_range_succ]
  simp [f,C,Nat.choose_eq_zero_of_lt (show m < m + 2 by omega)]

private theorem sum_start (m : ℕ) :
    den (m+3) * (A (m+3)*a (m+3) + B (m+3)*a (m+1)) =
        ∑ j ∈ range (m+3), den (m+3)*(A (m+3)*f (m+2) j + B (m+3)*f m j) := by
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_as (m+2), lower_sum]

private theorem sum_end (m : ℕ) : g m (m+3)-g m 0 = 0 := by
  simp [g,f,C,Nat.choose_succ_self]

private theorem shifted (m : ℕ) : A (m+3)*a (m+3) + B (m+3)*a (m+1) = 0 := by
  have h := calc
    den (m+3) * (A (m+3)*a (m+3) + B (m+3)*a (m+1)) =
        ∑ j ∈ range (m+3), den (m+3)*(A (m+3)*f (m+2) j + B (m+3)*f m j) := sum_start m
    _ = ∑ j ∈ range (m+3), (g m (j+1) - g m j) := sum_congr rfl fun j _ => (localDiff m j).symm
    _ = g m (m+3) - g m 0 := Finset.sum_range_sub (g m) (m+3)
    _ = 0 := sum_end m
  have nonzero : den ((m:ℤ)+3) ≠ 0 := by unfold den; ring_nf; positivity
  exact (mul_eq_zero.mp h).resolve_left nonzero

theorem recurrence (N : ℕ) (hN : 3 ≤ N) :
    (N:ℤ)*((N:ℤ)-1)^2*a N = -(3*(N:ℤ)-1)*(3*(N:ℤ)-5)*(3*(N:ℤ)-6)*a (N-2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have z := shifted m
  rw [show m+3-2 = m+1 by omega]
  push_cast
  unfold A B at z
  linear_combination z

end OMA.A364514

namespace OMA.A364514
open Finset OMA.S_oeis_a364514

/-- The even-index cancellation in Bala's table follows by reflecting the binomial sum. -/
theorem even_zero (m : ℕ) : a (2*m+2)=0 := by
  let n := 2*m+2
  let f (i : ℕ) : ℤ := (-1)^(i+1) * (((n-1).choose (n-1-i):ℕ):ℤ)^2 * ((n+1).choose (i+1):ℕ)
  have base : a n = ∑ i∈range n, f i := by
    unfold a
    rw [sum_range_succ']
    have npos : 0<n := by dsimp [n]; omega
    simp only [Nat.sub_zero,Nat.choose_eq_zero_of_lt (show n-1<n by omega), Nat.cast_zero,zero_pow (by decide : 2≠0),
      mul_zero,zero_mul,add_zero]
    apply sum_congr rfl
    intro i _
    simp only [f,show n-(i+1)=n-1-i by omega]
  have refl (i : ℕ) (hi : i<n) : f (n-1-i) = - (f i) := by
    have e₁ : n-1-(n-1-i)=i := by omega
    have e₂ : n-1-i+1=n+1-(i+1) := by omega
    have v : (-1:ℤ)^(n-1-i+1) = -(-1:ℤ)^(i+1) := by
      have hsum : n-1-i+1+(i+1)=2*(m+1)+1 := by dsimp [n]; omega
      have mul : (-1:ℤ)^(n-1-i+1) * (-1:ℤ)^(i+1) = -1 := by
        rw [←pow_add,hsum,pow_succ,pow_mul]; norm_num
      have inv : ((-1:ℤ)^(i+1))^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
      linear_combination ((-1:ℤ)^(i+1))*mul - ((-1:ℤ)^(n-1-i+1))*inv
    dsimp only [f]
    rw [v,e₁,e₂,Nat.choose_symm (show i+1≤n+1 by omega),Nat.choose_symm (show i≤n-1 by omega)]
    ring
  have reverse := sum_range_reflect f n
  have opp : (∑ i∈range n, f (n-1-i)) = -(∑ i∈range n,f i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun i hi => refl i (mem_range.mp hi))
  rw [base]
  omega

end OMA.A364514

namespace OMA.A364514
open OMA.S_oeis_a364514

def oddValue (h : ℕ) : ℚ :=
  (-1:ℚ)^(h+1)*2*((3*h+1).factorial:ℚ)/((2*h+1:ℚ)*(h.factorial:ℚ)^3)

theorem oddValue_step (h : ℕ) :
    ((2*h+3:ℚ)*(2*h+2)^2)*oddValue (h+1) +
      ((6*h+8:ℚ)*(6*h+4)*(6*h+3))*oddValue h = 0 := by
  unfold oddValue
  rw [show 3*(h+1)+1=3*h+1+1+1+1 by omega,
    Nat.factorial_succ (3*h+1+1+1),Nat.factorial_succ (3*h+1+1),
    Nat.factorial_succ (3*h+1),Nat.factorial_succ h,pow_succ (-1:ℚ) (h+1)]
  push_cast
  have hpos : (0:ℚ)<h.factorial := by exact_mod_cast Nat.factorial_pos h
  field_simp
  ring

theorem odd_evaluation_of_steps
    (steps : ∀ h : ℕ,
      ((2*h+3:ℚ)*(2*h+2)^2)*(a (2*h+3):ℚ) +
        ((6*h+8:ℚ)*(6*h+4)*(6*h+3))*(a (2*h+1):ℚ) = 0) (h : ℕ) :
    (a (2*h+1):ℚ) = oddValue h := by
  induction h with
  | zero => norm_num [a,oddValue,Finset.sum_range_succ]
  | succ h ih =>
    have u := steps h
    rw [ih] at u
    have v := oddValue_step h
    have pos : (0:ℚ)<(2*h+3)*(2*h+2)^2 := by positivity
    rw [show 2*(h+1)+1=2*h+3 by omega]
    exact (mul_left_cancel₀ pos.ne' (by linarith : ((2*h+3:ℚ)*(2*h+2)^2)*(a (2*h+3):ℚ) =
      ((2*h+3:ℚ)*(2*h+2)^2)*oddValue (h+1)))

theorem odd_evaluation (h : ℕ) : (a (2*h+1):ℚ) = oddValue h := by
  apply odd_evaluation_of_steps _ h
  intro k
  have hz := recurrence (2*k+3) (by omega)
  rw [show 2*k+3-2=2*k+1 by omega] at hz
  have hq : (((2*k+3:ℕ):ℚ)*(((2*k+3:ℕ):ℚ)-1)^2)*(a (2*k+3):ℚ) =
      -(3*((2*k+3:ℕ):ℚ)-1)*(3*((2*k+3:ℕ):ℚ)-5)*(3*((2*k+3:ℕ):ℚ)-6)*(a (2*k+1):ℚ) := by
    exact_mod_cast hz
  push_cast at hq
  linear_combination hq

end OMA.A364514

namespace OMA.A364514
open Finset

def term (N j : ℕ) : ℚ := ((j:ℚ)^2 - (N:ℚ)^2)/(j:ℚ)^2

def paired (N h : ℕ) : ℚ := ∏ j ∈ Icc 1 h, term N j

theorem paired_step (N k : ℕ) (hlt : k < N) :
    paired N k * ((N:ℚ) * ((N-k-1).factorial:ℚ) * (k.factorial:ℚ)^2) =
      (-1:ℚ)^k * ((N+k).factorial:ℚ) := by
  induction k with
  | zero =>
    obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    simp [paired, Nat.factorial_succ]
  | succ k ih =>
    have hk := ih (by omega)
    have hsub : N-k-1 = (N-(k+1)-1)+1 := by omega
    have hcast : ((N-(k+1)-1:ℕ):ℚ)+1=(N:ℚ)-(k+1) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub,Nat.factorial_succ] at hk
    push_cast at hk
    rw [hcast] at hk
    change paired N (k+1) * _ = _
    rw [show paired N (k+1)=paired N k * term N (k+1) from
      prod_Icc_succ_top (by omega) _]
    rw [show N+(k+1)=(N+k)+1 by omega,Nat.factorial_succ (N+k),Nat.factorial_succ k,pow_succ]
    unfold term
    push_cast
    field_simp
    linear_combination -(N+k+1 : ℚ) * hk

theorem odd_factorial_product (h : ℕ) :
    (-1:ℚ)^(h+1)*2*((3*h+1).factorial:ℚ) /
      ((2*h+1:ℚ)*(h.factorial:ℚ)^3) = -2 * paired (2*h+1) h := by
  have hp := paired_step (2*h+1) h (by omega)
  rw [show 2*h+1-h-1=h by omega,show 2*h+1+h=3*h+1 by omega] at hp
  push_cast at hp
  apply (div_eq_iff (by positivity)).mpr
  rw [pow_succ]
  linear_combination 2 * hp

theorem term_scale {p M j : ℕ} (hp : 0 < p) : term (p*M) (p*j) = term M j := by
  by_cases hj : j=0
  · simp [term,hj]
  unfold term
  push_cast
  field_simp

theorem paired_split {p M h k : ℕ} (hp : 0 < p) (hk : k=h/p) :
    paired (p*M) h =
      paired M k * (∏ j ∈ (Icc 1 h).filter (fun j => ¬p∣j), term (p*M) j) := by
  classical
  have hit : (Icc 1 h).filter (fun j => p∣j) = (Icc 1 k).image (fun j => p*j) := by
    ext j
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hj,jh⟩,⟨d,rfl⟩⟩
      refine ⟨d,⟨?_,?_⟩,rfl⟩
      · by_contra! hd
        have : d=0 := by omega
        simp [this] at hj
      · rw [hk,Nat.le_div_iff_mul_le hp,Nat.mul_comm]; exact jh
    · rintro ⟨d,⟨hd,dh⟩,rfl⟩
      refine ⟨⟨Nat.mul_pos hp hd,?_⟩,dvd_mul_right _ _⟩
      rw [hk,Nat.le_div_iff_mul_le hp] at dh
      simpa [Nat.mul_comm] using dh
  unfold paired
  rw [← prod_filter_mul_prod_filter_not (Icc 1 h) (fun j => p∣j) (term (p*M)),hit,prod_image]
  · simp only [term_scale hp]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp h

theorem clear_split {p h k : ℕ} (hp : 0<p) (e : 2*h+1 = p*(2*k+1))
    {x y : ℤ} (hx : (x:ℚ) = -2 * paired (2*h+1) h)
    (hy : (y:ℚ) = -2 * paired (2*k+1) k) :
    x * (∏ j ∈ (Icc 1 h).filter (fun j => ¬p∣j), (j:ℤ)^2) =
      y * (∏ j ∈ (Icc 1 h).filter (fun j => ¬p∣j), ((j:ℤ)^2 - ((2*h+1:ℕ):ℤ)^2)) := by
  classical
  have hk : h / p=k := by apply Nat.div_eq_of_lt_le <;> nlinarith
  let U := (Icc 1 h).filter (fun j => ¬p∣j)
  have hd : (∏ j∈U,(j:ℚ)^2) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    have pos := (mem_Icc.mp (mem_filter.mp hj).1).1
    positivity
  have split := paired_split (M:=2*k+1) hp hk.symm
  rw [← e] at split
  have rat : (x:ℚ)*(∏ j∈U,(j:ℚ)^2) =
      (y:ℚ)*(∏ j∈U, ((j:ℚ)^2-((2*h+1:ℕ):ℚ)^2)) := by
    rw [hx,hy,split]
    change -2 * (paired (2*k+1) k * (∏ j∈U, _ / (j:ℚ)^2)) * _ = _
    rw [prod_div_distrib]
    field_simp
  exact_mod_cast rat

end OMA.A364514

namespace OMA.A364514

open Finset

/-- The positive representatives of the pairs of residues `{j,-j}` modulo
an odd number, restricted to the integers prime to `p`. -/
def halfUnits (p h : ℕ) := (Icc 1 h).filter (fun j => ¬p ∣ j)

private lemma half_reciprocal_sum {p r h : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : 0 < r) (hd : p^r ∣ 2*h+1) :
    ∑ j ∈ halfUnits p h, ((j : ZMod (p^r))^2)⁻¹ = 0 := by
  let N := 2*h+1
  let f (j : ℕ) := min (2*j) (N-2*j)
  have hpd : p ∣ N := (dvd_pow_self p (by omega : r ≠ 0)).trans hd
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have range_f (j : ℕ) (hj : j ∈ halfUnits p h) : f j ∈ halfUnits p h := by
    obtain ⟨hjI,hjp⟩ := mem_filter.mp hj
    obtain ⟨hj1,hjh⟩ := mem_Icc.mp hjI
    have h2j : ¬p ∣ 2*j := fun hd => (hp.dvd_mul.mp hd).elim h2 hjp
    have href : ¬p ∣ N-2*j := by
      intro hsub
      apply h2j
      exact (Nat.dvd_add_right hsub).mp (by simpa [Nat.sub_add_cancel (show 2*j ≤ N by dsimp [N]; omega)] using hpd)
    apply mem_filter.mpr
    constructor
    · apply mem_Icc.mpr
      dsimp [f,N]
      omega
    · dsimp [f]
      rcases min_cases (2*j) (N-2*j) with hmin | hmin <;> rw [hmin.1]
      · exact h2j
      · exact href
  have injective : Set.InjOn f (halfUnits p h : Set ℕ) := by
    intro i hi j hj he
    have hi' := (mem_Icc.mp (mem_filter.mp hi).1).2
    have hj' := (mem_Icc.mp (mem_filter.mp hj).1).2
    dsimp [f,N] at he
    omega
  have himage : (halfUnits p h).image f = halfUnits p h :=
    eq_of_subset_of_card_le (image_subset_iff.mpr range_f)
      (by rw [card_image_of_injOn injective])
  let R := ZMod (p^r)
  have castN : (N : R) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  let S := ∑ j ∈ halfUnits p h, ((j:R)^2)⁻¹
  have reindex : S = ∑ j ∈ halfUnits p h, ((f j:R)^2)⁻¹ := by
    dsimp only [S]
    conv_lhs => rw [← himage]
    exact sum_image injective
  have times_four : (4:R)*S = S := by
    conv_lhs => rw [reindex, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjh := (mem_Icc.mp (mem_filter.mp hj).1).2
    have hf : (f j:R)^2 = 4*(j:R)^2 := by
      dsimp only [f]
      rcases min_cases (2*j) (N-2*j) with he | he
      · rw [he.1, Nat.cast_mul]; push_cast; ring
      · rw [he.1, Nat.cast_sub (by dsimp [N]; omega), castN, Nat.cast_mul]; push_cast; ring
    have ju : IsUnit ((j:R)^2) :=
      ((ZMod.isUnit_iff_coprime _ _).mpr
        ((hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2).symm.pow_right r)).pow 2
    have two : IsUnit (2:R) := (ZMod.isUnit_iff_coprime 2 _).mpr
      ((hp.coprime_iff_not_dvd.mpr h2).symm.pow_right r)
    rw [hf]
    have four : IsUnit (4:R) := by convert two.pow 2 using 1; norm_num
    have hu := ZMod.mul_inv_of_unit _ (four.mul ju)
    have hv := ZMod.mul_inv_of_unit _ ju
    linear_combination ((j:R)^2)⁻¹ * hu - 4 * (4*(j:R)^2)⁻¹ * hv
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have three : IsUnit (3:R) := (ZMod.isUnit_iff_coprime 3 _).mpr
    ((hp.coprime_iff_not_dvd.mpr h3).symm.pow_right r)
  apply three.mul_left_cancel
  change (3:R)*S = 3*0
  linear_combination times_four

private lemma product_near_one {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (z : R) (hz : z*z = 0) (g : ι → R) :
    ∏ j ∈ s, (1+z*g j) = 1+z*∑ j ∈ s, g j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, ih]
    linear_combination g j * (∑ i ∈ s, g i) * hz

theorem unit_product {p r h : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : 0 < r) (hd : p^r ∣ 2*h+1) :
    (∏ j ∈ halfUnits p h, ((j:ℤ)^2 - ((2*h+1:ℕ):ℤ)^2)) ≡
      (∏ j ∈ halfUnits p h, (j:ℤ)^2) [ZMOD (p:ℤ)^(3*r)] := by
  let Q := p^r
  let N := 2*h+1
  let R := ZMod (Q^3)
  have : NeZero (Q^3) := ⟨pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)⟩
  let S := halfUnits p h
  let g (j : ℕ) : R := ((j:R)^2)⁻¹
  let Y : R := ∑ j ∈ S, g j
  let proj : R →+* ZMod Q := ZMod.castHom (dvd_pow_self Q (by decide : 3 ≠ 0)) _
  have ju (j : ℕ) (hj : j ∈ S) : IsUnit ((j:R)^2) :=
    ((ZMod.isUnit_iff_coprime _ _).mpr
      (((hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2).symm.pow_right r).pow_right 3)).pow 2
  have cast_g (j : ℕ) (hj : j ∈ S) : proj (g j) = ((j:ZMod Q)^2)⁻¹ := by
    have hju : IsUnit ((j:ZMod Q)^2) :=
      ((ZMod.isUnit_iff_coprime _ _).mpr
        ((hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2).symm.pow_right r)).pow 2
    apply hju.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ hju]
    have he := congrArg proj (ZMod.mul_inv_of_unit _ (ju j hj))
    rw [map_mul, map_pow, map_one, show proj (j:R) = (j:ZMod Q) from map_natCast proj j] at he
    exact he
  have hy : proj Y = 0 := by
    change proj (∑ j ∈ S, g j) = 0
    rw [map_sum, sum_congr rfl cast_g]
    exact half_reciprocal_sum hp h5 hr hd
  have hdvd : Q ∣ Y.val := (ZMod.natCast_eq_zero_iff _ _).mp (calc
    (Y.val : ZMod Q) = proj (Y.val : R) := (map_natCast proj _).symm
    _ = 0 := by rwa [ZMod.natCast_zmod_val])
  have qzero : (Q:R)^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨c,hc⟩ := hdvd
  obtain ⟨b,hb⟩ := hd
  change N = Q*b at hb
  have nz : (N:R)^3 = 0 := by rw [hb, Nat.cast_mul, mul_pow, qzero, zero_mul]
  have nil : (-(N:R)^2) * (-(N:R)^2) = 0 := by
    linear_combination (N:R)*nz
  have corr : (N:R)^2*Y = 0 := by
    rw [← ZMod.natCast_zmod_val Y, hc, hb]
    push_cast
    linear_combination (b:R)^2 * (c:R) * qzero
  have total : ∏ j ∈ S, (1 + (-(N:R)^2) * g j) = 1 := by
    rw [product_near_one S _ nil, neg_mul, show ∑ j ∈ S, g j = Y from rfl, corr]
    simp
  have modulus : (p:ℤ)^(3*r) = ((Q^3:ℕ):ℤ) := by
    dsimp [Q]; rw [← pow_mul, Nat.mul_comm]
  rw [modulus, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_prod, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
  change (∏ j ∈ S, ((j:R)^2-(N:R)^2)) = ∏ j ∈ S, (j:R)^2
  calc
    _ = ∏ j ∈ S, ((j:R)^2 * (1 + (-(N:R)^2)*g j)) := by
      apply prod_congr rfl
      intro j hj
      have he := ZMod.mul_inv_of_unit _ (ju j hj)
      dsimp only [g]
      linear_combination (N:R)^2 * he
    _ = _ := by rw [prod_mul_distrib, total, mul_one]

/-- Applying the product congruence to a rational identity with the nonunit
factors already canceled leaves an integral congruence. -/
theorem cancel_unit_product {p r N : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : 0 < r) (hd : p^r ∣ N) (ho : Odd N) (x y : ℤ)
    (he : x * (∏ j ∈ halfUnits p ((N-1)/2), (j:ℤ)^2) =
      y * (∏ j ∈ halfUnits p ((N-1)/2), ((j:ℤ)^2 - (N:ℤ)^2))) :
    x ≡ y [ZMOD (p:ℤ)^(3*r)] := by
  obtain ⟨h,rfl⟩ := ho
  have hh : (2*h+1-1)/2 = h := by omega
  rw [hh] at he
  let m := p^(3*r)
  have unit (j : ℕ) (hj : j ∈ halfUnits p h) : IsUnit ((j:ZMod m)^2) :=
    ((ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2).symm.pow_right _)).pow 2
  have hu := unit_product hp h5 hr hd
  have modulus : (p:ℤ)^(3*r) = (m:ℤ) := by simp [m]
  rw [modulus, ← ZMod.intCast_eq_intCast_iff] at hu ⊢
  have hmul := congrArg (Int.cast : ℤ → ZMod m) he
  rw [Int.cast_mul, Int.cast_mul, hu] at hmul
  apply IsUnit.mul_right_cancel _ hmul
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_natCast]
  exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one unit

end OMA.A364514

namespace OMA.A364514

open OMA.S_oeis_a364514

/-- The closed evaluation of the odd coefficients reduces the prime-power
congruence to the product over the indices prime to `p`. -/
theorem assemble (evaluation : ∀ h : ℕ, (a (2*h+1):ℚ) =
    (-1:ℚ)^(h+1)*2*((3*h+1).factorial:ℚ) / ((2*h+1:ℚ)*(h.factorial:ℚ)^3)) :
    type_of% @OMA.S_oeis_a364514.main := by
  intro p n r hp h5 hn hr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let M := n*p^s
  have scale : n*p^(s+1) = p*M := by dsimp [M]; ring
  rw [Nat.succ_sub_one, scale]
  change a (p*M) ≡ a M [ZMOD (p:ℤ)^(3*(s+1))]
  by_cases hm : Odd M
  · obtain ⟨k,ek⟩ := hm
    have ho : Odd (p*M) := (hp.odd_of_ne_two (by omega)).mul ⟨k,ek⟩
    obtain ⟨h,eh⟩ := ho
    have e : 2*h+1 = p*(2*k+1) := eh.symm.trans (by rw [ek])
    have hx := (evaluation h).trans (odd_factorial_product h)
    have hy := (evaluation k).trans (odd_factorial_product k)
    have he := clear_split hp.pos e hx hy
    have hd : p^(s+1) ∣ p*M := scale ▸ dvd_mul_left (p^(s+1)) n
    rw [eh] at hd ⊢
    rw [ek]
    apply cancel_unit_product hp h5 (by omega : 0<s+1) hd ⟨h,rfl⟩
    simpa only [show (2*h+1-1)/2 = h by omega, halfUnits] using he
  · have positive : 0 < M := Nat.mul_pos hn (pow_pos hp.pos _)
    have meven : Even M := Nat.not_odd_iff_even.mp hm
    have vanish (L : ℕ) (hL : 0 < L) (ev : Even L) : a L = 0 := by
      obtain ⟨j,hj⟩ := ev
      rw [show L = 2*(j-1)+2 by omega]
      exact even_zero _
    rw [vanish M positive meven, vanish (p*M) (Nat.mul_pos hp.pos positive) (meven.mul_left p)]

end OMA.A364514

theorem OMA.solution : type_of% @OMA.S_oeis_a364514.main :=
  OMA.A364514.assemble OMA.A364514.odd_evaluation
