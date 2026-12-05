import OMAStatements.S_oeis_a364118
 
-- Credit: @laurits-rognerud. Peter Bala proposed the congruences.
-- H1 isolates the row-three specialization of Dabish's prime-level defects.
-- H2 isolates the independent higher-level defect pair.
namespace OMA.R_oeis_a364118_R1
open OMA.S_oeis_a364118
open PowerSeries
theorem base_zero : u 0 = 1 := by
  norm_num [u,legP,coeff_zero_eq_constantCoeff_apply,Finset.sum_range_succ]
theorem base_one : u 1 = 7 := by
  let F : PowerSeries ℚ := 1-X
  have hc : constantCoeff F = 1 := by simp [F]
  have hi : constantCoeff F⁻¹ = 1 := by simp [hc]
  have hmul := PowerSeries.mul_inv_cancel F (by rw [hc]; norm_num)
  have hcoeff := congrArg (coeff (R := ℚ) 1) hmul
  rw [coeff_one_mul, hi, hc] at hcoeff
  have hF : coeff 1 F = -1 := by simp [F]
  rw [hF] at hcoeff
  have hi1 : coeff 1 F⁻¹ = 1 := by simpa using (show coeff 1 F⁻¹ = 1 by
    simp at hcoeff
    linarith)
  norm_num [u,legP,Finset.sum_range_succ,coeff_one_mul,coeff_one_pow,← show 1-(X : PowerSeries ℚ) = F from rfl,hi,hi1] <;> norm_num [F] at *
  rw [hi1]
  rw [show (2 : PowerSeries ℚ) = 1+1 by norm_num, map_add, map_one]
  norm_num
theorem taylor (u d : ℤ) (n : ℕ) :
    ∃ c : ℤ, (u+d)^(n+1) = u^(n+1)+(n+1 : ℕ)*u^n*d+d^2*c := by
  induction n with
  | zero => exact ⟨0, by push_cast; ring⟩
  | succ n ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨(n+1 : ℕ)*u^n+c*(u+d), ?_⟩
    rw [pow_succ (u+d) (n+1), h]
    push_cast
    ring

theorem cross (U V P t j a b : ℤ) (hUV : P ∣ 7*V-U) (ht : P ∣ t) :
  P*t ∣ (U+t*(33*j+P*a))^21*V^11-U^21*(V+t*(9*j+P*b))^11 := by
  obtain ⟨s,hs⟩ := hUV
  obtain ⟨f,hf⟩ := ht
  obtain ⟨c,hc⟩ := taylor U (t*(33*j+P*a)) 20
  obtain ⟨e,he⟩ := taylor V (t*(9*j+P*b)) 10
  norm_num at hc he
  rw [hc, he]
  refine ⟨U^20*V^10*(99*j*s+21*a*V-11*b*U) +
    f*((33*j+P*a)^2*c*V^11-U^21*(9*j+P*b)^2*e), ?_⟩
  linear_combination (99*j*t*U^20*V^10)*hs +
    (t*((33*j+P*a)^2*c*V^11-U^21*(9*j+P*b)^2*e))*hf
open OMA.S_oeis_a364118

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∃ j a b : ℤ,
    u p-u 1 = ((p:ℚ)^3)*(33*j+(p:ℚ)^2*a) ∧
    u (p-1)-u 0 = ((p:ℚ)^3)*(9*j+(p:ℚ)^2*b)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ r : ℕ, 2 ≤ r → ∃ j a b : ℤ,
    u (p^r)-u (p^(r-1)) =
      ((p:ℚ)^(3*r))*(33*j+(p:ℚ)^3*a) ∧
    u (p^r-1)-u (p^(r-1)-1) =
      ((p:ℚ)^(3*r))*(9*j+(p:ℚ)^3*b)

theorem residues (h1 : H1) (h2 : H2) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (l : ℕ) : ∃ a b : ℤ,
    u (p^l) = 7+(p:ℚ)^3*a ∧ u (p^l-1) = 1+(p:ℚ)^3*b := by
  induction l with
  | zero => exact ⟨0,0,by simp [base_one],by simp [base_zero]⟩
  | succ l ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    cases l with
    | zero =>
      obtain ⟨j,x,y,hx,hy⟩ := h1 p hp h7
      refine ⟨33*j+(p:ℤ)^2*x,9*j+(p:ℤ)^2*y,?_,?_⟩
      · try simp only [Nat.succ_eq_add_one, Nat.zero_add, pow_one]
        push_cast; rw [base_one] at hx; linarith
      · try simp only [Nat.succ_eq_add_one, Nat.zero_add, pow_one]
        push_cast; rw [base_zero] at hy; linarith
    | succ l =>
      obtain ⟨j,x,y,hx,hy⟩ := h2 p hp h7 (l+2) (by omega)
      rw [show l+2-1=l+1 by omega] at hx hy
      have he : (p:ℚ)^(3*(l+2))=(p:ℚ)^3*(p:ℚ)^(3*(l+1)) := by rw [←pow_add]; congr 1 <;> omega
      rw [he] at hx hy
      refine ⟨a+(p:ℤ)^(3*(l+1))*(33*j+(p:ℤ)^3*x),
        b+(p:ℤ)^(3*(l+1))*(9*j+(p:ℤ)^3*y),?_,?_⟩
      · push_cast; linear_combination hx+ha
      · push_cast; linear_combination hy+hb
theorem combine (p : ℕ) (hp : p.Prime) (n m d q : ℕ)
    (hq : 1 ≤ q) (hqd : q ≤ d) (U V j x y : ℤ)
    (hU : u m = U) (hV : u (m-1) = V) (huv : (p:ℤ)^q ∣ 7*V-U)
    (hv : (p:ℤ) ∣ V-1)
    (hx : u n-u m = (p:ℚ)^d*(33*j+(p:ℚ)^q*x))
    (hy : u (n-1)-u (m-1) = (p:ℚ)^d*(9*j+(p:ℚ)^q*y)) :
    (∃ z : ℤ, a n-a m = (p:ℚ)^(d+q)*z) ∧
    (∃ z w : ℤ, ¬ (p:ℤ) ∣ w ∧ b n-b m = (p:ℚ)^(d+q)*z/w) := by
  let T : ℤ := (p:ℤ)^d
  let P : ℤ := (p:ℤ)^q
  let N := U+T*(33*j+P*x)
  let S := V+T*(9*j+P*y)
  have hn : u n = N := by dsimp [N,T,P]; push_cast; rw [hU] at hx; linarith
  have hs : u (n-1) = S := by dsimp [S,T,P]; push_cast; rw [hV] at hy; linarith
  have ht : P ∣ T := pow_dvd_pow _ hqd
  have hpt : (p:ℤ) ∣ T := by simpa only [pow_one,T] using (pow_dvd_pow (p:ℤ) (show 1 ≤ d by omega))
  have hps : (p:ℤ) ∣ S-1 := by
    dsimp [S]; rw [show V+T*(9*j+P*y)-1=V-1+T*(9*j+P*y) by ring]
    exact dvd_add hv (dvd_mul_of_dvd_left hpt _)
  have prime := Nat.prime_iff_prime_int.mp hp
  have unitOf (s : ℤ) (h : (p:ℤ) ∣ s-1) : ¬(p:ℤ) ∣ s := by
    intro hs'
    have hh := dvd_sub hs' h
    rw [show s-(s-1)=1 by ring] at hh
    exact prime.not_isUnit (isUnit_iff_dvd_one.mpr hh)
  have hv' := unitOf V hv
  have hs' := unitOf S hps
  constructor
  · refine ⟨3*x-11*y,?_⟩
    unfold a
    rw [hn,hs,hU,hV]; dsimp [N,S,T,P]; push_cast; rw [pow_add]; ring
  · obtain ⟨z,hz⟩ := cross U V P T j x y huv ht
    change N^21*V^11-U^21*S^11=P*T*z at hz
    have hw : ¬(p:ℤ) ∣ S^11*V^11 := by
      intro h
      obtain h|h := prime.dvd_mul.mp h
      · exact hs' (prime.dvd_of_dvd_pow h)
      · exact hv' (prime.dvd_of_dvd_pow h)
    refine ⟨z,S^11*V^11,hw,?_⟩
    have hsn : (S:ℚ) ≠ 0 := by exact_mod_cast (show S ≠ 0 from fun h => hs' (h ▸ dvd_zero _))
    have hvn : (V:ℚ) ≠ 0 := by exact_mod_cast (show V ≠ 0 from fun h => hv' (h ▸ dvd_zero _))
    have hzq := congrArg (Int.castRingHom ℚ) hz
    change ((N^21*V^11-U^21*S^11:ℤ):ℚ) = ((P*T*z:ℤ):ℚ) at hzq
    push_cast at hzq
    unfold b
    rw [hn,hs,hU,hV,pow_add]; push_cast
    dsimp [P,T] at hzq
    push_cast at hzq
    field_simp [hsn,hvn]
    linear_combination hzq
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364118.main := by
  intro h1 h2 p hp h7
  obtain ⟨j,x,y,hx,hy⟩ := h1 p hp h7
  have prime := combine p hp p 1 3 2 (by decide) (by decide) 7 1 j x y
    (by simpa using base_one) (by simpa using base_zero)
    (by norm_num) (by norm_num) hx hy
  have higher (r : ℕ) (hr : 2 ≤ r) : (∃ z : ℤ, a (p^r)-a (p^(r-1)) = (p:ℚ)^(3*r+3)*z) ∧ (∃ z w : ℤ, ¬ (p:ℤ) ∣ w ∧ b (p^r)-b (p^(r-1)) = (p:ℚ)^(3*r+3)*z/w) := by
    obtain ⟨i,a,b,hx',hy'⟩ := h2 p hp h7 r hr
    obtain ⟨s,t,hs,ht⟩ := residues h1 h2 p hp h7 (r-1)
    let U : ℤ := 7+(p:ℤ)^3*s
    let V : ℤ := 1+(p:ℤ)^3*t
    exact combine p hp (p^r) (p^(r-1)) (3*r) 3 (by decide) (by omega) U V i a b
      (by simpa [U] using hs) (by simpa [V] using ht)
      ⟨7*t-s,by dsimp [U,V]; ring⟩ ⟨(p:ℤ)^2*t,by dsimp [V]; ring⟩ hx' hy'
  exact ⟨prime.1,fun r hr => (higher r hr).1,prime.2,fun r hr => (higher r hr).2⟩
end OMA.R_oeis_a364118_R1
