import OMAStatements.S_oeis_a119366
namespace Narayana
open OMA.S_oeis_a119366 Finset

private abbrev b (n k : ℕ) : ℚ := n.choose k

private def fall (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => fall x j * (x-j)

private lemma fall_add (x : ℚ) (j t : ℕ) :
    fall x (j+t)=fall x j*fall (x-j) t := by
  induction t with
  | zero => simp [fall]
  | succ t ih =>
    rw [Nat.add_succ,fall,ih,fall]; push_cast; ring

private lemma fall_front (x : ℚ) (j : ℕ) : fall (x+1) (j+1)=(x+1)*fall x j := by
  rw [Nat.add_comm j 1,fall_add]; simp [fall]

private lemma row_one (m k : ℕ) :
    b m k*((m:ℚ)+1)=b (m+1) k*((m:ℚ)+1-k) := by
  by_cases h : k ≤ m+1
  · have E := Nat.choose_mul_succ_eq m k
    simpa [b,Nat.cast_sub h] using congrArg (fun u : ℕ ↦ (u:ℚ)) E
  · simp [b,Nat.choose_eq_zero_of_lt (by omega : m<k),Nat.choose_eq_zero_of_lt (by omega : m+1<k)]

private lemma col_one (n k : ℕ) :
    b n (k+1)*((k:ℚ)+1)=b n k*((n:ℚ)-k) := by
  by_cases h : k≤n
  · simpa [b,Nat.cast_sub h] using congrArg (fun u : ℕ ↦ (u:ℚ)) (Nat.choose_succ_right_eq n k)
  · simp [b,Nat.choose_eq_zero_of_lt (by omega : n<k+1),Nat.choose_eq_zero_of_lt (by omega : n<k)]

private lemma lower_row (n k j : ℕ) (hj : j≤n) :
    b (n-j) k*fall n j=b n k*fall ((n:ℚ)-k) j := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    specialize ih (by omega)
    have E := row_one (n-(j+1)) k
    rw [show n-(j+1)+1=n-j by omega,Nat.cast_sub (by omega : j+1≤n)] at E
    push_cast at E
    rw [fall,fall]
    calc
      _ = (b (n-(j+1)) k*((n:ℚ)-j))*fall n j := by ring
      _ = (b (n-j) k*((n:ℚ)-j-k))*fall n j := by
        congr 1; linear_combination E
      _ = (b (n-j) k*fall n j)*((n:ℚ)-k-j) := by ring
      _ = _ := by rw [ih]; ring

private lemma right_col (n k j : ℕ) :
    b n (k+j)*fall ((k:ℚ)+j) j=b n k*fall ((n:ℚ)-k) j := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    have E := col_one n (k+j)
    push_cast at E ⊢
    rw [show (k:ℚ)+(j+1)=k+j+1 by ring,fall_front,fall]
    calc
      _ = (b n (k+j+1)*((k:ℚ)+j+1))*fall ((k:ℚ)+j) j := by ring
      _ = (b n (k+j)*((n:ℚ)-(k+j)))*fall ((k:ℚ)+j) j := by rw [E]
      _ = (b n (k+j)*fall ((k:ℚ)+j) j)*((n:ℚ)-k-j) := by ring
      _ = _ := by rw [ih]; ring

private def weight (n k : ℚ) (j : ℕ) :=
  (n-j)*fall (n-j-1) (7-j)^2 * fall (n-k) j * fall (n-k-1) j

private theorem align (n k j : ℕ) (hn : 8≤n) (hj : j<8) :
    fall n 8^2*(kernel (n-j) k/(n-j:ℕ))=kernel n k*weight n k j := by
  have pos : (0:ℚ)<(n:ℚ)-j := by apply sub_pos.mpr; exact_mod_cast (show j<n by omega)
  have factor : fall (n:ℚ) 8 = fall n j*((n:ℚ)-j)*fall ((n:ℚ)-j-1) (7-j) := by
    conv_lhs => rw [show 8=j+(1+(7-j)) by omega,fall_add,fall_add]
    simp [fall]; ring
  have E := lower_row n k j (by omega)
  have E' := lower_row n (k+1) j (by omega)
  push_cast at E'
  rw [Nat.cast_sub (by omega : j≤n),factor]
  change _=b n k*b n (k+1)*weight n k j
  calc
    _ = ((b (n-j) k*fall n j)*(b (n-j) (k+1)*fall n j))*(((n:ℚ)-j)*fall ((n:ℚ)-j-1) (7-j)^2) :=
      by dsimp [b,kernel]; field_simp
    _ = _ := by rw [E,E']; dsimp [weight]; ring

private lemma a_extended (m N : ℕ) (hm : m≤N) :
    a m = ∑ i ∈ range (N+1), kernel m (3*i)/m := by
  rw [a,Finset.sum_div]
  apply sum_subset_zero_on_sdiff (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ rfl)
  · simp only [mem_range] at *; omega
  · simp only [mem_sdiff,mem_range] at *
    simp [kernel,Nat.choose_eq_zero_of_lt (show m<3*i by omega)]



/-- The integer-polynomial Gosper certificate, in ascending powers of k. -/
private def X (n k : ℚ) : ℚ :=
  (-160776*n^13 + 8011296*n^12 - 178920936*n^11 + 2364415308*n^10 - 20555388576*n^9 + 123631123356*n^8 - 526606048188*n^7 + 1598513415300*n^6 - 3431146646448*n^5 + 5091246423828*n^4 - 5004466987572*n^3 + 3020040856800*n^2 - 967271859792*n + 116339328000)*k^0 +
  (461064*n^12 - 22758966*n^11 + 499909982*n^10 - 6442759784*n^9 + 54081221724*n^8 - 310299818436*n^7 + 1242267754698*n^6 - 3477992056320*n^5 + 6715834039288*n^4 - 8655059483446*n^3 + 6994899083628*n^2 - 3135454928424*n + 574269190992)*k^1 +
  (-78912*n^11 + 7600170*n^10 - 232585905*n^9 + 3640910619*n^8 - 34267045128*n^7 + 208197614526*n^6 - 841495578711*n^5 + 2271840597237*n^4 - 4019541851676*n^3 + 4436725302192*n^2 - 2744766648036*n + 717515301384)*k^2 +
  (-1483292*n^10 + 54453254*n^9 - 853144416*n^8 + 7422638655*n^7 - 38951260848*n^6 + 124169386605*n^5 - 222322506391*n^4 + 145866745354*n^3 + 181408458495*n^2 - 387036213732*n + 200031953436)*k^3 +
  (2976453*n^9 - 107800689*n^8 + 1672906593*n^7 - 14546861670*n^6 + 77797559901*n^5 - 264163381806*n^4 + 566343586200*n^3 - 733540035033*n^2 + 513706243869*n - 143522170218)*k^4 +
  (-2937762*n^8 + 100158603*n^7 - 1444505220*n^6 + 11479823943*n^5 - 54855764451*n^4 + 161086735860*n^3 - 283519002735*n^2 + 273203908866*n - 110165638464)*k^5 +
  (1722891*n^7 - 54242778*n^6 + 707821743*n^5 - 4948861305*n^4 + 19982261208*n^3 - 46567653861*n^2 + 58067838486*n - 29985699744)*k^6 +
  (-612624*n^6 + 17532486*n^5 - 201929934*n^4 + 1193168718*n^3 - 3803481570*n^2 + 6201544860*n - 4057207056)*k^7 +
  (122751*n^5 - 3140424*n^4 + 30972816*n^3 - 146024586*n^2 + 326376225*n - 276022782)*k^8 +
  (-10674*n^4 + 239202*n^3 - 1934082*n^2 + 6559182*n - 7562268)*k^9

private def A (n k : ℚ) := fall (n-k) 3 * fall (n-k-1) 3
private def U (k : ℚ) := fall k 3 * fall (k+1) 3
private def P (n k : ℚ) := ∑ j ∈ range 8, coefficient n j * weight n k j

set_option maxHeartbeats 2500000 in
private theorem certificate (n k : ℚ) :
    P n k = A n k * X n (k+3) - U k * X n k := by
  simp only [P, sum_range_succ, sum_range_zero, coefficient, weight, A, U, X,
    Nat.reduceSub, Nat.cast_ofNat, Nat.cast_zero, zero_add,
    fall]
  ring

/-- Transfer the two binomial factors by three positions. -/
private lemma transfer (n k : ℕ) :
    kernel n (k+3)*U ((k:ℚ)+3)=kernel n k*A n k := by
  have h₀ := right_col n k 3
  have h₁ := right_col n (k+1) 3
  push_cast at h₀ h₁
  rw [show k+1+3=k+3+1 by omega] at h₁
  rw [show (k:ℚ)+1+3=k+3+1 by ring,show (n:ℚ)-(k+1)=n-k-1 by ring] at h₁
  change b n (k+3)*b n (k+3+1)*(fall ((k:ℚ)+3) 3*fall ((k:ℚ)+3+1) 3)=
    b n k*b n (k+1)*(fall ((n:ℚ)-k) 3*fall ((n:ℚ)-k-1) 3)
  calc
    _ = (b n (k+3)*fall ((k:ℚ)+3) 3)*(b n (k+3+1)*fall ((k:ℚ)+3+1) 3) := by ring
    _ = _ := by rw [h₀,h₁]; ring

private def G (n k : ℕ) := kernel n k * U k * X n k

private lemma step (n k : ℕ) :
    kernel n k*P n k=G n (k+3)-G n k := by
  rw [certificate,mul_sub,mul_assoc (kernel n k) (A n k) (X n (k+3)) |>.symm,←transfer]
  simp only [G,Nat.cast_add,Nat.cast_ofNat]; ring

private lemma telescope (n m : ℕ) :
    (∑ i ∈ range m, kernel n (3*i)*P n (3*i))=G n (3*m)-G n 0 := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih]
    have E := step n (3*j)
    push_cast at E
    rw [show 3*(j+1)=3*j+3 by omega]
    linarith

private lemma clear_sum (n : ℕ) (hn : 8≤n) :
    fall n 8^2*(∑ j ∈ range 8, coefficient n j*a (n-j)) =
      ∑ i ∈ range (n+1), kernel n (3*i)*P n (3*i) := by
  calc
    _ = ∑ j ∈ range 8, ∑ i ∈ range (n+1),
        coefficient n j*(fall n 8^2*(kernel (n-j) (3*i)/(n-j:ℕ))) := by
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      rw [a_extended (n-j) n (Nat.sub_le n j),mul_sum,mul_sum]
      apply sum_congr rfl; intro i _; ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      rw [P,mul_sum]
      apply sum_congr rfl; intro j hj
      rw [align n (3*i) j hn (mem_range.mp hj)]
      push_cast; ring

private lemma fall_positive {n j : ℕ} (hj : j≤n) : 0<fall n j := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    rw [fall]; apply mul_pos (ih (by omega))
    exact sub_pos.mpr (by exact_mod_cast (show j<n by omega))

theorem result : OMA.S_oeis_a119366.Statement := by
  intro n hn
  by_cases h : n=7
  · subst n; norm_num [sum_range_succ,coefficient,a,kernel,Nat.choose]
  have hn8 : 8≤n := by omega
  have E := clear_sum n hn8
  rw [telescope] at E
  have hi : G n (3*(n+1))=0 := by
    simp [G,kernel,Nat.choose_eq_zero_of_lt (show n<3*(n+1) by omega)]
  have lo : G n 0=0 := by simp [G,U,fall]
  rw [hi,lo,sub_zero] at E
  exact (mul_eq_zero.mp E).resolve_left (pow_ne_zero 2 (fall_positive hn8).ne')

end Narayana

theorem OMA.solution : type_of% @OMA.S_oeis_a119366.main := Narayana.result
