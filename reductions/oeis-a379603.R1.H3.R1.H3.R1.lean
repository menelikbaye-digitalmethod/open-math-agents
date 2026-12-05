import OMAReductions.R_oeis_a379603_R1_H3_R1

-- Credit: @RGerhardt-Pressmind
namespace OMA.R_oeis_a379603_R1_H3_R1_H3_R1

/-- The finite initial part of the decimal digit sieve.  The integer A has
only digits 0 through 3. Multiplication by 25 converts (A+q+1)^2 into
100 times the original square and avoids dividing by two in the sieve. -/
def H1 : Prop := ∀ n q A : ℕ, 5 ≤ n → n ≤ 10 → q ∈ ({2,3,22,25} : Finset ℕ) →
  Even (A+q+1) → A < 10^(n+2) → (∀ i : ℕ, A / 10^i % 10 ≤ 3) →
  25*(A+q+1)^2/10^(2*n+3) = q →
  (∀ i : ℕ, 2 ≤ i → i < 2*n+3 → 6 ≤ 25*(A+q+1)^2/10^i%10) → False

/-- The suffix tree discards a branch as soon as its newly exposed square
column is wrong. The interval tests reject a branch if no completion by
digits 0 through 3 can place its square in the prescribed leading block.
All tests are computable for any fixed length and quotient. -/
def H2 : Prop := ∀ n q : ℕ, 10 < n → q ∈ ({2,3,22,25} : Finset ℕ) →
  let W := n+2
  let E := 2*n+3
  let S := fun a : ℕ => 25*(a+q+1)^2
  let extend := fun (rs : List ℕ) (i : ℕ) => rs.flatMap fun r =>
    ((List.range 4).map fun d => r+10^i*d).filter fun a =>
      (i < 2 || 6 ≤ S a / 10^i % 10) &&
      S a < (q+1)*10^E &&
      (10*q+6)*10^(E-1) ≤ S (a+(10^W-10^(i+1))/3)
  let frontier := (List.range W).foldl extend [0]
  frontier.all fun a => !((a+q+1)%2 == 0 && S a/10^E == q &&
    (List.range (E-W)).all fun j => 6 ≤ S a/10^(W+j)%10)

/-- The unfilled higher decimal columns of A contribute at most 333...300...0. -/
theorem completionBound (A s w : ℕ) (hs : s ≤ w)
    (digits : ∀ i : ℕ, A/10^i%10 ≤ 3) :
    3*(A%10^w) + 10^s ≤ 3*(A%10^s) + 10^w := by
  induction w with
  | zero =>
    obtain rfl : s = 0 := by omega
    rfl
  | succ w ih =>
    by_cases hw : s=w+1
    · subst s; rfl
    · have h := ih (by omega)
      have hd := Nat.mul_le_mul_left (10^w) (digits w)
      rw [Nat.mod_pow_succ, pow_succ]
      omega

private theorem sieveSound (sieve : H2) (n q A : ℕ) (hn : 10<n)
    (hq : q ∈ ({2,3,22,25} : Finset ℕ)) (he : Even (A+q+1))
    (ha : A < 10^(n+2)) (hd : ∀ i : ℕ, A/10^i%10 ≤ 3)
    (hq' : 25*(A+q+1)^2/10^(2*n+3) = q)
    (hs : ∀ i : ℕ, 2 ≤ i → i<2*n+3 → 6 ≤ 25*(A+q+1)^2/10^i%10) : False := by
  have searched := sieve n q hn hq
  extract_lets W E S extend frontier at searched
  change A < 10^W at ha
  change S A / 10^E = q at hq'
  change ∀ i : ℕ, 2 ≤ i → i < E → 6 ≤ S A / 10^i%10 at hs
  have we : W ≤ E := by dsimp [W,E]; omega
  have monat {a b : ℕ} (h : a ≤ b) : S a ≤ S b := by dsimp [S]; gcongr
  have top : S A < (q+1)*10^E := by
    have := Nat.mod_add_div (S A) (10^E)
    have := Nat.mod_lt (S A) (show 0<10^E by positivity)
    rw [hq'] at *; nlinarith
  have lead : (10*q+6)*10^(E-1) ≤ S A := by
    have ep : E = (E-1)+1 := by dsimp [E]
    have hp : S A / 10^(E-1) / 10 = q := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, ← ep]; exact hq'
    have h := hs (E-1) (by dsimp [E]; omega) (by omega)
    have t := Nat.mod_add_div (S A / 10^(E-1)) 10
    have hv : 10*q+6 ≤ S A / 10^(E-1) := by omega
    exact (Nat.le_div_iff_mul_le (by positivity)).mp hv
  have reach (w : ℕ) (hw : w≤W) : A%10^w ∈ (List.range w).foldl extend [0] := by
    induction w with
    | zero => simpa using Nat.mod_one A
    | succ w ih =>
      rw [List.range_succ, List.foldl_append]
      apply List.mem_flatMap.mpr
      refine ⟨A%10^w, ih (by omega), List.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact List.mem_map.mpr ⟨A/10^w%10, List.mem_range.mpr (by have := hd w; omega),
          Nat.mod_pow_succ.symm⟩
      · have congr : A % 10^(w+1) ≡ A [MOD 10^(w+1)] := Nat.mod_modEq _ _
        have sc : S (A % 10^(w+1)) ≡ S A [MOD 10^(w+1)] :=
          (((congr.add_right q).add_right 1).pow 2).mul_left 25
        change _ % _ = _ % _ at sc
        have digit : S (A % 10^(w+1))/10^w%10 = S A/10^w%10 := by
          rw [← Nat.mod_mul_right_div_self (S (A % 10^(w+1))) (10^w) 10,
            ← Nat.mod_mul_right_div_self (S A) (10^w) 10, ← pow_succ]
          exact congrArg (· / 10^w) sc
        have upper := completionBound A (w+1) W hw hd
        rw [Nat.mod_eq_of_lt ha] at upper
        have bound : A ≤ A%10^(w+1) + (10^W-10^(w+1))/3 := by omega
        have top' := lt_of_le_of_lt (monat (Nat.mod_le A (10^(w+1)))) top
        have lead' := le_trans lead (monat bound)
        by_cases h : w < 2
        · simp [h,top',lead']
        · simp [h,digit,hs w (by omega) (by omega),top',lead']
  have hm := reach W (le_refl _)
  rw [Nat.mod_eq_of_lt ha] at hm
  have cert := List.all_eq_true.mp searched A hm
  have last : ((List.range (E-W)).all fun j => decide (6 ≤ S A/10^(W+j)%10)) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have := List.mem_range.mp hj
    simpa using hs (W+j) (by dsimp [W]; omega) (by omega)
  simp [Nat.even_iff.mp he,hq',last] at cert

private theorem lowDigit (a d i : ℕ) (hi : i < d) :
    a % 10^d / 10^i % 10 = a / 10^i % 10 := by
  have hd : 10^(i+1) ∣ (10:ℕ)^d := pow_dvd_pow _ hi
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, Nat.mod_mod_of_dvd _ hd,
    pow_succ, Nat.mod_mul_right_div_self]

theorem main : H1 → H2 → OMA.R_oeis_a379603_R1_H3_R1.H3 := by
  intro small large n k hn _ _ low high hq
  let q := k^2 / 10^(2*n+1)
  change q ∈ ({2,3,22,25} : Finset ℕ) at hq
  let A := 2*k-q-1
  have qle : q ≤ 25 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
  have qpos : 2 ≤ q := by simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
  have powlow : 10^2 ≤ (10:ℕ)^(2*n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have km : 10^(2*n+1)*q ≤ k^2 := Nat.mul_div_le ..
  have kbig : 13 ≤ k := by nlinarith [Nat.mul_le_mul powlow qpos]
  have he : A+q+1 = 2*k := by dsimp [A]; omega
  have hs : 25*(A+q+1)^2 = k^2*100 := by rw [he]; ring
  have sqbound : k^2 < 10^(2*n+1)*(q+1) := by
    have := Nat.mod_lt (k^2) (show 0 < 10^(2*n+1) by positivity)
    have := Nat.mod_add_div (k^2) (10^(2*n+1))
    dsimp [q]; nlinarith
  have hpow : (10:ℕ)^(2*n+1) = 10*(10^n)^2 := by rw [pow_succ, mul_comm 2 n, pow_mul]; ring
  have ab : A < 10^(n+2) := by
    rw [hpow] at sqbound
    rw [pow_add]; norm_num
    have pu : 0 < (10:ℕ)^n := by positivity
    nlinarith [Nat.mul_le_mul_left (10*(10^n)^2) (show q+1 ≤ 26 by omega),
      sq_nonneg (2*k + 100*10^n : ℤ)]
  have hquo : 25*(A+q+1)^2/10^(2*n+3) = q := by
    rw [hs, show 2*n+3 = (2*n+1)+2 by omega, pow_add]
    exact Nat.mul_div_mul_right _ _ (by decide : 0 < 100)
  have hdigits (i : ℕ) (h2 : 2 ≤ i) (hi : i < 2*n+3) :
      6 ≤ 25*(A+q+1)^2/10^i%10 := by
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2, by omega⟩
    have lo := low j (by omega)
    rw [lowDigit _ _ _ (by omega)] at lo
    rw [hs, pow_add, show (10:ℕ)^2 = 100 by decide, Nat.mul_div_mul_right _ _ (by decide : 0 < 100)]
    exact lo
  have parity : Even (A+q+1) := ⟨k, by omega⟩
  by_cases hn' : n ≤ 10
  · exact small n q A hn hn' hq parity ab high hquo hdigits
  · exact sieveSound large n q A (by omega) hq parity ab high hquo hdigits

end OMA.R_oeis_a379603_R1_H3_R1_H3_R1
