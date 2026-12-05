import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2

/-! In the 64 modulo 128 case a small prime of the binary seed forces one of
31 odd divisors of the binary exponent. Three coprime factors of its shortest
seed are 2 modulo 3. Four repeated odd primes force r = 7937.
The remaining estimates bound the odd multiplier after these factors are removed.
The arithmetic cover uses the exponent sieve and seed counting of PR 40260.

Credit: @billylubanski
-/
-- uses note #234570
-- uses note #240249

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2

private theorem odd_multiple {a d : ℕ} (ha : a%128=64) (hd : d∣a/64) :
    ∃ t, a=64*d*(2*t+1) := by
  have hap : a=64*(a/64) := by omega
  have odd : Odd (a/64) := ⟨a/128,by omega⟩
  obtain ⟨j,hj⟩ := hd
  obtain ⟨t,ht⟩ := (Nat.odd_mul.mp (hj ▸ odd)).2
  exact ⟨t,calc a = 64*(a/64) := hap
                _ = _ := by rw [hj,ht,mul_assoc]⟩

def H1 : Prop :=
  ∀ n r : ℕ, ∀ S : Finset ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀ z∈S,128≤z ∧ S.card+3≤z) →
    (∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    2501/2500 < ∏ z∈S,(1+5/(z:ℚ)) →
    (∀ q : ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    5∣n → (274177^2∣n ∨ 137089^2∣n) → 67280421310721^2∣n →
    padicValNat 2 n%128=64 → r<250100 → r∈S → 128∣r-1 → r∣2^padicValNat 2 n+1 →
    ∃ d∈([23,31,43,55,59,73,77,103,119,131,157,167,175,181,191,223,227,233,235,281,331,421,433,445,505,511,541,661,757,877,937] : List ℕ),
      d∣padicValNat 2 n/64 ∧ r∣2^(64*d)+1 ∧ 4≤S.card ∧
      (S.card=4 → r=7937 ∧ d=31) ∧
      (if d=55 then 10 else if d∈([23,43,119,445] : List ℕ) then 8 else if d∈([59,77,157,175,223,235,505] : List ℕ) then 6 else 4) ≤ S.card

def H2 : Prop :=
  ∃ B : ℕ, ∀ n t : ℕ, ∀ S : Finset ℕ,
    padicValNat 2 n=1984*(2*t+1) →
    Erdos1052.IsUnitaryPerfect n → (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    S.card=4 → 7937∈S → (274177^2∣n ∨ 137089^2∣n) → 67280421310721^2∣n →
    (∀ z∈S,128≤z ∧ S.card+3≤z) →
    (∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    2501/2500 < ∏ z∈S,(1+5/(z:ℚ)) →
    (∀ q : ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧ 31∣n ∧ 223∣n ∧ 991∣n ∧ 1783∣n → t≤B

def H3 : Prop :=
  ∃ B : ℕ, ∀ n d t : ℕ, ∀ S : Finset ℕ, d∈([23,31,43,55,59,73,77,103,119,131,157,167,175,181,191,223,227,233,235,281,331,421,433,445,505,511,541,661,757,877,937] : List ℕ) →
    padicValNat 2 n=64*d*(2*t+1) → Erdos1052.IsUnitaryPerfect n →
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 5≤S.card → S.card≤20 →
    (if d=55 then 10 else if d∈([23,43,119,445] : List ℕ) then 8 else if d∈([59,77,157,175,223,235,505] : List ℕ) then 6 else 4) ≤ S.card →
    (∃ r∈S,r<250100 ∧ r∣2^(64*d)+1) →
    (274177^2∣n ∨ 137089^2∣n) → 67280421310721^2∣n →
    (∀ z∈S,128≤z ∧ S.card+3≤z) →
    (∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    2501/2500 < ∏ z∈S,(1+5/(z:ℚ)) →
    (∀ q : ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧ 31∣n ∧ 223∣n ∧ 991∣n ∧ 1783∣n → t≤B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.H2 := by
  intro cut ⟨B,hB⟩ ⟨C,hC⟩ r hr
  refine ⟨64*937*(2*max B C+1),?_⟩
  intro n hn _ S hS hz hupper _ h3 h5 h7 h19 _ _ _ h31 small h223 h991 h1783
    _ thick card rS seed _ _ _ ha h128 _ companion hQ
  obtain ⟨d,hd,hdv,hshort,hfour,hex,hcount⟩ :=
    cut n r S hn hS hz hupper thick small h5 companion hQ ha hr rS h128 seed
  have dlim : d≤937 := by
    have h : ([23,31,43,55,59,73,77,103,119,131,157,167,175,181,191,223,227,233,235,281,331,421,433,445,505,511,541,661,757,877,937] : List ℕ).all (fun j => decide (j≤937)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h d hd)
  obtain ⟨t,he⟩ := odd_multiple ha hdv
  have divs : 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧ 31∣n ∧ 223∣n ∧ 991∣n ∧ 1783∣n :=
    ⟨h3,h5,h7,h19,h31,h223,h991,h1783⟩
  have htB : t ≤ max B C := by
    by_cases h4 : S.card=4
    · obtain ⟨rfl,rfl⟩ := hex h4
      exact (hB n t S he hn hS h4 rS companion hQ hz hupper thick small divs).trans (le_max_left B C)
    · exact (hC n d t S hd he hn hS (Nat.lt_of_le_of_ne hfour (Ne.symm h4)) card hcount ⟨r,rS,hr,hshort⟩
        companion hQ hz hupper thick small divs).trans (le_max_right B C)
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 64 dlim) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 htB) 1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2
