import OMAStatements.S_oeis_a263613

namespace OMA.R_oeis_a263613_R1
open OMA.S_oeis_a263613 PowerSeries

/-- Palindromicity of the cube forces palindromicity of the root. -/
def H1 : Prop := ∀ r : ℕ, IsBase4Palindrome (r^3) → IsBase4Palindrome r

/-- Classify roots for which both the root and the cube are palindromic. -/
def H2 : Prop := ∀ r : ℕ, IsBase4Palindrome r → IsBase4Palindrome (r^3) →
  r = 0 ∨ r = 1 ∨ ∃ k : ℕ, r = 4^(k+1)+1

lemma family (k : ℕ) : IsTerm ((4^(k+1)+1)^3) ∧
    Nat.ofDigits 10 (Nat.digits 4 ((4^(k+1)+1)^3)) = (10^(k+1)+1)^3 := by
  let z := List.replicate k 0
  let L : List ℕ := [1] ++ z ++ [3] ++ z ++ [3] ++ z ++ [1]
  have value (b : ℕ) : Nat.ofDigits b L = (b^(k+1)+1)^3 := by
    simp [L,z,Nat.ofDigits_append,Nat.ofDigits_cons,Nat.ofDigits_replicate_zero,pow_succ]
    ring
  have digits : Nat.digits 4 ((4^(k+1)+1)^3) = L := by
    rw [← value 4]
    apply Nat.digits_ofDigits _ (by decide)
    · intro d hd
      simp [L,z,List.mem_replicate] at hd
      omega
    · intro h
      simp [L,List.append_assoc]
  have pal : L.reverse = L := by simp [L,z,List.reverse_append,List.append_assoc]
  exact ⟨⟨⟨_,rfl⟩,by simpa only [IsBase4Palindrome,digits] using pal⟩,digits ▸ value 10⟩

lemma terms (root : H1) (classify : H2) : a 1 = 0 ∧ a 2 = 1 ∧
    ∀ k : ℕ, a (k+3) = (10^(k+1)+1)^3 := by
  let g : ℕ → ℕ | 0 => 0 | 1 => 1 | k+2 => (4^(k+1)+1)^3
  have strict : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    rintro (_|(_|k))
    · decide
    · decide
    · change (4^(k+1)+1)^3 < (4^(k+2)+1)^3
      gcongr <;> omega
  have ran : Set.range g = Set.ofPred IsTerm := by
    ext m
    change (∃ n, g n = m) ↔ IsTerm m
    constructor
    · rintro ⟨(_|(_|k)),rfl⟩
      · exact ⟨⟨0,rfl⟩,rfl⟩
      · exact ⟨⟨1,rfl⟩,rfl⟩
      · exact (family k).1
    · rintro ⟨⟨r,rfl⟩,h⟩
      rcases classify r (root r h) h with rfl | rfl | ⟨k,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨k+2,rfl⟩
  have inf : (Set.ofPred IsTerm).Infinite := ran ▸ Set.infinite_range_of_injective strict.injective
  have nth : Nat.nth IsTerm = g := ((Nat.nth_strictMono inf).range_inj strict).mp
    ((Nat.range_nth_of_infinite inf).trans ran.symm)
  simp only [a,term,nth]
  exact ⟨rfl,rfl,fun k => (family k).2⟩

lemma recurrence (digits : ∀ k : ℕ, a (k+3) = (10^(k+1)+1)^3) (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 1111*(a (n-1) : ℤ)-112110*(a (n-2) : ℤ)+
      1111000*(a (n-3) : ℤ)-1000000*(a (n-4) : ℤ) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+7 := ⟨n-7,by omega⟩
  rw [show k+7=(k+4)+3 by omega, digits,
      show k+4+3-1=(k+3)+3 by omega, digits,
      show k+4+3-2=(k+2)+3 by omega, digits,
      show k+4+3-3=(k+1)+3 by omega, digits,
      show k+4+3-4=k+3 by omega, digits]
  push_cast
  simp only [pow_add]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263613.main := by
  intro h₁ h₂
  obtain ⟨first,second,digits⟩ := terms h₁ h₂
  refine ⟨recurrence digits,?_⟩
  let P := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
  change (X-1)*(10*X-1)*(100*X-1)*(1000*X-1)*P = _
  rw [show (X-1)*(10*X-1)*(100*X-1)*(1000*X-1)*P =
    C (1000000 : ℤ)*(X^4*P)-C 1111000*(X^3*P)+C 112110*(X^2*P)-C 1111*(X^1*P)+P by
      simp only [map_ofNat]; ring,
    show (X : PowerSeries ℤ)^2*(-7000000*X^4+6446000*X^3-336330*X^2+220*X+1) =
      -(C (7000000 : ℤ)*X^6)+C 6446000*X^5-C 336330*X^4+C 220*X^3+X^2 by
      simp only [map_ofNat]; ring]
  apply PowerSeries.ext
  intro n
  simp only [map_add,map_sub,map_neg,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow, P,coeff_mk]
  by_cases small : n ≤ 6
  · interval_cases n <;> norm_num [first,second,digits 0,digits 1,digits 2,digits 3]
  · have step := recurrence digits n (by omega)
    simp (disch := omega) only [if_pos,if_neg,mul_zero,neg_zero,add_zero,sub_zero]
    linarith

end OMA.R_oeis_a263613_R1
