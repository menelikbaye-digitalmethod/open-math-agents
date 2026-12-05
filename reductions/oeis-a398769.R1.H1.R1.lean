import OMAReductions.R_oeis_a398769_R1
import Mathlib.Tactic.Ring

namespace TwoFives
theorem sevens {w : List ℕ} (ok : ∀ d∈w,d=7) :
    9*Nat.ofDigits 10 w+7=7*10^w.length ∧ w.prod=7^w.length ∧ w.sum=7*w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    obtain rfl := ok d (by simp)
    obtain ⟨a,b,c⟩ := ih (fun x hx => ok x (by simp [hx]))
    simp only [Nat.ofDigits_cons,List.length_cons,pow_succ,List.prod_cons,List.sum_cons,b,c]
    constructor
    · omega
    constructor <;> omega

theorem one_five {w : List ℕ} (ok : ∀d∈w,d=5 ∨ d=7) (one : w.count 5=1) :
    ∃ i a : ℕ, w.length=a+1 ∧ i<w.length ∧
    9*Nat.ofDigits 10 w+7+18*10^i=7*10^w.length ∧ w.prod=5*7^a ∧ w.sum+2=7*w.length := by
  induction w with
  | nil => simp at one
  | cons d w ih =>
    have tail : ∀x∈w, x=5 ∨ x=7 := fun x hx => ok x (by simp [hx])
    rcases ok d (by simp) with rfl|rfl
    · have z : w.count 5=0 := by simpa [List.count_cons] using one
      have m := List.count_eq_zero.mp z
      obtain ⟨a,b,c⟩ := sevens (fun d hd => (tail d hd).resolve_left (by rintro rfl; exact m hd))
      refine ⟨0,w.length,rfl,by simp,?_,?_,?_⟩
      · simp only [Nat.ofDigits_cons,List.length_cons,pow_succ,pow_zero]; omega
      · simp [b]
      · simp [c]; omega
    · have z : w.count 5=1 := by simpa [List.count_cons] using one
      obtain ⟨i,a,eq,il,hp,prod,sum⟩ := ih tail z
      refine ⟨i+1,a+1,by simp [eq],by simp [il],?_,?_,?_⟩
      · simp only [Nat.ofDigits_cons,List.length_cons,pow_succ]; omega
      · simp only [List.prod_cons,prod,pow_succ]; omega
      · simp only [List.sum_cons,List.length_cons]; omega

theorem encode {k : ℕ} (L : List ℕ) (val : Nat.ofDigits 10 L=k)
    (ok : ∀ d∈L, d=5 ∨ d=7) (count : L.count 5=2) (last : k%10=5) :
    ∃ j : ℕ, 0<j ∧ j<L.length ∧
    9*k+25+18*10^j=7*10^L.length ∧ L.prod=25*7^(L.length-2) ∧ L.sum+4=7*L.length := by
  cases L with
  | nil => simp at count
  | cons d w =>
    have hd := ok d (by simp)
    rw [←val,Nat.ofDigits_cons,Nat.add_mul_mod_self_left] at last
    have de : d=5 := by omega
    subst d
    have z : w.count 5=1 := by have := count; simp at this; omega
    obtain ⟨i,a,eq,il,he,pr,su⟩ := one_five (fun x hx => ok x (by simp [hx])) z
    refine ⟨i+1,by omega,by simp [il],?_,?_,?_⟩
    · rw [←val,Nat.ofDigits_cons,List.length_cons,pow_succ,pow_succ]; omega
    · simp [eq,pr]; omega
    · simp only [List.sum_cons,List.length_cons]; omega

end TwoFives
namespace TwoFives

theorem no_small_sum {n j k : ℕ} (odd : n%2=1) (ph : j=6*(j/6)+3)
    (value : 9*k+25+18*10^j=7*10^n) : ¬11∣k ∧ ¬13∣k := by
  have test (p : ℕ) (cycle : 10^6 ≡ 1 [MOD p]) (nz : ∀ r : Fin 6, r.val%2=1 →
      (25+18*10^3)%p ≠ (7*10^r.val)%p) : ¬p∣k := by
    intro pk
    have step (a : ℕ) : 10^a ≡ 10^(a%6) [MOD p] := by
      have eg : a=6*(a/6)+a%6 := by omega
      conv_lhs => rw [eg,pow_add,pow_mul]
      simpa using (cycle.pow (a/6)).mul_right (10^(a%6))
    have j3 : j%6=3 := by omega
    have ja := step j
    rw [j3] at ja
    have b := (ja.mul_left 18).add_left 25
    have n0 := (Nat.modEq_zero_iff_dvd.mpr pk).mul_left 9
    rw [Nat.mul_zero] at n0
    have sum0 := n0.add (Nat.ModEq.refl (n:=p) (25+18*10^j))
    rw [Nat.zero_add,←Nat.add_assoc,value] at sum0
    have ne := nz ⟨n%6,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
    exact ne ((sum0.trans b).symm.trans ((step n).mul_left 7))
  exact ⟨test 11 (by decide) (by decide),test 13 (by decide) (by decide)⟩

end TwoFives
namespace OMA.R_oeis_a398769_R1_H1_R1

/-- The 7-power condition excludes short words and recovers the interior 5 position
using a modulus with only logarithmically many factors of 7. -/
def H1 : Prop := ∀ n j : ℕ, 3≤n → n%2=1 → j<n →
    7*10^n ≡ 25+18*10^j [MOD 7^(n-2)] →
    10001≤n ∧ j=6*(j/6)+3 ∧
    (List.range ((n+2)/6)).find? (fun b => decide
      (7*10^n ≡ 25+18*10^(6*b+3) [MOD 7^min (n-2) (Nat.log 7 n+2)]))=some (j/6)

/-- For each surviving length, test only its recovered position by an arithmetic
congruence; constructing or ranging over decimal words is unnecessary. -/
def H2 : Prop := ∀ n : ℕ, 10001≤n → n%2=1 →
    (¬5∣7*n-4) → (¬11∣7*n-4) → (¬13∣7*n-4) → ∀ b : ℕ,
    (List.range ((n+2)/6)).find? (fun c => decide
      (7*10^n ≡ 25+18*10^(6*c+3) [MOD 7^min (n-2) (Nat.log 7 n+2)]))=some b →
    ¬(7*10^n ≡ 25+18*10^(6*b+3) [MOD 225*7^(n-2)*(7*n-4)])

theorem main : H1 → H2 → OMA.R_oeis_a398769_R1.H1 := by
  intro position test k
  dsimp only
  intro odd ab count seven last hit
  let L := Nat.digits 10 k
  let n := L.length
  obtain ⟨j,jp,jn,word,prod,sum⟩ := TwoFives.encode L (Nat.ofDigits_digits 10 k) ab count last
  have ng : 3≤n := by
    have le := List.count_le_length (a:=5) (l:=L)
    change L.count 5=2 at count
    change n%2=1 at odd
    change L.count 5≤n at le
    omega
  change L.prod*L.sum∣k at hit
  change L.prod=25*7^(n-2) at prod
  change L.sum+4=7*n at sum
  change 9*k+25+18*10^j=7*10^n at word
  have se : 7*n-4=L.sum := by omega
  have dp : 7^(n-2)∣k := by
    have dp0 : 7^(n-2)∣L.prod := by rw [prod]; exact dvd_mul_left _ _
    exact dp0.trans ((dvd_mul_right L.prod L.sum).trans hit)
  have eq : 7*10^n=9*k+(25+18*10^j) := by omega
  have raw : 7*10^n ≡ 25+18*10^j [MOD 7^(n-2)] := by
    rw [eq,Nat.add_comm]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right dp 9)
  obtain ⟨lb,jform,first⟩ := position n j ng odd jn raw
  have ⟨nok11,nok13⟩ := TwoFives.no_small_sum odd jform word
  have sd : L.sum∣k := (dvd_mul_left _ _).trans hit
  have no5 : ¬5∣7*n-4 := by
    rw [se]
    intro five
    have compat : 25*5∣L.prod*L.sum := Nat.mul_dvd_mul (prod ▸ dvd_mul_right _ _) five
    exact OMA.R_oeis_a398769_R1.three_fives_impossible k (by omega) ab (compat.trans hit)
  have contradiction := test n lb odd no5 (fun h => nok11 ((se ▸ h).trans sd))
    (fun h => nok13 ((se ▸ h).trans sd)) (j/6) first
  apply contradiction
  rw [←jform,eq,Nat.add_comm (9*k),Nat.add_modEq_left_iff,se]
  have scaled := Nat.mul_dvd_mul_left 9 hit
  rw [prod] at scaled
  convert scaled using 1
  ring
end OMA.R_oeis_a398769_R1_H1_R1
