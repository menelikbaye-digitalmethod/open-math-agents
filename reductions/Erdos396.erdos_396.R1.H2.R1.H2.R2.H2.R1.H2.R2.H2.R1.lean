import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2
import Mathlib

/-! A prime cutoff sufficient for a three-factor divisor certificate on the cubic scale.
Pack the prime factors into four bins of capacity `Y`. If a prime fits in none of them,
multiplying the four failed inequalities contradicts the cubic bound on that prime.
At least one final bin is at most `Y/2`, so the other three give the required divisor.
The two remaining questions concern only the largest prime factors in finite windows. -/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

open Finset

/-- Extension from nine to eighteen consecutive integers at the ordinary smoothness cutoff. -/
def H1 : Prop := by
  classical
  exact ∃ C J : ℕ, ∀ Y ≥ J,
    let first (P : ℕ → Prop) := (Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∀ i < 9, P (m-i))
    let both (P : ℕ → Prop) := (first P).filter (fun m => ∀ i < 9, P (m+9-i))
    (first (fun t : ℕ => ∀ p : ℕ, p.Prime → p ∣ t → p ≤ Y)).card ≤ C * (both (fun t : ℕ => ∀ p : ℕ, p.Prime → p ∣ t → p ≤ Y)).card

/-- The cost of tightening the prime cutoff on an eighteen-term smooth window. -/
def H2 : Prop := by
  classical
  exact ∃ D J : ℕ, ∀ Y ≥ J,
    let first (P : ℕ → Prop) := (Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∀ i < 9, P (m-i))
    let both (P : ℕ → Prop) := (first P).filter (fun m => ∀ i < 9, P (m+9-i))
    (both (fun t : ℕ => ∀ p : ℕ, p.Prime → p ∣ t → p ≤ Y)).card ≤ D * (both (fun t : ℕ => ∀ p : ℕ, p.Prime → p ∣ t → 2*p^3 ≤ Y)).card

theorem pack_four {Y : ℕ} (hY : 1 ≤ Y) (n : ℕ) (hn : 0 < n) (hnY : n ≤ 2*Y^3)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → 2*p^3 ≤ Y) :
    ∃ a b c d : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧ d ≤ Y ∧ a*b*c*d = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨1,1,1,1,hY,hY,hY,hY,by simpa using h1.symm⟩
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ : p ∣ n := Nat.minFac_dvd n
    have hm0 : 0 < m := by by_contra! h; simp_all
    have hmn : m < n := by
      rw [hm]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm0
    obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := ih m hmn hm0 (by omega)
      (fun q hq hqm => hs q hq (dvd_trans hqm ⟨p, by simpa [Nat.mul_comm] using hm⟩))
    have hsmall := hs p hp (Nat.minFac_dvd n)
    by_cases hA : a*p ≤ Y
    · exact ⟨a*p,b,c,d,hA,hb,hc,hd,by rw [hm, ← he]; ring⟩
    by_cases hB : b*p ≤ Y
    · exact ⟨a,b*p,c,d,ha,hB,hc,hd,by rw [hm, ← he]; ring⟩
    by_cases hC : c*p ≤ Y
    · exact ⟨a,b,c*p,d,ha,hb,hC,hd,by rw [hm, ← he]; ring⟩
    refine ⟨a,b,c,d*p,ha,hb,hc,?_,by rw [hm, ← he]; ring⟩
    by_contra! hD
    have lt4 : Y^4 < (a*p)*(b*p)*(c*p)*(d*p) := by
      have hA' : Y < a*p := by omega
      have hB' : Y < b*p := by omega
      have hC' : Y < c*p := by omega
      rw [show Y^4 = Y*Y*Y*Y by ring]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA' hB') hC') hD
    have hupper : (a*p)*(b*p)*(c*p)*(d*p) ≤ Y^4 := by
      calc
        _ = n*p^3 := by rw [hm, ← he]; ring
        _ ≤ (2*Y^3)*p^3 := Nat.mul_le_mul_right _ hnY
        _ = Y^3*(2*p^3) := by ring
        _ ≤ Y^3*Y := Nat.mul_le_mul_left _ hsmall
        _ = _ := by ring
    omega

theorem three_from_four {Y n : ℕ} (hY : 32 ≤ Y) (hlo : Y^3 ≤ n) (hhi : n ≤ 2*Y^3)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → 2*p^3 ≤ Y) :
    ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧ 2*Y^2 ≤ a*b*c ∧ a*b*c ∣ n := by
  have hY0 : 0 < Y := by omega
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := pack_four (by omega : 1 ≤ Y) n
    ((pow_pos hY0 3).trans_le hlo) hhi hs
  have use_small (w x y z : ℕ) (hx : x ≤ Y) (hy : y ≤ Y) (hz : z ≤ Y)
      (heq : n = (x*y*z)*w) (hw : 2*w ≤ Y) :
      ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧ 2*Y^2 ≤ a*b*c ∧ a*b*c ∣ n := by
    refine ⟨x,y,z,hx,hy,hz,?_,⟨w,heq⟩⟩
    apply Nat.le_of_mul_le_mul_left (c := Y) _ hY0
    calc Y*(2*Y^2) = 2*Y^3 := by ring
         _ ≤ 2*n := Nat.mul_le_mul_left 2 hlo
         _ = (2*w)*(x*y*z) := by rw [heq]; ring
         _ ≤ Y*(x*y*z) := Nat.mul_le_mul_right _ hw
  by_cases hA : 2*a ≤ Y
  · exact use_small a b c d hb hc hd (by rw [← he]; ring) hA
  by_cases hB : 2*b ≤ Y
  · exact use_small b a c d ha hc hd (by rw [← he]; ring) hB
  by_cases hC : 2*c ≤ Y
  · exact use_small c a b d ha hb hd (by rw [← he]; ring) hC
  apply use_small d a b c ha hb hc he.symm
  by_contra! hD
  have lt4 : Y^4 < (2*a)*(2*b)*(2*c)*(2*d) := by
    rw [show Y^4 = Y*Y*Y*Y by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)) (by omega)) hD
  have ge4 : (2*a)*(2*b)*(2*c)*(2*d) ≤ Y^4 := by
    calc _ = 16*n := by rw [← he]; ring
         _ ≤ 16*(2*Y^3) := Nat.mul_le_mul_left _ hhi
         _ = 32*Y^3 := by ring
         _ ≤ Y*Y^3 := Nat.mul_le_mul_right _ hY
         _ = _ := by ring
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2.H2 := by
  classical
  rintro ⟨C,J,hC⟩ ⟨D,L,hD⟩
  refine ⟨C*D, max 32 (max J L), ?_⟩
  intro Y hY
  let I := Icc (Y^3+9) (2*Y^3-9)
  let first (P : ℕ → Prop) := I.filter (fun m => ∀ i < 9, P (m-i))
  let both (P : ℕ → Prop) := (first P).filter (fun m => ∀ i < 9, P (m+9-i))
  let smooth := (fun t : ℕ => ∀ p : ℕ, p.Prime → p ∣ t → p ≤ Y)
  let small := (fun t : ℕ => ∀ p : ℕ, p.Prime → p ∣ t → 2*p^3 ≤ Y)
  let cert := fun t : ℕ => ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧ 2*Y^2 ≤ a*b*c ∧ a*b*c ∣ t
  suffices h : (first cert).card ≤ C*D*(both cert).card by
    convert h using 1
    all_goals congr 2
    all_goals ext m
    all_goals simp [first, both, I, cert]
  have h32 : 32 ≤ Y := by omega
  have hypos : 0 < Y^3 := pow_pos (by omega) 3
  have left : first cert ⊆ first smooth := by
    intro m hm
    simp only [first, mem_filter] at hm ⊢
    obtain ⟨hI, hw⟩ := hm
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    refine ⟨hI, ?_⟩
    intro i hi p hp hpt
    obtain ⟨a,b,c,ha,hb,hc,hs,hd⟩ := hw i hi
    exact OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2.certified_prime (by omega) (by omega) (by omega) hp hpt ha hb hc hs hd
  have right : both small ⊆ both cert := by
    intro m hm
    simp only [both, first, mem_filter] at hm ⊢
    obtain ⟨⟨hI,hleft⟩, hright⟩ := hm
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    refine ⟨⟨hI, ?_⟩, ?_⟩
    · intro i hi
      exact three_from_four h32 (by omega) (by omega) (hleft i hi)
    · intro i hi
      exact three_from_four h32 (by omega) (by omega) (hright i hi)
  calc (first cert).card ≤ (first smooth).card := card_le_card left
       _ ≤ C*(both smooth).card := hC Y (by omega)
       _ ≤ C*(D*(both small).card) := Nat.mul_le_mul_left C (hD Y (by omega))
       _ = (C*D)*(both small).card := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card right)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1
