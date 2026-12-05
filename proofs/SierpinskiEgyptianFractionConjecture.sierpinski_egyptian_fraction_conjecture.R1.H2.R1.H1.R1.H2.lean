import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H1_R1
import Mathlib.Tactic.Ring

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.IntervalCases

import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Mod13

abbrev Cert (P : ℕ → Prop) : Prop :=
  ∀ n x y z : ℕ, 0<n → 0<x → 0<y → 0<z → 5*x*y*z=n*(y*z+x*z+x*y) → P n

lemma type_one (P : ℕ → Prop)
    (cert : Cert P)
    (n a b c d : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : 5*a*b*c*d=c+n*a+n*b) : P n := by
  apply cert n (a*b*d*n) (a*c*d) (b*c*d) hn
    (by positivity) (by positivity) (by positivity)
  calc
    5*(a*b*d*n)*(a*c*d)*(b*c*d) = (a*b*c*d^2*n)*(5*a*b*c*d) := by ring
    _ = (a*b*c*d^2*n)*(c+n*a+n*b) := congrArg (fun v => (a*b*c*d^2*n)*v) h
    _ = n*((a*c*d)*(b*c*d)+(a*b*d*n)*(b*c*d)+(a*b*d*n)*(a*c*d)) := by ring

lemma type_two (P : ℕ → Prop)
    (cert : Cert P)
    (n a b c d : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : 5*a*b*c*d=n*c+a+b) : P n := by
  apply cert n (a*b*d) (a*c*d*n) (b*c*d*n) hn
    (by positivity) (by positivity) (by positivity)
  calc
    5*(a*b*d)*(a*c*d*n)*(b*c*d*n) = (a*b*c*d^2*n^2)*(5*a*b*c*d) := by ring
    _ = (a*b*c*d^2*n^2)*(n*c+a+b) := congrArg (fun v => (a*b*c*d^2*n^2)*v) h
    _ = n*((a*c*d*n)*(b*c*d*n)+(a*b*d)*(b*c*d*n)+(a*b*d)*(a*c*d*n)) := by ring

lemma shifted (P : ℕ → Prop)
    (cert : Cert P)
    (n a b s : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b) (hs : 0<s)
    (h : 5*a*b*s=n+a+b) : P n := by
  apply cert n (a*b*s) (n*b*s) (n*a*s) hn
    (by positivity) (by positivity) (by positivity)
  calc
    5*(a*b*s)*(n*b*s)*(n*a*s) = (n^2*a*b*s^2)*(5*a*b*s) := by ring
    _ = (n^2*a*b*s^2)*(n+a+b) := congrArg (fun v => (n^2*a*b*s^2)*v) h
    _ = n*((n*b*s)*(n*a*s)+(a*b*s)*(n*a*s)+(a*b*s)*(n*b*s)) := by ring

lemma third (P : ℕ → Prop)
    (cert : Cert P)
    (n a b : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (h₁ : 10*a=n+39) (h₂ : 39*b=2*n+1) : P n := by
  have h : 10*a*b=n*b+2*n+1 := by
    calc
      10*a*b = (n+39)*b := by rw [h₁]
      _ = n*b+39*b := by ring
      _ = n*b+2*n+1 := by rw [h₂]; ring
  apply cert n (2*a) (a*b) (2*n*a*b) hn
    (by positivity) (by positivity) (by positivity)
  calc
    5*(2*a)*(a*b)*(2*n*a*b) = (2*n*a^2*b)*(10*a*b) := by ring
    _ = (2*n*a^2*b)*(n*b+2*n+1) := congrArg (fun v => (2*n*a^2*b)*v) h
    _ = n*((a*b)*(2*n*a*b)+(2*a)*(2*n*a*b)+(2*a)*(a*b)) := by ring


lemma family2 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+2521) := by
  apply type_two P cert (16380*k+2521) 1 13 1 (252*k+39) <;> first | positivity | ring


lemma family3 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+3781) := by
  apply shifted P cert (16380*k+3781) 2 (420*k+97) 4 <;> first | positivity | ring


lemma family4 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+5041) := by
  apply type_one P cert (16380*k+5041) 2 (1134*k+349) (126*k+39) 13 <;> first | positivity | ring


lemma family5 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+6301) := by
  apply type_one P cert (16380*k+6301) 26 (6174*k+2375) (126*k+49) 1 <;> first | positivity | ring


lemma family6 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+7561) := by
  apply type_one P cert (16380*k+7561) 13 (1224*k+565) (36*k+17) 7 <;> first | positivity | ring


lemma family7 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+8821) := by
  apply type_one P cert (16380*k+8821) 13 (11214*k+6039) (126*k+68) 2 <;> first | positivity | ring


lemma family8 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+10081) := by
  apply third P cert (16380*k+10081) (1638*k+1012) (840*k+517) <;> first | positivity | ring


lemma family9 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+11341) := by
  apply type_one P cert (16380*k+11341) 13 (6264*k+4337) (36*k+25) 7 <;> first | positivity | ring


lemma family10 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+12601) := by
  apply type_two P cert (16380*k+12601) 1 26 3 (126*k+97) <;> first | positivity | ring


lemma family11 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+13861) := by
  apply type_one P cert (16380*k+13861) 26 (8694*k+7357) (126*k+107) 1 <;> first | positivity | ring


lemma family12 (P : ℕ → Prop)
    (cert : Cert P) (k : ℕ) : P (16380*k+15121) := by
  apply type_one P cert (16380*k+15121) 13 (2394*k+2210) (126*k+117) 2 <;> first | positivity | ring


lemma outside_thirteen (P : ℕ → Prop)
    (cert : Cert P) (p : ℕ) (hp : p.Prime)
    (h180 : p%180=1) (hbig : 18001<p) (h7 : p%7=1) (h13 : p%13≠1) : P p := by
  have h1260 : p%1260=1 := by omega
  let k := p/1260
  let t := k/13
  have hlt : k%13<13 := Nat.mod_lt _ (by decide)
  have hform : p=16380*t+1260*(k%13)+1 := by dsimp [t,k]; omega
  interval_cases hj : k%13
  · have h : p%13=1 := by omega
    exact (h13 h).elim
  · have hd : 13 ∣ p := by omega
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide : ¬ (13:ℕ)=1)
    omega


  · have he : p=16380*t+2521 := by omega
    rw [he]
    exact family2 P cert t


  · have he : p=16380*t+3781 := by omega
    rw [he]
    exact family3 P cert t


  · have he : p=16380*t+5041 := by omega
    rw [he]
    exact family4 P cert t


  · have he : p=16380*t+6301 := by omega
    rw [he]
    exact family5 P cert t


  · have he : p=16380*t+7561 := by omega
    rw [he]
    exact family6 P cert t


  · have he : p=16380*t+8821 := by omega
    rw [he]
    exact family7 P cert t


  · have he : p=16380*t+10081 := by omega
    rw [he]
    exact family8 P cert t


  · have he : p=16380*t+11341 := by omega
    rw [he]
    exact family9 P cert t


  · have he : p=16380*t+12601 := by omega
    rw [he]
    exact family10 P cert t


  · have he : p=16380*t+13861 := by omega
    rw [he]
    exact family11 P cert t


  · have he : p=16380*t+15121 := by omega
    rw [he]
    exact family12 P cert t





end OMA.Mod13

theorem OMA.solution :
    OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro p hp h180 hbig _ _ _ _ _ h7 h13
  exact OMA.Mod13.outside_thirteen SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition
    (fun n x y z hn hx hy hz h =>
      OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity
        hn hx hy hz h) p hp h180 hbig h7 h13
