import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1

/-! Removes 538 of the 1024 subprogressions modulo 2^18 in the four assigned
modulo-1024 classes. Every discarded subprogression descends within 18 accelerated
steps, with its slope checked as well as its least representative. The two
hypotheses concern only the 486 remaining subprogressions. This does not prove
the Collatz conjecture or the assigned universal descent assertion.
The affine iterate and accelerated-to-original bridge are from the merged parent
by Ciphore (PR42519); no unmerged result is imported. -/

namespace OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1

open Function OMA.S_opg_strange_series
open OMA.R_opg_strange_series_R1_H2_R1_H2_R1

theorem refinement_descent (s mask : ℕ)
    (certificate : ∀ T : ℕ → ℕ,
      T = (fun v => if v%2=0 then v/2 else (3*v+1)/2) →
      ∀ q : Fin 256, mask.testBit q.val=false →
        ∃ j : Fin 19, T^[j.val] (1024*q.val+s)<1024*q.val+s ∧
          T^[j.val] (262144+(1024*q.val+s))≤262144+T^[j.val] (1024*q.val+s))
    (n : ℕ) (hn : 1<n) (hclass : n%1024=s)
    (hmask : mask.testBit ((n%262144)/1024)=false) :
    ∃ k, f^[k] n<n := by
  let T := fun v : ℕ => if v%2=0 then v/2 else (3*v+1)/2
  let q : Fin 256 := ⟨(n%262144)/1024,by have := Nat.mod_lt n (by decide : 0<262144); omega⟩
  let b := 1024*q.val+s
  have hb : b=n%262144 := by
    have hh : (n%262144)%1024=s := by
      rw [Nat.mod_mod_of_dvd n (by decide : 1024∣262144),hclass]
    dsimp [b,q]
    omega
  have hnq : n=262144*(n/262144)+b := by omega
  obtain ⟨j,hdrop,hslope⟩ := certificate T rfl q hmask
  change T^[j.val] b<b at hdrop
  change T^[j.val] (262144+b)≤262144+T^[j.val] b at hslope
  let d := 2^(18-j.val)
  have hj : j.val≤18 := by omega
  have hd : 2^j.val*d=262144 := by
    dsimp [d]
    rw [←pow_add,show j.val+(18-j.val)=18 by omega]
    decide
  obtain ⟨a,ha⟩ := residue_affine T (fun _ => rfl) j.val b
  have ha1 := ha d
  rw [hd] at ha1
  have had : a*d≤262144 := by omega
  have hcalc : T^[j.val] n=a*d*(n/262144)+T^[j.val] b := by
    calc T^[j.val] n=T^[j.val] (2^j.val*(d*(n/262144))+b) := by
           rw [←Nat.mul_assoc,hd,←hnq]
         _ = _ := by rw [ha,Nat.mul_assoc]
  have hdesc : T^[j.val] n<n := by
    rw [hcalc]
    have := Nat.mul_le_mul_right (n/262144) had
    omega
  obtain hd | ⟨k,hk⟩ := accelerated_or_descent T (fun _ => rfl) n j.val hn
  · exact hd
  · exact ⟨k,by rwa [hk]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem certificate_47 (T : ℕ → ℕ)
    (hT : T=(fun v => if v%2=0 then v/2 else (3*v+1)/2)) :
    ∀ q : Fin 256, (0x41416111002171114141611120317111410120112031711100416111201141:ℕ).testBit q.val=false →
      ∃ j : Fin 19, T^[j.val] (1024*q.val+47)<1024*q.val+47 ∧
        T^[j.val] (262144+(1024*q.val+47))≤262144+T^[j.val] (1024*q.val+47) := by
  subst T
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem certificate_111 (T : ℕ → ℕ)
    (hT : T=(fun v => if v%2=0 then v/2 else (3*v+1)/2)) :
    ∀ q : Fin 256, (0x25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591:ℕ).testBit q.val=false →
      ∃ j : Fin 19, T^[j.val] (1024*q.val+111)<1024*q.val+111 ∧
        T^[j.val] (262144+(1024*q.val+111))≤262144+T^[j.val] (1024*q.val+111) := by
  subst T
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem certificate_207 (T : ℕ → ℕ)
    (hT : T=(fun v => if v%2=0 then v/2 else (3*v+1)/2)) :
    ∀ q : Fin 256, (0x4450505844480c5c4450404804480c5c4440105844480450401050584440085c:ℕ).testBit q.val=false →
      ∃ j : Fin 19, T^[j.val] (1024*q.val+207)<1024*q.val+207 ∧
        T^[j.val] (262144+(1024*q.val+207))≤262144+T^[j.val] (1024*q.val+207) := by
  subst T
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem certificate_239 (T : ℕ → ℕ)
    (hT : T=(fun v => if v%2=0 then v/2 else (3*v+1)/2)) :
    ∀ q : Fin 256, (0xffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef:ℕ).testBit q.val=false →
      ∃ j : Fin 19, T^[j.val] (1024*q.val+239)<1024*q.val+239 ∧
        T^[j.val] (262144+(1024*q.val+239))≤262144+T^[j.val] (1024*q.val+239) := by
  subst T
  decide +kernel

def H1 : Prop :=
  ∀ n : ℕ, 1<n →
    ((n%1024=47 ∧ (0x41416111002171114141611120317111410120112031711100416111201141:ℕ).testBit ((n%262144)/1024)=true) ∨
      (n%1024=207 ∧ (0x4450505844480c5c4450404804480c5c4440105844480450401050584440085c:ℕ).testBit ((n%262144)/1024)=true)) → ∃ k, f^[k] n<n

def H2 : Prop :=
  ∀ n : ℕ, 1<n →
    ((n%1024=111 ∧ (0x25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591:ℕ).testBit ((n%262144)/1024)=true) ∨
      (n%1024=239 ∧ (0xffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef:ℕ).testBit ((n%262144)/1024)=true)) → ∃ k, f^[k] n<n

theorem main : H1 → H2 → OMA.R_opg_strange_series_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn _ hres
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hres
  rcases hres with h47 | h111 | h207 | h239
  · by_cases hm : (0x41416111002171114141611120317111410120112031711100416111201141:ℕ).testBit ((n%262144)/1024)=true
    · exact h1 n hn (Or.inl ⟨h47,hm⟩)
    · exact refinement_descent 47 0x41416111002171114141611120317111410120112031711100416111201141
        certificate_47 n hn h47 (Bool.eq_false_iff.mpr hm)
  · by_cases hm : (0x25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591:ℕ).testBit ((n%262144)/1024)=true
    · exact h2 n hn (Or.inl ⟨h111,hm⟩)
    · exact refinement_descent 111 0x25b5f599d505b89db5b5f599954dfd9db595d509d54dfd9d9521f599d54df591
        certificate_111 n hn h111 (Bool.eq_false_iff.mpr hm)
  · by_cases hm : (0x4450505844480c5c4450404804480c5c4440105844480450401050584440085c:ℕ).testBit ((n%262144)/1024)=true
    · exact h1 n hn (Or.inr ⟨h207,hm⟩)
    · exact refinement_descent 207 0x4450505844480c5c4450404804480c5c4440105844480450401050584440085c
        certificate_207 n hn h207 (Bool.eq_false_iff.mpr hm)
  · by_cases hm : (0xffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef:ℕ).testBit ((n%262144)/1024)=true
    · exact h2 n hn (Or.inr ⟨h239,hm⟩)
    · exact refinement_descent 239 0xffbffeee3eff7eeffebe68fefeff7eeeff3ffefefeff7ea7ffbffefefeaf7eef
        certificate_239 n hn h239 (Bool.eq_false_iff.mpr hm)

end OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1
