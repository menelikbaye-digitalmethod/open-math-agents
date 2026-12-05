import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

/-!
Reduction of Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2
Credit: @Rexarrior
Delete the fork q and its two children. The reduced ratio n/v of the
remaining support determines the deleted parent (n), their product
(P), and their sum (v/k-P-1). Thus a partial support has at most one
possible completion of this shape, up to interchanging the children.
The two gap estimates concern binary and higher-arity forks: an extra
child is detected by the gcd of k with the remaining squarefree part.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2

-- A, B are the unshifted ratio after deleting a parent and two children.
theorem recover {A B p r q k : ℕ}
    (hA : 0 < A) (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hr3 : 3 ≤ r) (hk : 0 < k)
    (hshift : 1+q = k*(p*r))
    (he : A*(k*((1+p)*(1+r))) = B*q)
    (hpB : ¬p ∣ B) (hrB : ¬r ∣ B) :
    let g := A.gcd B
    let n := A/g
    let v := B/g
    n=q ∧ v=k*((1+p)*(1+r)) ∧ (n+1).gcd v=k ∧
      (n+1)/((n+1).gcd v)=p*r ∧ v/((n+1).gcd v)-(n+1)/((n+1).gcd v)-1=p+r := by
  have hpr : 3*p ≤ p*r := by nlinarith
  have hrp : 3*r ≤ p*r := by nlinarith
  have hprk : p*r ≤ k*(p*r) := Nat.le_mul_of_pos_left _ hk
  have hkq : k < q := by nlinarith [Nat.mul_le_mul_left k (show 3 ≤ p*r by omega)]
  have hpq : 1+p < q := by omega
  have hrq : 1+r < q := by omega
  have hnq (x : ℕ) (hx : 0 < x) (hl : x < q) : ¬ q ∣ x := fun h => (Nat.le_of_dvd hx h).not_gt hl
  have hqc : q.Coprime (k*((1+p)*(1+r))) := hq.coprime_iff_not_dvd.mpr (by
    simp only [hq.dvd_mul]
    exact fun h => h.elim (hnq _ hk hkq) (fun h' => h'.elim (hnq _ (by omega) hpq) (hnq _ (by omega) hrq)))
  have hqa : q ∣ A := by
    apply hqc.dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_left _ _
  obtain ⟨t, ht⟩ := hqa
  have htpos : 0<t := by by_contra! h; simp [show t=0 by omega] at ht; omega
  have hB : B=t*(k*((1+p)*(1+r))) := by
    apply Nat.eq_of_mul_eq_mul_right hq.pos
    rw [←he, ht]
    ac_rfl
  have hcop : (p*r).Coprime ((1+p)*(1+r)) := by
    apply Nat.Coprime.mul_left
    · apply hp.coprime_iff_not_dvd.mpr
      intro hh
      exact hpB (hB ▸ ((hh.trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)))
    · apply hr.coprime_iff_not_dvd.mpr
      intro hh
      exact hrB (hB ▸ ((hh.trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)))
  have g : A.gcd B=t := by rw [ht,hB,mul_comm q t,Nat.gcd_mul_left,hqc.gcd_eq_one,mul_one]
  dsimp only
  rw [g, ht, hB, Nat.mul_div_cancel _ htpos, Nat.mul_div_cancel_left _ htpos,
    add_comm q 1, hshift, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one,
    Nat.mul_div_cancel_left _ hk, Nat.mul_div_cancel_left _ hk]
  simp only [true_and]
  rw [show (1+p)*(1+r)=p*r+(p+r+1) by ring]; omega

/-- The numerical test reconstructs an exact balance, in the reverse direction. -/
theorem complete {A B x y : ℕ} :
    let g := A.gcd B
    let n := A/g
    let v := B/g
    let k := (n+1).gcd v
    (n+1)/k=x*y → v=k*((1+x)*(1+y)) →
      A*((1+n)*((1+x)*(1+y))) = B*(n*(x*y)) := by
  intro g n v k hprod hden
  have hA : n*g=A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have hB : v*g=B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have hq : (x*y)*k=n+1 := by
    rw [←hprod]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left (n+1) v)
  calc A*((1+n)*((1+x)*(1+y))) = (n*g)*(((x*y)*k)*((1+x)*(1+y))) := by
         rw [hA,hq,add_comm n 1]
       _ = ((k*((1+x)*(1+y)))*g)*(n*(x*y)) := by ring
       _ = B*(n*(x*y)) := by rw [←hden,hB]

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      let b := 2^a*c
      let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
      let m := ∏ l ∈ T, l
      let A := u*(∏ l ∈ T, (1+l))
      let B := (2*b)*m
      let n := A/(A.gcd B)
      let v := B/(A.gcd B)
      let k := (n+1).gcd v
      let P := (n+1)/k
      5 ≤ a → n.Prime → ¬n ∣ 2^a+1 → k.Coprime m →
      (let x := P.minFac
       let y := P/x
       x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧
        P=x*y ∧ v=k*((1+x)*(1+y)) ∧
        let W := insert n (insert x (insert y T))
        4 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬l ∣ b)) →
        P ≤ K*(v/k-P)

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      let b := 2^a*c
      let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
      let m := ∏ l ∈ T, l
      let A := u*(∏ l ∈ T, (1+l))
      let B := (2*b)*m
      let n := A/(A.gcd B)
      let v := B/(A.gcd B)
      let k := (n+1).gcd v
      let P := (n+1)/k
      5 ≤ a → n.Prime → ¬n ∣ 2^a+1 → ¬ k.Coprime m →
      (let x := P.minFac
       let y := P/x
       x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧
        P=x*y ∧ v=k*((1+x)*(1+y)) ∧
        let W := insert n (insert x (insert y T))
        4 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬l ∣ b)) →
        P ≤ K*(v/k-P)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H2 := by
  classical
  intro h₁ h₂ c hc hcf
  obtain ⟨K₁,h₁⟩ := h₁ c hc hcf
  obtain ⟨K₂,h₂⟩ := h₂ c hc hcf
  refine ⟨3*(max K₁ K₂), ?_⟩
  intro a S
  dsimp only
  intro ha hcard hI hS he q hq hn p r hp hr hps hrs hne hd
  let b := 2^a*c
  let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
  obtain ⟨k,hk0⟩ := hd
  have hk : 0<k := by by_contra! h; simp [show k=0 by omega] at hk0
  have hs : 1+q = k*(p*r) := by rw [hk0, mul_comm]
  have h3p := (Finset.mem_Icc.mp (hI hps)).1
  have h3r := (Finset.mem_Icc.mp (hI hrs)).1
  have hprk := Nat.le_mul_of_pos_left (p*r) hk
  have hpq : p ≠ q := by nlinarith
  have hrq : r ≠ q := by nlinarith
  let T := ((S.erase q).erase p).erase r
  have hp' : p ∈ S.erase q := Finset.mem_erase.mpr ⟨hpq,hps⟩
  have hr' : r ∈ (S.erase q).erase p := Finset.mem_erase.mpr
    ⟨hne.symm,Finset.mem_erase.mpr ⟨hrq,hrs⟩⟩
  have back : insert q (insert p (insert r T))=S := by
    simp only [T, Finset.insert_erase hr', Finset.insert_erase hp', Finset.insert_erase hq]
  have hT {z : ℕ} (hz : z ∈ T) : z ≠ r ∧ z ≠ p ∧ z ≠ q ∧ z ∈ S := by simpa [T] using hz
  have pf (f : ℕ → ℕ) : (∏ z ∈ S, f z) = f q * (f p * (f r * ∏ z ∈ T, f z)) := by
    rw [Finset.mul_prod_erase _ _ hr', Finset.mul_prod_erase _ _ hp', Finset.mul_prod_erase _ _ hq]
  let A := u*(∏ l ∈ T, (1+l))
  let m := ∏ l ∈ T, l
  let B := (2*b)*m
  have pres : A*(k*((1+p)*(1+r)))=B*q := by
    change u * _ = (2*b) * _ at he
    rw [pf (fun z => 1+z),pf (fun z => z),hs] at he
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp.pos hr.pos)
    simpa only [A,B,m,mul_assoc,mul_comm,mul_left_comm] using he
  have free (x : ℕ) (hx : x ∈ S) (hout : x ∉ T) : ¬x ∣ B := by
    have hh := (hS x hx).1
    intro h
    rcases hh.dvd_mul.mp h with h|h
    · rcases hh.dvd_mul.mp h with h|h
      · have hle := Nat.le_of_dvd (by decide : 0<2) h
        have := (Finset.mem_Icc.mp (hI hx)).1
        omega
      · exact (hS x hx).2 h
    · obtain ⟨z,hz,hxz⟩ := (Prime.dvd_finsetProd_iff hh.prime _).mp h
      exact hout (((Nat.prime_dvd_prime_iff_eq hh (hS z (hT hz).2.2.2).1).mp hxz).symm ▸ hz)
  have pOut : p ∉ T := fun z => (hT z).2.1 rfl
  have rOut : r ∉ T := fun z => (hT z).1 rfl
  have qOut : q ∉ T := fun z => (hT z).2.2.1 rfl
  have hA : 0<A := by
    dsimp [A,u]
    exact Nat.mul_pos (Finset.prod_pos fun _ _ => by omega) (Finset.prod_pos fun _ _ => by omega)
  obtain ⟨hnq,hv,hg,_,_⟩ := recover hA hp hr (hS q hq).1 h3p h3r hk hs pres
    (free p hps pOut) (free r hrs rOut)
  have mfprime := Nat.minFac_prime (n := p*r) (by nlinarith : p*r ≠ 1)
  have mfdiv := mfprime.dvd_mul.mp (Nat.minFac_dvd (p*r))
  have mf : (p*r).minFac = min p r := by
    apply le_antisymm
    · exact le_min (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _))
        (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_left _ _))
    · rcases mfdiv with h|h
      · rw [(Nat.prime_dvd_prime_iff_eq mfprime hp).mp h]; exact min_le_left _ _
      · rw [(Nat.prime_dvd_prime_iff_eq mfprime hr).mp h]; exact min_le_right _ _
  have gap : p*r ≤ max K₁ K₂ * (p+r+1) := by
    have arg : let x := (p*r).minFac
               let y := (p*r)/x
               x ≠ y ∧ x ≠ q ∧ y ≠ q ∧ x ∉ T ∧ y ∉ T ∧ q ∉ T ∧
        p*r=x*y ∧ k*((1+p)*(1+r))=k*((1+x)*(1+y)) ∧
        let W := insert q (insert x (insert y T))
        4 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬l ∣ b) := by
      dsimp only
      rw [mf]
      rcases le_total p r with h|h
      · rw [min_eq_left h, Nat.mul_div_cancel_left _ hp.pos]
        refine ⟨hne,hpq,hrq,pOut,rOut,qOut,rfl,rfl,?_⟩
        simpa only [back] using And.intro hcard (And.intro hI hS)
      · rw [min_eq_right h, Nat.mul_div_cancel _ hr.pos]
        refine ⟨hne.symm,hrq,hpq,rOut,pOut,qOut,Nat.mul_comm _ _,?_,?_⟩
        · rw [mul_comm (1+p)]
        · rw [Finset.insert_comm r p,back]
          exact ⟨hcard,hI,hS⟩
    specialize h₁ a T
    specialize h₂ a T
    dsimp only at h₁ h₂ hnq hv hg
    change A / A.gcd B = q at hnq
    change B / A.gcd B = _ at hv
    rw [hnq,hv] at hg
    have prodQ : (q+1)/k=p*r := by rw [add_comm,hs,Nat.mul_div_cancel_left _ hk]
    have delta : (1+p)*(1+r)-p*r=p+r+1 := by
      rw [show (1+p)*(1+r)=p*r+(p+r+1) by ring]; omega
    have hs₁ := h₁ ha
    have hs₂ := h₂ ha
    dsimp only [A,B,m,u,b] at hnq hv
    simp only [hnq,hv,hg,prodQ,Nat.mul_div_cancel_left _ hk,delta] at hs₁ hs₂
    by_cases hc' : k.Coprime m
    · exact (hs₁ (hS q hq).1 hn hc' arg).trans (Nat.mul_le_mul_right _ (le_max_left K₁ K₂))
    · exact (hs₂ (hS q hq).1 hn hc' arg).trans (Nat.mul_le_mul_right _ (le_max_right K₁ K₂))
  rcases le_total p r with h|h
  · rw [min_eq_left h]
    refine Nat.le_of_mul_le_mul_right ?_ hr.pos
    calc p*r ≤ max K₁ K₂ * (p+r+1) := gap
         _ ≤ max K₁ K₂ * (3*r) := Nat.mul_le_mul_left _ (by omega)
         _ = 3*max K₁ K₂*r := by ring
  · rw [min_eq_right h]
    refine Nat.le_of_mul_le_mul_right ?_ hp.pos
    calc r*p = p*r := Nat.mul_comm _ _
         _ ≤ max K₁ K₂ * (p+r+1) := gap
         _ ≤ max K₁ K₂ * (3*p) := Nat.mul_le_mul_left _ (by omega)
         _ = 3*max K₁ K₂*p := by ring
end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2
