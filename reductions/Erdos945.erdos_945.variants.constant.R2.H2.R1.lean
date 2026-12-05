import OMAReductions.R_Erdos945_erdos_945_variants_constant_R2

-- Reduction Erdos945.erdos_945.variants.constant.R2.H2.R1 of step Erdos945.erdos_945.variants.constant.R2.H2
-- Credit: @git-xuan

open Finset UniqueFactorizationMonoid
namespace OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1


theorem rad_mul_le (a b : ℕ) : radical (a*b)≤radical a*radical b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero radical_ne_zero) (Nat.pos_of_ne_zero radical_ne_zero)) radical_mul_dvd

theorem rad_le {a : ℕ} (ha : 0<a) : radical a≤a := Nat.le_of_dvd ha radical_dvd_self

theorem exceptional {k p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (kp : k<p) (pq : p<q)
    (pd : p^3 ∣ t) (qd : q^3 ∣ t) (ht : 0<t) (hi : t<q^4) :
    (k^2*radical t)^2≤t := by
  obtain ⟨u,hu⟩ := (Nat.coprime_pow_primes 3 3 pp qp pq.ne).mul_dvd_of_dvd_of_dvd pd qd
  subst t
  have up : 0<u := Nat.pos_of_ne_zero fun e => ht.ne' (by rw [e,mul_zero])
  have pu : p^3*u≤q := by
    have h : (p^3*u)*q^3<q*q^3 := by
      calc
        _ = p^3*q^3*u := by ring
        _ < q^4 := hi
        _ = _ := by ring
    exact (lt_of_mul_lt_mul_right' h).le
  have factors : radical (p^3*q^3*u)≤p*q*u := by
    calc
      _ ≤ radical (p^3*q^3)*radical u := rad_mul_le _ _
      _ ≤ (radical (p^3)*radical (q^3))*radical u := by gcongr; apply rad_mul_le
      _ ≤ p*q*u := by
        rw [radical_pow _ (by decide : 3≠0),radical_pow _ (by decide : 3≠0)]
        gcongr
        · exact rad_le pp.pos
        · exact rad_le qp.pos
        · exact rad_le up
  calc
    _ ≤ (p^2*(p*q*u))^2 := by gcongr <;> omega
    _ = (p^3*u)*(p^3*q^2*u) := by ring
    _ ≤ q*(p^3*q^2*u) := by gcongr
    _ = _ := by ring

/-- The gcd-scaled abc inequality at exponent 4/3. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 0<a → 0<b →
    (a+b)^3 ≤ C*(a.gcd b)^3*(radical a*radical b*radical (a+b))^4
/-- Finite Roth's theorem at density 1/16, translated to an arbitrary interval. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n k : ℕ, K≤k → ∀ s : Finset ℕ, s ⊆ Ioc n (n+16*k) →
    k<s.card → ∃ u d : ℕ, 0<d ∧ u ∈ s ∧ u+d ∈ s ∧ u+2*d ∈ s

theorem spacing {C : ℕ} (abc : ∀ a b : ℕ, 0<a → 0<b →
    (a+b)^3 ≤ C*(a.gcd b)^3*(radical a*radical b*radical (a+b))^4)
    {u d k : ℕ} (hu : 0<u) (hd : 0<d)
    (h0 : (k^2*radical u)^2≤u) (h1 : (k^2*radical (u+d))^2≤u+d)
    (h2 : (k^2*radical (u+2*d))^2≤u+2*d) : k^24≤C*d^10 := by
  let t := u+d
  let v := u+2*d
  let R := radical u*radical v*radical t
  have eq : u*v+d^2=t^2 := by dsimp [v,t]; ring
  have uv : u*v≤t^2 := by omega
  have mid : (k^2*radical t)^2 ≤ t := h1
  have last : (k^2*radical v)^2 ≤ v := h2
  have h := abc (u*v) (d^2) (by dsimp [v]; positivity) (by positivity)
  rw [eq,radical_pow _ (by decide : 2≠0),radical_pow _ (by decide : 2≠0)] at h
  have g : (u*v).gcd (d^2) ≤ d^2 := Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right _ _)
  have terms : radical (u*v)*radical d*radical t≤d*R := by
    calc
      _ ≤ (radical u*radical v)*d*radical t := by gcongr; exact rad_mul_le _ _; exact rad_le hd
      _ = _ := by dsimp [R]; ring
  have high : t^6≤C*d^10*R^4 := by
    calc
      _ = (t^2)^3 := by ring
      _ ≤ C*(d^2)^3*(d*R)^4 := h.trans (by gcongr)
      _ = _ := by ring
  have saving : k^12*R^2 ≤ t^3 := by
    calc
      _ = (k^2*radical u)^2*(k^2*radical v)^2*(k^2*radical t)^2 := by dsimp [R]; ring
      _ ≤ u*v*t := by gcongr
      _ ≤ t^2*t := by gcongr
      _ = _ := by ring
  have both : k^24*t^6 ≤ (C*d^10)*t^6 := by
    calc
      _ ≤ k^24*(C*d^10*R^4) := by gcongr
      _ = (C*d^10)*(k^12*R^2)^2 := by ring
      _ ≤ (C*d^10)*(t^3)^2 := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right both (by dsimp [t]; positivity)


theorem main : H1 → H2 → OMA.R_Erdos945_erdos_945_variants_constant_R2.H2 := by
  classical
  rintro ⟨C,abc⟩ ⟨K,roth⟩
  let A := C*16^10+K+2
  refine ⟨A,?_⟩
  intro m n k low cap
  have hk : 0<k := lt_of_lt_of_le (by positivity) low
  have hm : 1≤ m := by
    by_contra! neg
    have e : m=0 := by omega
    rw [e,pow_zero] at cap
    omega
  have size : A<k := (show A<2^A from Nat.lt_two_pow_self).trans_le
    ((Nat.pow_le_pow_left (by omega : 2≤ m+1) A).trans low)
  have capA : C*16^10+K≤A := Nat.le_add_right _ _
  have kK : K≤k := (Nat.le_add_left K _).trans (capA.trans size.le)
  have kC : C*16^10<k := ((Nat.le_add_right _ _).trans capA).trans_lt size
  let s := ((Ioc n (n+16*k)).filter (fun t => ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ k<p ∧ p<q ∧ p^3 ∣ t ∧ q^3 ∣ t ∧ k*(p*q)^3<t ∧ t<q^4))
  change s.card≤k
  by_contra! many
  obtain ⟨u,d,hd,hu,ht,hv⟩ := roth n k kK s (filter_subset _ _) many
  have key {x : ℕ} (h : x ∈ s) : (k^2*radical x)^2≤x := by
    obtain ⟨p,q,pp,qp,kp,pq,pd,qd,_,hi⟩ := (mem_filter.mp h).2
    have pos := (mem_Ioc.mp (mem_filter.mp h).1).1
    exact exceptional pp qp kp pq pd qd (by omega) hi
  have small := spacing abc (by have := (mem_Ioc.mp (mem_filter.mp hu).1).1; omega : 0<u) hd
    (key hu) (key ht) (key hv)
  have dmax : d≤16*k := by
    have L := (mem_Ioc.mp (mem_filter.mp hu).1).1
    have R := (mem_Ioc.mp (mem_filter.mp hv).1).2
    omega
  have v : k*k^10≤(C*16^10)*k^10 := by
    calc
      _ ≤ k^14*k^10 := by gcongr; exact Nat.le_self_pow (by decide) k
      _ = k^24 := by ring
      _ ≤ C*d^10 := small
      _ ≤ C*(16*k)^10 := by gcongr
      _ = _ := by ring
  exact (Nat.not_le.mpr kC) (Nat.le_of_mul_le_mul_right v (by positivity))
end OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1
