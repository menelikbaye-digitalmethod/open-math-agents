import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1

/-!
# Two-block carry tests for Erdős 396

A middle block close to its upper endpoint supplies the required carries. Three short
coefficients rule out all carries. Both tests specialize to the two sides of a square.
-/

-- Reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R1.H2.R4 of step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R1.H2
-- Credit: @e-zl

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R4

open Finset

/-- A short negative middle block supplies the entire required multiplicity.
Three short nonnegative coefficients forbid even one carry. -/
def H1 : Prop :=
  ∀ p e n : ℕ, 2 ≤ p → 1 ≤ e →
    ((2*(p^e-(n/p^e)%(p^e)) ≤ p) → e ≤ (((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j))).card) ∧
    ((2*(n%p^e)<p ∧ 2*((n/p^e)%(p^e))<p ∧ 2*(n/p^e/p^e)<p) → (((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j))).card = 0)

lemma lower_places {p e n d w u : ℕ} (hp : 2≤p) (he : 1≤e)
    (hd : 1≤d) (hsmall : 2*d≤p) (hw : w<p^e)
    (repr : n+d*p^e=u*p^(2*e)+w) :
    e ≤ (((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j))).card := by
  have pp : 0<p := by omega
  have P0 : 0<p^e := pow_pos pp _
  have sub : Ioc e (2*e) ⊆ ((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j)) := by
    intro j mem
    obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
    have dp : 2*(d*p^e) ≤ p^j := by
      calc 2*(d*p^e) = (2*d)*p^e := by ring
           _ ≤ p*p^e := Nat.mul_le_mul_right _ hsmall
           _ = p^(e+1) := by rw [pow_succ]; ring
           _ ≤ p^j := Nat.pow_le_pow_right pp lo
    have dw : w < d*p^e := lt_of_lt_of_le hw (by nlinarith [Nat.mul_le_mul_right (p^e) hd])
    let r := p^j-d*p^e+w
    have hr : r < p^j := by dsimp [r]; omega
    have hrplus : r+d*p^e = p^j+w := by dsimp [r]; omega
    have hu : p^j ∣ u*p^(2*e) := dvd_mul_of_dvd_right (pow_dvd_pow _ hi) u
    have eq : n ≡ r [MOD p^j] := by
      apply Nat.ModEq.add_right_cancel' (d*p^e)
      rw [repr,hrplus]
      exact ((Nat.modEq_zero_iff_dvd.mpr hu).add_right w).trans
        (((Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p^j))).add_right w).symm)
    have residue : n%p^j = r := Eq.trans eq (Nat.mod_eq_of_lt hr)
    have carry : p^j ≤ 2*(n%p^j) := by rw [residue]; dsimp [r]; omega
    have jbound : j≤Nat.log p (2*n) := Nat.le_log_of_pow_le (by omega)
      (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,carry⟩
  have := card_le_card sub
  rw [Nat.card_Ioc] at this
  omega

private lemma no_places {p e n u v w : ℕ} (hp : 2≤p) (he : 1≤e)
    (hu : 2*u<p) (hv : 2*v<p) (hw : 2*w<p)
    (repr : n=u*p^(2*e)+v*p^e+w) : (((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j))).card=0 := by
  have pp : 0<p := by omega
  have P0 : 0<p^e := pow_pos pp _
  have pP : p ≤ p^e := by simpa using Nat.pow_le_pow_right pp he
  have short : 2*(v*p^e+w) < p^(e+1) := by
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_right (p^e) (show 2*v+1≤p by omega),hw,pP]
  have mid : p^(e+1) ≤ p^(2*e) := Nat.pow_le_pow_right pp (by omega)
  have large : 2*n < p^(2*e+1) := by
    rw [repr,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (p^(2*e)) (show 2*u+1 ≤ p by omega),short,mid]
  rw [Finset.card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro j mem
  obtain ⟨bounds,carry⟩ := mem_filter.mp mem
  obtain ⟨jpos,_⟩ := mem_Ico.mp bounds
  by_cases h : j ≤ e
  · have dv : p^j ∣ u*p^(2*e)+v*p^e := dvd_add
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) u)
        (dvd_mul_of_dvd_right (pow_dvd_pow _ h) v)
    have pw : p ≤ p^j := by simpa using Nat.pow_le_pow_right pp jpos
    have eq : n%p^j = w := by
      rw [repr,Nat.add_mod,(Nat.mod_eq_zero_of_dvd dv),zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases h' : j ≤ 2*e
  · have dv : p^j ∣ u*p^(2*e) := dvd_mul_of_dvd_right (pow_dvd_pow _ h') u
    have le : p^(e+1) ≤ p^j := Nat.pow_le_pow_right pp (by omega)
    have eq : n%p^j=v*p^e+w := by
      rw [repr,Nat.add_assoc,Nat.add_mod,(Nat.mod_eq_zero_of_dvd dv),zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    omega
  have le : p^(2*e+1) ≤ p^j := Nat.pow_le_pow_right pp (by omega)
  have := Nat.mod_le n (p^j)
  omega

theorem block_tests : H1 := by
  intro p e n hp he
  let q := p^e
  let u := n/q/q
  let v := (n/q)%q
  let w := n%q
  have Q : 0<q := pow_pos (by omega) _
  have vq : v<q := Nat.mod_lt _ Q
  have wq : w<q := Nat.mod_lt _ Q
  have rep₁ : q*(n/q)+w=n := Nat.div_add_mod n q
  have rep₂ : q*u+v=n/q := Nat.div_add_mod (n/q) q
  have qr : p^(2*e)=q*q := by rw [two_mul,pow_add]
  have rep : n=u*p^(2*e)+v*q+w := by
    rw [qr,← rep₁,← rep₂]; ring
  constructor
  · intro h
    change 2*(q-v)≤p at h
    apply lower_places hp he (show 1≤q-v by omega) h wq (u := u+1)
    change n+(q-v)*q=(u+1)*p^(2*e)+w
    rw [rep,qr,Nat.sub_mul]
    have vd := Nat.mul_le_mul_right q vq.le
    have a : (u+1)*(q*q) = u*(q*q)+q*q := by ring
    omega
  · intro h
    obtain ⟨hw,hv,hu⟩ := h
    exact no_places hp he hu hv hw rep

/-- On opposite sides of a multiple of p^e, the middle square coefficient
changes sign. On the negative side its borrowed block supplies e carries.
On the positive side all three coefficients can be too small to carry. -/
theorem square_sides {p e b c x : ℕ} (hp : 2≤p) (he : 1≤e) (hb : 0<b) (hc : 0<c)
    (low : 2*(b^2-1)<p) :
    (x+b=c*p^e → 4*b*c≤p → e≤(((Ico 1 (Nat.log p (2*(x^2-1))+1)).filter fun j => p^j ≤ 2*((x^2-1)%p^j))).card) ∧
    (x=c*p^e+b → 4*b*c<p → 2*c^2<p → (((Ico 1 (Nat.log p (2*(x^2-1))+1)).filter fun j => p^j ≤ 2*((x^2-1)%p^j))).card=0) := by
  have pp : 0<p := by omega
  have pQ : p≤p^e := by simpa using Nat.pow_le_pow_right pp he
  have bpos : 0<b^2 := pow_pos hb _
  have pow2 : p^(2*e)=p^e*p^e := by rw [two_mul,pow_add]
  constructor
  · intro eq bound
    have xb : 0<x := by
      have h := Nat.mul_le_mul_right (p^e) (show 1≤c by omega)
      have bb : b≤b*c := Nat.le_mul_of_pos_right b hc
      nlinarith
    have xpos : 0<x^2 := pow_pos xb _
    apply lower_places hp he (d := 2*b*c) (u := c^2) (w := b^2-1) (Nat.succ_le_of_lt (by positivity : 0<2*b*c))
      (by nlinarith) (by omega)
    have sqr : (x+b)^2=(c*p^e)^2 := congrArg (·^2) eq
    have lin : b*(x+b)=b*(c*p^e) := congrArg (b*·) eq
    rw [pow2]
    have poly : x^2+2*b*c*p^e = c^2*(p^e*p^e)+b^2 := by
      nlinarith only [sqr,lin]
    omega
  · intro eq mid high
    have xpos : 0<x^2 := pow_pos (by omega) _
    apply no_places hp he high (v := 2*b*c) (by nlinarith) low
    have poly : x^2 = c^2*p^(2*e)+2*b*c*p^e+b^2 := by rw [eq,pow2]; ring
    omega

/-- For each prime it suffices to test the last admissible exponent. A short
positive expansion rejects the endpoint, while a near-upper middle block
accepts the prime. Only the other cases need a full carry count. -/
def H2 : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∃ B A s T U : ℕ, k + 1 ≤ B ∧ k + 2 ≤ A ∧
    (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ B)) ∧
    (∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ A) ∧
    A * T < (U + 1) ^ (s + 2) ∧
    ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B ^ s / B + (U - B)) < G.card ∧
      ∀ u ∈ G, let n := A * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → p ≤ n →
          ∀ e ∈ Icc 1 (s+1), n % p^e ≤ k →
            (e=s+1 ∨ k<n%p^(e+1)) →
            ¬ (2*(n%p^e)<p ∧ 2*((n/p^e)%(p^e))<p ∧ 2*(n/p^e/p^e)<p) ∧ (¬ (2*(p^e-(n/p^e)%(p^e)) ≤ p) → e ≤ (((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j))).card)

/-- The admissible exponents form an initial segment because the residue is
monotone in the exponent. Thus a boundary tested by H2 is unique. -/
theorem last_unique {p n k s e f : ℕ} (he : e ∈ Icc 1 (s+1)) (hf : f ∈ Icc 1 (s+1))
    (re : n%p^e ≤ k) (rf : n%p^f ≤ k)
    (be : e=s+1 ∨ k<n%p^(e+1)) (bf : f=s+1 ∨ k<n%p^(f+1)) : e=f := by
  have mono {a b : ℕ} (h : a≤b) : n%p^a ≤ n%p^b := by
    rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p h)]
    exact Nat.mod_le _ _
  obtain ⟨_,es⟩ := mem_Icc.mp he
  obtain ⟨_,fs⟩ := mem_Icc.mp hf
  by_cases lt : e<f
  · have := mono (show e+1≤f by omega)
    omega
  by_cases gt : f<e
  · have := mono (show f+1≤e by omega)
    omega
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H2 := by
  intro tests core k hk
  classical
  obtain ⟨B,A,s,T,U,hB,hA,hs,hkA,hT,G,hG,budget,check⟩ := core k hk
  refine ⟨B,A,s,T,U,hB,hA,hs,hkA,hT,G,hG,budget,?_⟩
  intro u hu n p hp hBp hpn e he hres
  let E := (Icc 1 (s+1)).filter (fun j => n%p^j ≤ k)
  have ee : e ∈ E := mem_filter.mpr ⟨he,hres⟩
  have ne : E.Nonempty := ⟨e,ee⟩
  let m := E.max' ne
  obtain ⟨hm,sm⟩ := mem_filter.mp (E.max'_mem ne)
  have mx : m=s+1 ∨ k<n%p^(m+1) := by
    by_contra! h
    have mem : m+1 ∈ E := mem_filter.mpr ⟨mem_Icc.mpr (by
      obtain ⟨l,r⟩ := mem_Icc.mp hm
      change 1 ≤ m at l
      change m ≤ s+1 at r
      omega),h.2⟩
    have bad : m+1 ≤ m := E.le_max' _ mem
    omega
  have result := check u hu p hp hBp hpn m hm sm mx
  apply (E.le_max' _ ee).trans
  by_cases known : (2*(p^m-(n/p^m)%(p^m)) ≤ p)
  · exact (tests p m n hp.two_le (mem_Icc.mp hm).1).1 known
  · exact result.2 known

/-- Completeness of both shortcuts on every tested prime power. -/
theorem test_equivalence {p e n : ℕ} (hp : 2≤p) (he : 1≤e) :
    e ≤ (((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j))).card ↔
      ¬ (2*(n%p^e)<p ∧ 2*((n/p^e)%(p^e))<p ∧ 2*(n/p^e/p^e)<p) ∧ (¬ (2*(p^e-(n/p^e)%(p^e)) ≤ p) → e ≤ (((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j))).card) := by
  obtain ⟨yes,no⟩ := block_tests p e n hp he
  constructor
  · intro ok
    exact ⟨fun h => by have := no h; omega,fun _ => ok⟩
  · rintro ⟨_,h⟩
    by_cases h' : (2*(p^e-(n/p^e)%(p^e)) ≤ p)
    · exact yes h'
    · exact h h'

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R4
