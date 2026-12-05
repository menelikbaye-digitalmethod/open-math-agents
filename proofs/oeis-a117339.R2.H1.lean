import OMAReductions.R_oeis_a117339_R2

/-! The table is an integer certificate. In a state (a,b) its two
weights A,B give the height max(Aa,Bb). For a prime addition the
next residue is the sum modulo six, equal to 1 or 5. When the largest
prime factor is at least eleven, the new entry is at most (a+b)/11
and its residue is the sum or its negative. The checked inequalities
below make the weighted height strictly decrease in all these cases. -/
namespace SmoothReturn
open OMA.S_oeis_a117339

private def weight (i j : Fin 6) : ℕ × ℕ :=
  ([(2143,3751), (776,177), (2143,3751), (2143,3751), (2143,3751), (776,177), (226,908), (173,142), (140,742), (116,896), (140,742), (173,232), (2143,3751), (616,117), (2143,3751), (653,1039), (2143,3751), (616,396), (2143,3751), (868,375), (774,937), (2143,3751), (774,937), (868,375), (2143,3751), (616,396), (2143,3751), (653,1039), (2143,3751), (616,117), (226,908), (173,232), (140,742), (116,896), (140,742), (173,142)] : List (ℕ×ℕ))[6*i.val+j.val]!

private def res (a : ℕ) : Fin 6 := ⟨a%6,by omega⟩

private def score (a b : ℕ) : ℕ :=
  let w := weight (res a) (res b)
  max (w.1*a) (w.2*b)

private lemma limits : ∀ i j : Fin 6,
    let w := weight i j
    0<w.1 ∧ 0<w.2 ∧ w.1≤3751 ∧ w.2≤3751 := by decide

private def fits (v w : ℕ×ℕ) (d : ℕ) : Prop :=
  w.1<v.2 ∧ w.2*(v.1+v.2)<d*v.1*v.2

private instance (v w : ℕ×ℕ) (d : ℕ) : Decidable (fits v w d) := by unfold fits; infer_instance

private lemma table : ∀ i j t : Fin 6,
    (((i.val+j.val)%6=t.val ∧ (t.val=1 ∨ t.val=5)) → fits (weight i j) (weight j t) 1) ∧
    (((i.val+j.val)%6=t.val ∨ (i.val+j.val+t.val)%6=0) → fits (weight i j) (weight j t) 11) := by
  decide

private lemma box {v w : ℕ×ℕ} {a b c d : ℕ} (ha : 0<a) (hb : 0<b)
    (hv : 0<v.1) (hw : 0<v.2) (hfit : fits v w d) (hc : d*c ≤ a+b) :
    max (w.1*b) (w.2*c) < max (v.1*a) (v.2*b) := by
  let m := max (v.1*a) (v.2*b)
  have h₁ : v.1*a≤ m := le_max_left _ _
  have h₂ : v.2*b≤ m := le_max_right _ _
  have mp : 0< m := lt_of_lt_of_le (Nat.mul_pos hv ha) h₁
  apply max_lt
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hfit.1 hb) h₂
  · have big : d*(v.1*v.2)*(w.2*c) < d*(v.1*v.2)*m := calc
      _ = w.2*(v.1*v.2)*(d*c) := by ring
      _ ≤ w.2*(v.1*v.2)*(a+b) := Nat.mul_le_mul_left _ hc
      _ = w.2*(v.2*(v.1*a)+v.1*(v.2*b)) := by ring
      _ ≤ w.2*(v.2*m+v.1*m) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂))
      _ = (w.2*(v.1+v.2))*m := by ring
      _ < (d*v.1*v.2)*m := Nat.mul_lt_mul_of_pos_right hfit.2 mp
      _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left big

private lemma primeRes (p : ℕ) (hp : p.Prime) (h : 7<p) : p%6=1 ∨ p%6=5 := by
  have nd2 : ¬2∣p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h'|h' <;> omega
  have nd3 : ¬3∣p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h'|h' <;> omega
  omega

private lemma descent {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (rough : ∃ p ∈ (a+b).primeFactorsList, 7<p) :
    0<reduceSum (a+b) ∧ score b (reduceSum (a+b)) < score a b := by
  obtain ⟨p,hp,big⟩ := rough
  let n := a+b
  have hn : 7<n := lt_of_lt_of_le big (Nat.le_of_dvd (by dsimp [n]; omega) (Nat.dvd_of_mem_primeFactorsList hp))
  let i := res a
  let j := res b
  have v := limits i j
  have sumres : (i.val+j.val)%6=n%6 := (Nat.add_mod a b 6).symm
  by_cases prime : n.Prime
  · have eq : reduceSum (a+b)=n := if_pos prime
    rw [eq]
    refine ⟨by omega,?_⟩
    apply box ha hb v.1 v.2.1 ((table i j (res n)).1 ⟨sumres,primeRes n prime hn⟩)
    simp [n]
  · have ne := (Nat.primeFactorsList_ne_nil n).mpr (by omega)
    let q := n.primeFactorsList.getLast ne
    have mem : q ∈ n.primeFactorsList := List.getLast_mem ne
    have pq := Nat.prime_of_mem_primeFactorsList mem
    have hle : p≤q := (List.isChain_iff_pairwise.mp (Nat.isChain_primeFactorsList n)).rel_getLast hp
    have qr := primeRes q pq (by omega)
    have qmin : 11≤q := by omega
    let c := n/q
    have hd := Nat.dvd_of_mem_primeFactorsList mem
    have hc : 0<c := Nat.div_pos (Nat.le_of_dvd (by omega) hd) pq.pos
    have exactProd : c*q=n := Nat.div_mul_cancel hd
    have lastD (l : List ℕ) (h : l≠[]) : l.getLastD 1=l.getLast h := by cases l <;> first | contradiction | rfl
    have eq : reduceSum (a+b)=c := by
      change (if n.Prime then n else n/n.primeFactorsList.getLastD 1) = n/n.primeFactorsList.getLast ne
      rw [if_neg prime,lastD _ ne]
    rw [eq]
    refine ⟨hc,?_⟩
    have rem : (c%6*(q%6))%6=n%6 := by rw [← Nat.mul_mod,exactProd]
    have edge : (i.val+j.val)%6=(res c).val ∨ (i.val+j.val+(res c).val)%6=0 := by
      change (i.val+j.val)%6=c%6 ∨ (i.val+j.val+c%6)%6=0
      rcases qr with h|h <;> rw [h] at rem <;> omega
    apply box ha hb v.1 v.2.1 ((table i j (res c)).2 edge)
    calc
      11*c = c*11 := Nat.mul_comm _ _
      _ ≤ c*q := Nat.mul_le_mul_left c qmin
      _ = a+b := exactProd

private lemma reach (m a b : ℕ) (eq : score a b=m) (ha : 0<a) (hb : 0<b) :
    ∃ i : ℕ, i≤ m ∧ 0<term a b i ∧ 0<term a b (i+1) ∧
      ∀ p ∈ (term a b i+term a b (i+1)).primeFactorsList, p≤7 := by
  induction m using Nat.strong_induction_on generalizing a b with
  | h m ih =>
    by_cases h : ∀ p ∈ (a+b).primeFactorsList, p≤7
    · exact ⟨0,by omega,ha,hb,h⟩
    push Not at h
    obtain ⟨hc,lt⟩ := descent ha hb h
    rw [eq] at lt
    obtain ⟨i,hi,hx,hy,hs⟩ := ih _ lt b _ rfl hb hc
    refine ⟨1+i,by omega,?_⟩
    have lift (t : ℕ) : term b (reduceSum (a+b)) t=term a b (1+t) := OMA.R_oeis_a117339_R2.shift a b 1 t
    simpa only [lift,Nat.add_assoc] using And.intro hx (And.intro hy hs)
end SmoothReturn

theorem OMA.solution : OMA.R_oeis_a117339_R2.H1 := by
  intro a b ha hb
  obtain ⟨i,hi,rest⟩ := SmoothReturn.reach _ a b rfl ha hb
  refine ⟨i,hi.trans ?_,rest⟩
  have L := SmoothReturn.limits (SmoothReturn.res a) (SmoothReturn.res b)
  exact max_le (Nat.mul_le_mul L.2.2.1 (le_max_left a b)) (Nat.mul_le_mul L.2.2.2 (le_max_right a b))
