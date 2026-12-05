import OMAStatements.S_oeis_a081352
import Mathlib
namespace FractionOrder

open OMA.S_oeis_a081352

private lemma clear_den {A b C d k l D : ℕ} (hb : 0<b) (hd : 0<d) (hD : 0<D) :
    (A:ℚ)/b + (k:ℚ)/D < (C:ℚ)/d + (l:ℚ)/D ↔
    D*(A*d)+k*b*d < D*(C*b)+l*b*d := by
  have cb : (0:ℚ)<b := by exact_mod_cast hb
  have cd : (0:ℚ)<d := by exact_mod_cast hd
  have cD : (0:ℚ)<D := by exact_mod_cast hD
  have hpositive : (0:ℚ)< (b:ℚ)*d*D := by positivity
  have h1 : ((A:ℚ)/b+(k:ℚ)/D)*((b:ℚ)*d*D)= ((D*(A*d)+k*b*d:ℕ):ℚ) := by
    push_cast
    field_simp

  have h2 : ((C:ℚ)/d+(l:ℚ)/D)*((b:ℚ)*d*D)= ((D*(C*b)+l*b*d:ℕ):ℚ) := by
    push_cast
    field_simp

  rw [← mul_lt_mul_iff_left₀ hpositive, h1, h2]
  exact_mod_cast Iff.rfl

private lemma reduced (a b : ℕ) (ha : 0<a) (hab : a<b) :
    ∃ k A B : ℕ, 0<k ∧ 0<A ∧ A<B ∧ a=k*A ∧ b=k*B ∧ a.gcd b=k := by
  let k := a.gcd b
  obtain ⟨A,hA⟩ := Nat.gcd_dvd_left a b
  obtain ⟨B,hB⟩ := Nat.gcd_dvd_right a b
  have hk : 0<k := Nat.gcd_pos_of_pos_left b ha
  refine ⟨k,A,B,hk,?_,?_,hA,hB,rfl⟩
  · by_contra! h
    have : A=0 := by omega
    simp [this] at hA
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=k)
    rwa [←hA,←hB]

private lemma scaled {a b A B k D : ℕ} (hk : 0<k) (ha : a=k*A) (hb : b=k*B)
    (hg : a.gcd b=k) : f a b D = (A:ℚ)/B+(k:ℚ)/D := by
  unfold f
  rw [hg,ha,hb]
  push_cast
  rw [mul_div_mul_left _ _ (by positivity : (k:ℚ)≠0)]

private lemma bound {n b d k det : ℕ} (hn : 4≤n) (hb : 2≤b) (hk : 0<k)
    (hkb : k*b≤n) (hnd : d≤n) (hp : 0<det)
    (heven : b=2 → d=n → n%2=0 → 2≤det) :
    (k-1)*b*d ≤ (threshold n-1)*det := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hn
  have hsub : (k-1)*b+b = k*b := by
    rw [←Nat.succ_mul, show (k-1).succ=k by omega]
  have hbase : n*(n-3) ≤ threshold n-1 := by
    unfold threshold
    split
    · subst n
      rw [show 4+s-2=s+2 by omega,show 4+s-1=s+3 by omega,show 4+s-3=s+1 by omega]
      simp only [Nat.add_sub_cancel]
      nlinarith
    · omega
  have hdet : threshold n-1 ≤ (threshold n-1)*det := Nat.le_mul_of_pos_right _ hp
  by_cases h3 : 3≤b
  · have hsmall : (k-1)*b ≤ n-3 := by omega
    calc
      _ ≤ (n-3)*n := Nat.mul_le_mul hsmall hnd
      _ = n*(n-3) := Nat.mul_comm _ _
      _ ≤ _ := hbase.trans hdet
  have hb2 : b=2 := by omega
  subst b
  by_cases hE : n%2=0
  · have hT : threshold n-1 = (n-2)*(n-1) := by simp [threshold,hE]
    have hsmall : (k-1)*2 ≤ n-2 := by omega
    by_cases hdeq : d=n
    · subst d
      have hd2 := heven rfl rfl hE
      have hm : n≤(n-1)*2 := by omega
      calc
        _ ≤ (n-2)*n := Nat.mul_le_mul_right n hsmall
        _ ≤ (n-2)*((n-1)*2) := Nat.mul_le_mul_left _ hm
        _ = (threshold n-1)*2 := by rw [hT,Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ hd2
    · exact (Nat.mul_le_mul hsmall (by omega : d≤n-1)).trans (hT ▸ hdet)
  · have hsmall : (k-1)*2 ≤ n-3 := by omega
    calc
      _ ≤ (n-3)*n := Nat.mul_le_mul hsmall hnd
      _ = n*(n-3) := Nat.mul_comm _ _
      _ ≤ _ := hbase.trans hdet

private lemma strict {a b c d n D : ℕ} (ha : 0<a) (hab : a<b) (hb : b≤n)
    (hc : 0<c) (hcd : c<d) (hd : d≤n) (hn : 4≤n) (hD : 0<D)
    (hgood : threshold n ≤ D) (h : a*d<c*b) : f a b D < f c d D := by
  obtain ⟨k,A,B,hk,hA,hAB,ha',hb',hg⟩ := reduced a b ha hab
  obtain ⟨l,C,E,hl,hC,hCE,hc',hd',hh⟩ := reduced c d hc hcd
  have hkb : k*B≤n := hb' ▸ hb
  have hEd : E≤d := hd' ▸ Nat.le_mul_of_pos_left E hl
  have hcross : A*E<C*B := by
    rw [ha',hb',hc',hd'] at h
    have h₁ : k*A*(l*E)=(k*l)*(A*E) := by ring
    have h₂ : l*C*(k*B)=(k*l)*(C*B) := by ring
    rw [h₁,h₂] at h
    exact Nat.lt_of_mul_lt_mul_left h
  let det := C*B-A*E
  have hdet : 0<det := Nat.sub_pos_of_lt hcross
  have hde : A*E+det=C*B := Nat.add_sub_of_le hcross.le
  have hE : 2≤B := by omega
  have hbound := bound (n:=n) (b:=B) (d:=E) (k:=k) hn hE hk hkb (hEd.trans hd) hdet (by
    rintro rfl rfl hpar
    have ha1 : A=1 := by omega
    subst A
    dsimp [det] at *
    simp only [one_mul] at *
    omega)
  have htpos : 0<threshold n := by unfold threshold; split <;> omega
  have htop : threshold n-1<D := by omega
  have hlt := lt_of_le_of_lt hbound (Nat.mul_lt_mul_of_pos_right htop hdet)
  rw [scaled hk ha' hb' hg,scaled hl hc' hd' hh,clear_den (by omega) (by omega) hD]
  have hkprod : k*B*E = (k-1)*B*E+B*E := by
    have hel : k-1+1=k := Nat.sub_one_add_one_eq_of_pos hk
    calc _ = ((k-1+1)*B)*E := by rw [hel]
         _ = _ := by ring
  have hle : B*E≤l*B*E := by
    simpa [Nat.mul_assoc] using Nat.le_mul_of_pos_left (B*E) hl
  rw [←hde,Nat.mul_add,hkprod]
  omega

private lemma tie {a b c d D : ℕ} (ha : 0<a) (hb : 0<b) (hd : 0<d) (hD : 0<D)
    (he : a*d=c*b) (hh : a<c) : f a b D < f c d D := by
  have hmul : a * c.gcd d = c * a.gcd b := by
    calc _ = Nat.gcd (a*c) (a*d) := (Nat.gcd_mul_left a c d).symm
         _ = Nat.gcd (c*a) (c*b) := by rw [he,Nat.mul_comm a c]
         _ = _ := Nat.gcd_mul_left c a b
  have hg : a.gcd b < c.gcd d := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left a h
    have h₂ := Nat.mul_lt_mul_of_pos_right hh (Nat.gcd_pos_of_pos_left b ha)
    omega
  have heq : (a:ℚ)/b=(c:ℚ)/d := (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast he)
  unfold f
  rw [heq]
  have hhg : ((a.gcd b : ℕ) : ℚ) < (c.gcd d : ℚ) := by exact_mod_cast hg
  exact add_lt_add_right (div_lt_div_of_pos_right hhg (by positivity : (0:ℚ)<D)) _

private lemma forward {n D : ℕ} (hn : 4≤n) (hD : 0<D) (hgood : threshold n ≤ D)
    {a b c d : ℕ} (ha : 0<a) (hab : a<b) (hb : b≤n)
    (hc : 0<c) (hcd : c<d) (hd : d≤n) (h : before a b c d) : f a b D < f c d D := by
  rcases h with h | ⟨he,hh⟩
  · exact strict ha hab hb hc hcd hd hn hD hgood h
  · exact tie ha (by omega) (by omega) hD he hh

private lemma sufficient {n D : ℕ} (hn : 4≤n) (hD : 0<D) (hgood : threshold n ≤ D) :
    preserves n D := by
  intro a b c d ha hab hb hc hcd hd
  refine ⟨forward hn hD hgood ha hab hb hc hcd hd,?_⟩
  intro h
  by_contra! hnot
  by_cases rev : before c d a b
  · exact (not_lt_of_gt h) (forward hn hD hgood hc hcd hd ha hab hb rev)
  · unfold before at hnot rev
    push Not at hnot rev
    have he : a*d=c*b := by omega
    have heac : a=c := by omega
    subst c
    have hed : d=b := Nat.eq_of_mul_eq_mul_left ha he
    subst d
    exact lt_irrefl _ h

private lemma adjacent_coprime (t : ℕ) : (t+1).gcd (2*t+1)=1 := by
  let g := (t+1).gcd (2*t+1)
  have h1 : g ∣ t+1 := Nat.gcd_dvd_left _ _
  have h2 : g ∣ 2*t+1 := Nat.gcd_dvd_right _ _
  have hv : g ∣ 2*(t+1) := dvd_mul_of_dvd_right h1 _
  have h := Nat.dvd_sub hv h2
  rw [show 2*(t+1)-(2*t+1)=1 by omega] at h
  exact Nat.eq_one_of_dvd_one h

private lemma witness {n D k t : ℕ} (hD : 0<D) (hk : 0<k) (ht : 0<t)
    (hf : 2*k ≤ n) (hg : 2*t+1 ≤ n) (hp : preserves n D) :
    k*2*(2*t+1) < D+2*(2*t+1) := by
  have hbefore : before k (2*k) (t+1) (2*t+1) := Or.inl (by nlinarith)
  have hlt := (hp k (2*k) (t+1) (2*t+1) hk (by omega) hf (by omega) (by omega) hg).mp hbefore
  have g₁ : k.gcd (2*k)=k := Nat.gcd_eq_left (dvd_mul_left _ _)
  rw [scaled (A:=1) (B:=2) hk (by simp) (Nat.mul_comm _ _) g₁,
    scaled (k:=1) (A:=t+1) (B:=2*t+1) (by decide) (by simp) (by simp) (adjacent_coprime t),
    clear_den (by decide) (by omega) hD] at hlt
  nlinarith only [hlt]

private lemma necessary {n D : ℕ} (hn : 4≤n) (hD : 0<D) (hp : preserves n D) :
    threshold n ≤ D := by
  let u := (n-4)/2
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have h : n=2*u+4 := by dsimp [u]; omega
    have hw := witness (k:=u+2) (t:=u+1) hD (by omega) (by omega) (by omega) (by omega) hp
    rw [threshold,if_pos he,show n-2=2*u+2 by omega,show n-1=2*u+3 by omega]
    nlinarith only [hw]
  · have h : n=2*u+5 := by dsimp [u]; omega
    have hw := witness (k:=u+2) (t:=u+2) hD (by omega) (by omega) (by omega) (by omega) hp
    rw [threshold,if_neg (by omega),show n-3=2*u+2 by omega,h]
    nlinarith only [hw]

private lemma offset {n : ℕ} (hn : 4≤n) : (threshold n : ℤ)=
    ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3) := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have he' : Odd (n-3) := Nat.odd_iff.mpr (by omega)
    rw [he'.neg_one_pow, threshold, if_pos he]
    push_cast [Nat.cast_sub (by omega : 2≤n),Nat.cast_sub (by omega : 1≤n),
      Nat.cast_sub (by omega : 3≤n)]
    ring
  · have ho' : Even (n-3) := Nat.even_iff.mpr (by omega)
    rw [ho'.neg_one_pow,threshold,if_neg (by omega)]
    push_cast [Nat.cast_sub (by omega : 3≤n)]
    ring

theorem result : type_of% @OMA.S_oeis_a081352.main := by
  intro n hn
  have iffGood (D : ℕ) (hD : 0<D) : preserves n D ↔ threshold n ≤ D :=
    ⟨necessary hn hD,sufficient hn hD⟩
  have ht : 0<threshold n := by unfold threshold; split <;> omega
  exact ⟨iffGood, ⟨⟨ht, (iffGood _ ht).mpr le_rfl⟩, fun D hD => (iffGood _ hD.1).mp hD.2⟩,
    offset hn⟩

end FractionOrder

theorem OMA.solution : type_of% @OMA.S_oeis_a081352.main := FractionOrder.result
