import OMAReductions.R_oeis_a192993_R1

namespace RacerOverlap

def SignEq (m : ℕ) (u v : ℤ) : Prop := u ≡ v [ZMOD (m:ℤ)] ∨ -u ≡ v [ZMOD (m:ℤ)]

theorem suffix {N w m : ℕ} (s : 0 < w ∧ ∃ a : ℕ, 0 < a ∧ a^2*10^(Nat.digits 10 (w^2)).length+w^2=N)
    (hm : m  ≤  (Nat.digits 10 (w^2)).length) : w^2 ≡ N [MOD 10^m] := by
  obtain ⟨_,a,_,rfl⟩ := s
  apply (Nat.modEq_iff_dvd' (by omega)).2
  rw [Nat.add_sub_cancel_right]
  exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ hm) _

theorem factors {w v m : ℕ} (hw : w < v) (h : w^2 ≡ v^2 [MOD 10^m]) :
    10^m ∣ (v-w)*(v+w) := by
  have e : (v-w)*(v+w)=v^2-w^2 := by
    have eq : v=(v-w)+w := by omega
    conv_rhs => rw [eq]
    have eb : ((v-w)+w)^2=(v-w)*((v-w)+w+w)+w^2 := by ring
    rw [eb,Nat.add_sub_cancel_right,←eq]
  rw [e]
  exact h.dvd'

theorem valuation {p m a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hd : p^m ∣ a*b) :
    ∃ i j : ℕ, m  ≤  i+j ∧ (∀ e, p^e ∣ a ↔ e ≤ i) ∧ (∀ e, p^e ∣ b ↔ e ≤ j) := by
  refine ⟨a.factorization p,b.factorization p,?_,fun _ => hp.pow_dvd_iff_le_factorization ha.ne',
    fun _ => hp.pow_dvd_iff_le_factorization hb.ne'⟩
  have h := (hp.pow_dvd_iff_le_factorization (mul_ne_zero ha.ne' hb.ne')).1 hd
  simpa only [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply] using h

theorem toSign {m u v : ℕ} (hv : u  ≤  v) (h : m ∣ v-u ∨ m ∣ v+u) : SignEq m u v := by
  rcases h with h|h
  · left
    apply Int.modEq_iff_dvd.mpr
    rw [← Nat.cast_sub hv]
    exact_mod_cast h
  · right
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast h

theorem fiveHalf {x v k : ℕ} (hv : x < v) (h : 5^(2*k+2) ∣ (v-x)*(v+x)) :
    SignEq (5^(k+1)) x v := by
  obtain ⟨i,j,he,hi,hj⟩ := valuation (by decide : Nat.Prime 5) (by omega) (by omega) h
  apply toSign hv.le
  by_cases e : k+1  ≤  i
  · exact Or.inl ((hi _).2 e)
  · exact Or.inr ((hj _).2 (by omega))

theorem fiveFull {x v k : ℕ} (hv : x < v) (hx : ¬5 ∣ x)
    (h : 5^(2*k+2) ∣ (v-x)*(v+x)) : SignEq (5^(2*k+2)) x v := by
  obtain ⟨i,j,he,hi,hj⟩ := valuation (by decide : Nat.Prime 5) (by omega) (by omega) h
  apply toSign hv.le
  by_cases e : 2*k+2  ≤  i
  · exact Or.inl ((hi _).2 e)
  · right
    apply (hj _).2
    by_contra! hj'
    have h1 : 5 ∣ v-x := by simpa using (hi 1).2 (by omega)
    have h2 : 5 ∣ v+x := by simpa using (hj 1).2 (by omega)
    omega

theorem twoFull {x v k : ℕ} (hv : x < v) (hx : ¬2 ∣ x)
    (h : 2^(2*k+2) ∣ (v-x)*(v+x)) : SignEq (2^(2*k+1)) x v := by
  obtain ⟨i,j,he,hi,hj⟩ := valuation (by decide : Nat.Prime 2) (by omega) (by omega) h
  apply toSign hv.le
  by_cases e : 2*k+1  ≤  i
  · exact Or.inl ((hi _).2 e)
  · right
    apply (hj _).2
    by_contra! hj'
    have h1 : 4 ∣ v-x := (hi 2).2 (by omega)
    have h2 : 4 ∣ v+x := (hj 2).2 (by omega)
    omega

theorem diffDvd {m u v : ℕ} (hv : u  ≤  v) (h : (u:ℤ) ≡ v [ZMOD (m:ℤ)]) : m ∣ v-u := by
  have e := h.dvd
  rw [←Nat.cast_sub hv] at e
  exact_mod_cast e

theorem sumDvd {m u v : ℕ} (h : -(u:ℤ) ≡ v [ZMOD (m:ℤ)]) : m ∣ v+u := by
  have e := h.dvd
  rw [sub_neg_eq_add] at e
  exact_mod_cast e

theorem limit {m u v z : ℕ} (hu : u<v) (hv : v ≤ z) (h : SignEq m u v) : m  ≤  2*z := by
  rcases h with h|h
  · have hd := Nat.le_of_dvd (by omega : 0 < v-u) (diffDvd hu.le h)
    omega
  · have hd := Nat.le_of_dvd (by omega : 0 < v+u) (sumDvd h)
    omega

theorem mix {m n u v : ℕ} (co : m.Coprime n) (hv : u<v)
    (h : ((u:ℤ) ≡ v [ZMOD (m:ℤ)] ∧ (u:ℤ) ≡ v [ZMOD (n:ℤ)]) ∨
      (-(u:ℤ) ≡ v [ZMOD (m:ℤ)] ∧ -(u:ℤ) ≡ v [ZMOD (n:ℤ)])) : SignEq (m*n) u v := by
  apply toSign hv.le
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (co.mul_dvd_of_dvd_of_dvd (diffDvd hv.le a) (diffDvd hv.le b))
  · exact Or.inr (co.mul_dvd_of_dvd_of_dvd (sumDvd a) (sumDvd b))

theorem negA {m u v w : ℤ} (a : u ≡ v [ZMOD m]) (b : -u ≡ w [ZMOD m]) :
    -v ≡ w [ZMOD m] := a.neg.symm.trans b

theorem negB {m u v w : ℤ} (a : -u ≡ v [ZMOD m]) (b : u ≡ w [ZMOD m]) :
    -v ≡ w [ZMOD m] := by
  have c := a.neg.symm
  simp only [neg_neg] at c
  exact c.trans b

theorem three {m n x y z : ℕ} (co : m.Coprime n) (xy : x<y) (yz : y<z)
    (ay : SignEq m x y) (by' : SignEq n x y) (az : SignEq m x z) (bz : SignEq n x z) :
    m*n  ≤  2*z := by
  have xy' := fun h => limit xy yz.le (mix co xy h)
  have xz' := fun h => limit (xy.trans yz) le_rfl (mix co (xy.trans yz) h)
  have yz' := fun h => limit yz le_rfl (mix co yz h)
  rcases ay with a|a <;> rcases by' with b|b <;> rcases az with c|c <;> rcases bz with d|d
    <;> first
    | exact xy' (.inl ⟨a,b⟩)
    | exact xy' (.inr ⟨a,b⟩)
    | exact xz' (.inl ⟨c,d⟩)
    | exact xz' (.inr ⟨c,d⟩)
    | exact yz' (.inl ⟨a.symm.trans c,b.symm.trans d⟩)
    | exact yz' (.inr ⟨negA a c,negB b d⟩)
    | exact yz' (.inr ⟨negB a c,negA b d⟩)

end RacerOverlap

theorem OMA.solution : OMA.R_oeis_a192993_R1.H1 := by
  intro N x y z sx sy sz hxy hyz hx k hk
  have hy := Nat.le_length_digits_le 10 _ _ (Nat.pow_le_pow_left hxy.le 2)
  have hz := Nat.le_length_digits_le 10 _ _ (Nat.pow_le_pow_left (hxy.trans hyz).le 2)
  have sameY := (RacerOverlap.suffix sx hk).trans (RacerOverlap.suffix sy (hk.trans hy)).symm
  have sameZ := (RacerOverlap.suffix sx hk).trans (RacerOverlap.suffix sz (hk.trans hz)).symm
  have fy := RacerOverlap.factors hxy sameY
  have fz := RacerOverlap.factors (hxy.trans hyz) sameZ
  have d2 := pow_dvd_pow_of_dvd (by decide : 2∣10) (2*k+2)
  have d5 := pow_dvd_pow_of_dvd (by decide : 5∣10) (2*k+2)
  split
  next h =>
    have odd : ¬2∣x := by omega
    exact RacerOverlap.three (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _) hxy hyz
      (RacerOverlap.twoFull hxy odd (d2.trans fy)) (RacerOverlap.fiveHalf hxy (d5.trans fy))
      (RacerOverlap.twoFull (hxy.trans hyz) odd (d2.trans fz)) (RacerOverlap.fiveHalf (hxy.trans hyz) (d5.trans fz))
  next h => exact RacerOverlap.limit hxy hyz.le (RacerOverlap.fiveFull hxy h (d5.trans fy))
