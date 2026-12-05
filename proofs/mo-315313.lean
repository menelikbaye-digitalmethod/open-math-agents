import OMAStatements.S_mo_315313

/- Non-injectivity of the rational function in MathOverflow 315313. -/

namespace MO315313Proof
open OMA.S_mo_315313

-- Translate centered offsets back to positive natural coordinates.
def shift (p : ℕ) (a : ℤ) : ℕ := ((p : ℤ) + a).toNat

lemma shift_cast (p : ℕ) (a : ℤ) (h : -(p : ℤ) < a) :
    ((shift p a : ℕ) : ℤ) = (p : ℤ) + a :=
  Int.toNat_of_nonneg (by omega)

lemma shift_coprime (p : ℕ) (hp : p.Prime) (a : ℤ)
    (hl : -(p : ℤ) < a) (hu : a < (p : ℤ)) (ha : a ≠ 0) :
    Nat.Coprime (shift p a) p := by
  have hcast := shift_cast p a hl
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rintro ⟨k, hk⟩
  have hpos : 0 < shift p a := by omega
  have hlt : shift p a < 2 * p := by omega
  have hkn : k = 1 := by
    have hkpos : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hk
      omega
    by_contra h
    have hk2 : 2 ≤ k := by omega
    have := Nat.mul_le_mul_left p hk2
    omega
  simp [hkn] at hk
  omega

lemma shift_admissible (p : ℕ) (hp : p.Prime) (a b c : ℤ)
    (hl : -(p : ℤ) < a) (hab : a < b) (hbc : b < c) (hu : c < (p : ℤ))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hs : a + b + c = 0) :
    Admissible p (shift p a, shift p b, shift p c) := by
  have ca := shift_cast p a hl
  have cb := shift_cast p b (by omega)
  have cc := shift_cast p c (by omega)
  change 0 < shift p a ∧ shift p a < shift p b ∧ shift p b < shift p c ∧
    shift p c < 2*p ∧ Nat.Coprime (shift p a) p ∧ Nat.Coprime (shift p b) p ∧
    Nat.Coprime (shift p c) p ∧ shift p a + shift p b + shift p c = 3*p
  exact ⟨by omega, by omega, by omega, by omega,
    shift_coprime p hp a hl (by omega) ha,
    shift_coprime p hp b (by omega) (by omega) hb,
    shift_coprime p hp c (by omega) hu hc, by omega⟩

lemma f_shifted (p : ℕ) (a b c : ℤ)
    (ha : -(p : ℤ) < a) (hb : -(p : ℤ) < b) (hc : -(p : ℤ) < c)
    (hs : a + b + c = 0) :
    f p (shift p a, shift p b, shift p c) =
      ((p : ℚ)^2 + a*b + a*c + b*c) /
      ((p : ℚ) * ((p : ℚ)^2 + a*b + a*c + b*c) + a*b*c) := by
  have hcast (x : ℤ) (hx : -(p : ℤ) < x) :
      (shift p x : ℚ) = (p : ℚ) + x := by
    exact_mod_cast shift_cast p x hx
  have hs' : (a : ℚ) + b + c = 0 := by exact_mod_cast hs
  unfold f
  dsimp only
  rw [hcast a ha, hcast b hb, hcast c hc]
  congr 1
  · linear_combination 2 * (p : ℚ) * hs'
  · linear_combination (p : ℚ)^2 * hs'

lemma not_isSquare_of_between (n m : ℕ) (hl : m*m < n) (hu : n < (m+1)*(m+1)) :
    ¬ IsSquare (n : ℤ) := by
  rw [Int.isSquare_natCast_iff]
  rintro ⟨k, hk⟩
  by_cases h : k ≤ m
  · have := Nat.mul_le_mul h h
    omega
  · have hk' : m+1 ≤ k := by omega
    have := Nat.mul_le_mul hk' hk'
    omega

lemma square_nonzero_norm (D x y : ℤ) (h : ¬ IsSquare D) (hy : y ≠ 0) :
    x^2 - D*y^2 ≠ 0 := by
  intro he
  apply h
  apply Rat.isSquare_intCast_iff.mp
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have he' : (x : ℚ)^2 - D*(y : ℚ)^2 = 0 := by exact_mod_cast he
  refine ⟨(x : ℚ)/y, ?_⟩
  field_simp
  nlinarith

-- Find a divisible norm by pigeonholing a rectangle in the field of residues.
lemma small_norm (D p : ℕ) (hD : 0 < D) (hD' : D ≤ 6) (hp : 0 < p)
    (hns : ¬ IsSquare (D : ℤ)) (r : ZMod p) (hr : r^2 = (D : ZMod p)) :
    ∃ x y : ℤ, x^2 - (D : ℤ)*y^2 = p ∨ x^2 - (D : ℤ)*y^2 = -(p : ℤ) ∨
      x^2 - (D : ℤ)*y^2 = 2*(p : ℤ) ∨ x^2 - (D : ℤ)*y^2 = -2*(p : ℤ) := by
  let : NeZero p := ⟨hp.ne'⟩
  let A := (3*p-1).sqrt + 1
  let B := ((3*p-1)/D).sqrt + 1
  have hA : 3*p ≤ A^2 := by
    have h : 3*p-1 < A^2 := Nat.lt_succ_sqrt' (3*p-1)
    omega
  have hB : 3*p ≤ D*B^2 := by
    have : (3*p-1)/D < B^2 := Nat.lt_succ_sqrt' _
    have h := (Nat.div_lt_iff_lt_mul hD).mp this
    rw [Nat.mul_comm (B^2) D] at h
    omega
  have hcard : p < A*B := by
    by_contra! h
    have h1 := Nat.mul_le_mul hA hB
    have h2 := Nat.mul_le_mul h h
    have h3 := Nat.mul_le_mul_left D h2
    have h4 := Nat.mul_le_mul_right (p*p) hD'
    have h5 : 0 < p*p := Nat.mul_pos hp hp
    have h6 : 9*(p*p) ≤ 6*(p*p) := calc
      _ = (3*p)*(3*p) := by ring
      _ ≤ _ := h1
      _ = D*((A*B)*(A*B)) := by ring
      _ ≤ _ := h3
      _ ≤ _ := h4
    omega
  let g : Fin A × Fin B → ZMod p := fun ij => (ij.1.val : ZMod p) - r*(ij.2.val : ZMod p)
  have hni : ¬ Function.Injective g := Fintype.not_injective_of_card_lt g (by simpa using hcard)
  classical
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨⟨i,j⟩,⟨i',j'⟩,he,hne⟩ := hni
  let x : ℤ := (i.val : ℤ) - i'.val
  let y : ℤ := (j.val : ℤ) - j'.val
  have he' : (x : ZMod p) = r*(y : ZMod p) := by
    change (i.val : ZMod p)-r*(j.val : ZMod p) = (i'.val : ZMod p)-r*(j'.val : ZMod p) at he
    dsimp [x,y]
    push_cast
    linear_combination he
  let N : ℤ := x^2 - (D : ℤ)*y^2
  have hn : (N : ZMod p) = 0 := by
    dsimp [N]
    push_cast
    rw [he', mul_pow, hr]
    ring
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp hn
  have sl (a b lim : ℕ) (ha : a < lim.sqrt+1) (hb : b < lim.sqrt+1) :
      ((a : ℤ)-b)^2 ≤ lim := by
    have hsa : a ≤ lim.sqrt := by omega
    have hsb : b ≤ lim.sqrt := by omega
    have hh : (lim.sqrt : ℤ)^2 ≤ lim := by exact_mod_cast Nat.sqrt_le' lim
    have hpos : (0 : ℤ) ≤ lim.sqrt := by positivity
    have hleft : 0 ≤ (lim.sqrt : ℤ) + ((a : ℤ)-b) := by omega
    have hright : 0 ≤ (lim.sqrt : ℤ) - ((a : ℤ)-b) := by omega
    nlinarith only [hh, mul_nonneg hleft hright]
  have hx : x^2 ≤ (3*p-1 : ℕ) := sl i.val i'.val _ i.isLt i'.isLt
  have hy : y^2 ≤ ((3*p-1)/D : ℕ) := sl j.val j'.val _ j.isLt j'.isLt
  have hy' : (D : ℤ)*y^2 ≤ (3*p-1 : ℕ) := by
    have hh : (D : ℤ)*(((3*p-1)/D : ℕ) : ℤ) ≤ ((3*p-1 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_le (3*p-1) D)
    exact le_trans (mul_le_mul_of_nonneg_left hy (by positivity)) hh
  have habs : -(3*(p : ℤ)) < N ∧ N < 3*(p : ℤ) := by
    dsimp [N]
    have hh : 0 ≤ (D : ℤ)*y^2 := by positivity
    have hx0 := sq_nonneg x
    omega
  have hneN : N ≠ 0 := by
    by_cases hy0 : y = 0
    · have hx0 : x ≠ 0 := by
        intro hx0
        apply hne
        apply Prod.ext
        · change i = i'
          apply Fin.ext
          change (↑i.val : ℤ) - ↑i'.val = 0 at hx0
          omega
        · change j = j'
          apply Fin.ext
          change (↑j.val : ℤ) - ↑j'.val = 0 at hy0
          omega
      simpa [N, hy0] using pow_ne_zero 2 hx0
    · exact square_nonzero_norm _ _ _ hns hy0
  have hpk : 0 < (p : ℤ) := by exact_mod_cast hp
  have hk0 : k ≠ 0 := by
    intro h
    apply hneN
    simp [hk,h]
  have hklt : k < 3 := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left hh hpk.le
    linarith [habs.2]
  have hkgt : -3 < k := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left hh hpk.le
    linarith [habs.1]
  refine ⟨x,y,?_⟩
  change N = _ ∨ N = _ ∨ N = _ ∨ N = _
  interval_cases k
  · exact Or.inr (Or.inr (Or.inr (by linarith only [hk])))
  · exact Or.inr (Or.inl (by linarith only [hk]))
  · exact False.elim (hneN (by simpa using hk))
  · exact Or.inl (by linarith only [hk])
  · exact Or.inr (Or.inr (Or.inl (by linarith only [hk])))

-- Compare the original function using the centered numerator and product.
def numerator (p a b c : ℤ) : ℤ := p^2+a*b+a*c+b*c

def rawValue (p a b c : ℤ) : ℚ :=
  (numerator p a b c : ℚ) / ((p*numerator p a b c+a*b*c : ℤ) : ℚ)

def valid (p a b c : ℤ) : Prop :=
  (-p<a ∧ a<p) ∧ (-p<b ∧ b<p) ∧ (-p<c ∧ c<p) ∧
    a≠0 ∧ b≠0 ∧ c≠0 ∧ a≠b ∧ a≠c ∧ b≠c ∧ a+b+c=0

lemma rawValue_swapLeft (p a b c : ℤ) : rawValue p a b c = rawValue p b a c := by
  unfold rawValue numerator
  congr 2 <;> ring

lemma rawValue_swapRight (p a b c : ℤ) : rawValue p a b c = rawValue p a c b := by
  unfold rawValue numerator
  congr 2 <;> ring

lemma rawValue_shift (p : ℕ) (a b c : ℤ)
    (ha : -(p : ℤ) < a) (hb : -(p : ℤ) < b) (hc : -(p : ℤ) < c)
    (hs : a+b+c=0) : f p (shift p a, shift p b, shift p c) = rawValue p a b c := by
  rw [f_shifted p a b c ha hb hc hs]
  unfold rawValue numerator
  push_cast
  rfl

lemma realize (p : ℕ) (hp : p.Prime) (a b c : ℤ) (h : valid p a b c) :
    ∃ t, Admissible p t ∧ f p t = rawValue p a b c ∧
      ∀ m, (m = t.1 ∨ m = t.2.1 ∨ m = t.2.2) ↔
        (m = shift p a ∨ m = shift p b ∨ m = shift p c) := by
  rcases h with ⟨⟨la,ua⟩,⟨lb,ub⟩,⟨lc,uc⟩,na,nb,nc,ab,ac,bc,hs⟩
  have ordered (x y z : ℤ) (hlo : -(p : ℤ) < x) (hxy : x<y) (hyz : y<z)
      (hhi : z < (p : ℤ)) (hx : x≠0) (hy : y≠0) (hz : z≠0) (hs' : x+y+z=0)
      (hval : rawValue p x y z = rawValue p a b c)
      (hm : ∀ m, (m=shift p x ∨ m=shift p y ∨ m=shift p z) ↔
        (m=shift p a ∨ m=shift p b ∨ m=shift p c)) :
      ∃ t, Admissible p t ∧ f p t=rawValue p a b c ∧
        ∀ m, (m=t.1 ∨ m=t.2.1 ∨ m=t.2.2) ↔
          (m=shift p a ∨ m=shift p b ∨ m=shift p c) := by
    exact ⟨(shift p x, shift p y, shift p z),
      shift_admissible p hp x y z hlo hxy hyz hhi hx hy hz hs',
      (rawValue_shift p x y z hlo (by omega) (by omega) hs').trans hval, hm⟩
  rcases lt_or_gt_of_ne ab with hab|hba
  · rcases lt_or_gt_of_ne bc with hbc|hcb
    · exact ordered a b c la hab hbc uc na nb nc hs rfl (by tauto)
    · rcases lt_or_gt_of_ne ac with hac|hca
      · exact ordered a c b la hac hcb ub na nc nb (by omega)
          (rawValue_swapRight p a c b) (by tauto)
      · exact ordered c a b lc hca hab ub nc na nb (by omega)
          ((rawValue_swapLeft p c a b).trans (rawValue_swapRight p a c b)) (by tauto)
  · rcases lt_or_gt_of_ne ac with hac|hca
    · exact ordered b a c lb hba hac uc nb na nc (by omega)
        (rawValue_swapLeft p b a c) (by tauto)
    · rcases lt_or_gt_of_ne bc with hbc|hcb
      · exact ordered b c a lb hbc hca ua nb nc na (by omega)
          ((rawValue_swapRight p b c a).trans (rawValue_swapLeft p b a c)) (by tauto)
      · exact ordered c b a lc hcb hba ua nc nb na (by omega)
          ((rawValue_swapLeft p c b a).trans
            ((rawValue_swapRight p b c a).trans (rawValue_swapLeft p b a c))) (by tauto)

lemma raw_den_pos (p a b c : ℤ) (h : valid p a b c) :
    0 < p*numerator p a b c + a*b*c := by
  rcases h with ⟨⟨la,_⟩,⟨lb,_⟩,⟨lc,_⟩,_,_,_,_,_,_,hs⟩
  have he : p*numerator p a b c + a*b*c = (p+a)*(p+b)*(p+c) := by
    unfold numerator
    linear_combination -p^2*hs
  rw [he]
  exact mul_pos (mul_pos (by omega) (by omega)) (by omega)

lemma rawCollision (p : ℕ) (hp : p.Prime) (a b c d e g : ℤ)
    (hs : valid p a b c) (ht : valid p d e g)
    (hd : a≠d) (he : a≠e) (hg : a≠g)
    (hm : a*b*c * numerator p d e g = d*e*g * numerator p a b c) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨s,hsa,hsf,hsm⟩ := realize p hp a b c hs
  obtain ⟨t,hta,htf,htm⟩ := realize p hp d e g ht
  refine ⟨s,t,hsa,hta,?_,?_⟩
  · intro hst
    have hh := (hsm (shift p a)).mpr (Or.inl rfl)
    rw [hst] at hh
    have inj (x : ℤ) (hx : -(p : ℤ)<x) (h : shift p a=shift p x) : a=x := by
      have h₁ := shift_cast p a hs.1.1
      have h₂ := shift_cast p x hx
      rw [h] at h₁
      omega
    rcases (htm (shift p a)).mp hh with h|h|h
    · exact hd (inj d ht.1.1 h)
    · exact he (inj e ht.2.1.1 h)
    · exact hg (inj g ht.2.2.1.1 h)
  · rw [hsf,htf]
    unfold rawValue
    have hsd : ((p*numerator p a b c+a*b*c : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (raw_den_pos p a b c hs).ne'
    have htd : ((p*numerator p d e g+d*e*g : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (raw_den_pos p d e g ht).ne'
    rw [div_eq_div_iff hsd htd]
    push_cast
    have hh : (a : ℚ)*b*c * (numerator p d e g : ℚ) =
        (d : ℚ)*e*g * (numerator p a b c : ℚ) := by exact_mod_cast hm
    linear_combination -hh

lemma valid_scale {p n a b c : ℤ} (hn : 0<n) (h : valid (n*p) (n*a) (n*b) (n*c)) :
    valid p a b c := by
  rcases h with ⟨⟨la,ua⟩,⟨lb,ub⟩,⟨lc,uc⟩,na,nb,nc,ab,ac,bc,hs⟩
  rw [← mul_neg] at la lb lc
  refine ⟨⟨(mul_lt_mul_iff_of_pos_left hn).mp la,(mul_lt_mul_iff_of_pos_left hn).mp ua⟩,
    ⟨(mul_lt_mul_iff_of_pos_left hn).mp lb,(mul_lt_mul_iff_of_pos_left hn).mp ub⟩,
    ⟨(mul_lt_mul_iff_of_pos_left hn).mp lc,(mul_lt_mul_iff_of_pos_left hn).mp uc⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    exact na (mul_zero _)
  · rintro rfl
    exact nb (mul_zero _)
  · rintro rfl
    exact nc (mul_zero _)
  · rintro rfl
    exact ab rfl
  · rintro rfl
    exact ac rfl
  · rintro rfl
    exact bc rfl
  · apply mul_left_cancel₀ hn.ne'
    simpa only [mul_add, mul_zero] using hs

lemma scaledCollision (p : ℕ) (hp : p.Prime) (n A B C D E G : ℤ) (hn : 0<n)
    (hs : valid (n*p) A B C) (ht : valid (n*p) D E G)
    (ha : n∣A) (hb : n∣B) (hc : n∣C) (hd : n∣D) (he : n∣E) (hg : n∣G)
    (hAD : A≠D) (hAE : A≠E) (hAG : A≠G)
    (hm : A*B*C * numerator (n*p) D E G = D*E*G * numerator (n*p) A B C) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨e,rfl⟩ := he
  obtain ⟨g,rfl⟩ := hg
  refine rawCollision p hp a b c d e g (valid_scale hn hs) (valid_scale hn ht) ?_ ?_ ?_ ?_
  · rintro rfl
    exact hAD rfl
  · rintro rfl
    exact hAE rfl
  · rintro rfl
    exact hAG rfl
  · apply mul_left_cancel₀ (pow_ne_zero 5 hn.ne')
    calc
      _ = n*a*(n*b)*(n*c) * numerator (n*p) (n*d) (n*e) (n*g) := by unfold numerator; ring
      _ = _ := hm
      _ = _ := by unfold numerator; ring

def quad (a b c x y : ℤ) : ℤ := a*x^2+b*x*y+c*y^2

lemma quad_mod (a b c x y n : ℤ) :
    quad a b c x y % n = quad a b c (x%n) (y%n) % n := by
  have hx := (Int.mod_modEq x n).symm
  have hy := (Int.mod_modEq y n).symm
  exact (((hx.pow 2).mul_left a).add ((hx.mul_left b).mul hy)).add ((hy.pow 2).mul_left c)

lemma quad_dvd (a b c x y n r s : ℤ) (hx : x%n=r) (hy : y%n=s)
    (h : n∣quad a b c r s) : n∣quad a b c x y := by
  rw [Int.dvd_iff_emod_eq_zero, quad_mod, hx, hy]
  exact Int.emod_eq_zero_of_dvd h

-- Each nonzero resultant for a coordinate or coordinate difference divides this constant.
def resultantModulus : ℕ := 2^12 * 3^10 * 5^5 * 7^3 * 17 * 19 * 23 * 71

lemma prime_avoids_resultant (p : ℕ) (hp : p.Prime) (h : 11<p)
    (h17 : p≠17) (h19 : p≠19) (h23 : p≠23) (h71 : p≠71) : ¬ p∣resultantModulus := by
  have small (q k : ℕ) (hq : 0<q) (hql : q≤11) : ¬ p∣q^k := by
    intro hd
    have := Nat.le_of_dvd hq (hp.dvd_of_dvd_pow hd)
    omega
  have big (q : ℕ) (hq : q.Prime) (hne : p≠q) : ¬ p∣q := by
    rwa [Nat.prime_dvd_prime_iff_eq hp hq]
  simp only [resultantModulus, hp.dvd_mul, small 2 12 (by norm_num) (by norm_num),
    small 3 10 (by norm_num) (by norm_num), small 5 5 (by norm_num) (by norm_num),
    small 7 3 (by norm_num) (by norm_num), big 17 (by norm_num) h17, big 19 (by norm_num) h19,
    big 23 (by norm_num) h23, big 71 (by norm_num) h71, or_self, not_false_eq_true]

lemma norm_y_not_dvd (p : ℕ) (hp : p.Prime) (D x y s : ℤ) (hs : s=1 ∨ s=-1)
    (hn : x^2-D*y^2=s*(p : ℤ)) : ¬ (p : ℤ)∣y := by
  let : Fact p.Prime := ⟨hp⟩
  intro hy
  have hzc := congrArg (fun z : ℤ => (z : ZMod p)) hn
  have hyz := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr hy
  push_cast at hzc
  simp [hyz] at hzc
  have hxd := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hzc
  obtain ⟨X,hX⟩ := hxd
  obtain ⟨Y,hY⟩ := hy
  have hd : (p : ℤ)^2 ∣ (p : ℤ) := by
    refine ⟨s*(X^2-D*Y^2), ?_⟩
    rw [hX,hY] at hn
    rcases hs with rfl|rfl <;> nlinarith only [hn]
  have hh : p^2 ∣ p := by exact_mod_cast hd
  have hp2 := hp.two_le
  have h := Nat.le_of_dvd hp.pos hh
  nlinarith only [h, hp2, Nat.mul_le_mul_left p hp2]

-- A vanishing quadratic at the norm representation forces its resultant to vanish modulo p.
lemma quad_ne (p : ℕ) (hp : p.Prime) (D x y a b c : ℤ)
    (hxy : (p : ℤ)∣x^2-D*y^2) (hy : ¬ (p : ℤ)∣y)
    (havoid : ¬ p∣resultantModulus)
    (hc : ((D*a+c)^2 - D*b^2).natAbs ∣ resultantModulus) : quad a b c x y ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro habc
  have hY : (y : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
  have he : (x : ZMod p)^2 - (D : ZMod p)*(y : ZMod p)^2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2-D*y^2) p).mpr hxy
  have hq : (a : ZMod p)*(x : ZMod p)^2 + (b : ZMod p)*x*y + (c : ZMod p)*(y : ZMod p)^2 = 0 := by
    unfold quad at habc
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) habc
  have h : (b : ZMod p)*x + ((D : ZMod p)*a+c)*y = 0 := by
    apply mul_left_cancel₀ hY
    linear_combination hq - (a : ZMod p)*he
  have hR : (((D : ZMod p)*a+c)^2 - (D : ZMod p)*(b : ZMod p)^2) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hY)
    linear_combination (((D : ZMod p)*a+c)*y-(b : ZMod p)*x)*h + (b : ZMod p)^2*he
  have hd : (p : ℤ) ∣ (D*a+c)^2 - D*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    exact_mod_cast hR
  exact havoid (dvd_trans (Int.natCast_dvd.mp hd) hc)

def safeCoeffs (D a b c : ℤ) : Prop :=
  ((D*a+c)^2-D*b^2).natAbs ∣ resultantModulus ∨ (a≠0 ∧ b=0 ∧ c=-(D*a))

lemma safe_quad_ne (p : ℕ) (hp : p.Prime) (D x y s : ℤ)
    (hs : s=1 ∨ s=-1) (hn : x^2-D*y^2=s*(p : ℤ)) (havoid : ¬p∣resultantModulus) :
    ∀ a b c, safeCoeffs D a b c → quad a b c x y ≠ 0 := by
  intro a b c hc
  rcases hc with hc|⟨ha,rfl,rfl⟩
  · exact quad_ne p hp D x y a b c ⟨s,by simpa [mul_comm] using hn⟩
      (norm_y_not_dvd p hp D x y s hs hn) havoid hc
  · have he : quad a 0 (-(D*a)) x y = a*(s*(p : ℤ)) := by
      unfold quad
      linear_combination a*hn
    rw [he]
    have hsn : s≠0 := by rcases hs with rfl|rfl <;> norm_num
    have hpn : (p : ℤ)≠0 := by exact_mod_cast hp.ne_zero
    exact mul_ne_zero ha (mul_ne_zero hsn hpn)

lemma quad_diff_ne (x y a b c d e g : ℤ)
    (h : quad (a-d) (b-e) (c-g) x y ≠ 0) : quad a b c x y ≠ quad d e g x y := by
  intro he
  apply h
  unfold quad at he ⊢
  linear_combination he

lemma doubled_parity (D p x y : ℤ) (h : x^2-D*y^2=2*p) : x%2=(D%2)*(y%2) := by
  have hm := quad_mod 1 0 (-D) x y 2
  have hl : quad 1 0 (-D) x y = 2*p := by unfold quad; linarith only [h]
  rw [hl] at hm
  have hd : D % 2 = 0 ∨ D % 2 = 1 := by omega
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hd with hd|hd <;> rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    simp only [hx,hy,hd] <;>
    (simp only [quad,hx,hy] at hm; norm_num at hm <;> omega)

-- Divide a doubled norm by an integral factor of norm minus two.
lemma halve_norm (D p : ℤ) (hD : D=2 ∨ D=3 ∨ D=6) (x y : ℤ)
    (h : x^2-D*y^2=2*p) : ∃ a b : ℤ, a^2-D*b^2=-p := by
  have hm := doubled_parity D p x y h
  rcases hD with rfl|rfl|rfl
  · norm_num at hm
    obtain ⟨k,hk⟩ := hm
    refine ⟨y,k,?_⟩
    rw [hk] at h
    nlinarith only [h]
  · norm_num at hm
    have ht : (x-y)%2=0 := by omega
    obtain ⟨k,hk⟩ := Int.dvd_iff_emod_eq_zero.mpr ht
    have hx : x=y+2*k := by omega
    refine ⟨y-k,k,?_⟩
    rw [hx] at h
    nlinarith only [h]
  · norm_num at hm
    obtain ⟨k,hk⟩ := hm
    refine ⟨3*y-2*k,k-y,?_⟩
    rw [hk] at h
    nlinarith only [h]

lemma norm_seed (D p : ℕ) (hp : p.Prime) (hD : D=2 ∨ D=3 ∨ D=6)
    (hsq : IsSquare (D : ZMod p)) :
    ∃ x y : ℤ, x^2-(D : ℤ)*y^2=(p : ℤ) ∨ x^2-(D : ℤ)*y^2=-(p : ℤ) := by
  have hDn : 0<D := by omega
  have hDle : D≤6 := by omega
  have hn : ¬ IsSquare (D : ℤ) := by
    rcases hD with rfl|rfl|rfl
    · exact not_isSquare_of_between 2 1 (by norm_num) (by norm_num)
    · exact not_isSquare_of_between 3 1 (by norm_num) (by norm_num)
    · exact not_isSquare_of_between 6 2 (by norm_num) (by norm_num)
  have hD' : (D : ℤ)=2 ∨ (D : ℤ)=3 ∨ (D : ℤ)=6 := by omega
  obtain ⟨r,hr⟩ := hsq
  have hr' : r^2=(D : ZMod p) := by simpa [pow_two] using hr.symm
  obtain ⟨x,y,h|h|h|h⟩ := small_norm D p hDn hDle hp.pos hn r hr'
  · exact ⟨x,y,Or.inl h⟩
  · exact ⟨x,y,Or.inr h⟩
  · obtain ⟨a,b,hh⟩ := halve_norm D p hD' x y h
    exact ⟨a,b,Or.inr hh⟩
  · obtain ⟨a,b,hh⟩ := halve_norm D (-(p : ℤ)) hD' x y (by linarith only [h])
    exact ⟨a,b,Or.inl (by simpa using hh)⟩

lemma norm_axes (D p : ℕ) (hp : p.Prime) (hD : 2≤D) (hDp : D<p)
    (s x y : ℤ) (hs : s=1 ∨ s=-1) (hn : x^2-(D : ℤ)*y^2=s*(p : ℤ)) :
    x≠0 ∧ y≠0 := by
  have ha : (x^2-(D : ℤ)*y^2).natAbs=p := by rw [hn]; rcases hs with rfl|rfl <;> simp
  constructor
  · intro h
    have he : D*(y.natAbs)^2=p := by simpa [h,Int.natAbs_mul,Int.natAbs_pow] using ha
    have hd : D∣p := ⟨y.natAbs^2,he.symm⟩
    exact (Nat.ne_of_lt hDp) ((Nat.dvd_prime_two_le hp hD).mp hd)
  · intro h
    have he : x.natAbs^2=p := by simpa [h,Int.natAbs_pow] using ha
    have hd : x.natAbs∣p := ⟨x.natAbs,by simpa [pow_two] using he.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hd with e|e
    · rw [e] at he
      have := hp.two_le
      norm_num at he
      omega
    · rw [e] at he
      have := Nat.mul_le_mul_left p hp.two_le
      simp only [pow_two] at he
      omega

-- Minimize the positive second coordinate so a norm-preserving step gives interval bounds.
lemma min_norm (D p : ℕ) (hp : p.Prime) (hD : 2≤D) (hDp : D<p)
    (s : ℤ) (hs : s=1 ∨ s=-1)
    (hex : ∃ x y : ℤ, x^2-(D : ℤ)*y^2=s*(p : ℤ)) :
    ∃ x y : ℤ, 0<x ∧ 0<y ∧ x^2-(D : ℤ)*y^2=s*(p : ℤ) ∧
      ∀ a b : ℤ, a^2-(D : ℤ)*b^2=s*(p : ℤ) → y≤|b| := by
  classical
  let P (n : ℕ) := 0<n ∧ ∃ x : ℤ, 0<x ∧ x^2-(D : ℤ)*(n : ℤ)^2=s*(p : ℤ)
  have qualify (a b : ℤ) (h : a^2-(D : ℤ)*b^2=s*(p : ℤ)) : P b.natAbs := by
    have hne := norm_axes D p hp hD hDp s a b hs h
    refine ⟨Int.natAbs_pos.mpr hne.2,|a|,abs_pos.mpr hne.1,?_⟩
    simpa only [Int.natCast_natAbs,sq_abs] using h
  have hP : ∃ n, P n := by
    obtain ⟨x,y,h⟩ := hex
    exact ⟨y.natAbs,qualify x y h⟩
  obtain ⟨hy,x,hx,hn⟩ := Nat.find_spec hP
  refine ⟨x,Nat.find hP,hx,by exact_mod_cast hy,hn,?_⟩
  intro a b hab
  have h := Nat.find_min' hP (qualify a b hab)
  simpa only [Int.natCast_natAbs] using (show ((Nat.find hP : ℕ) : ℤ) ≤ (b.natAbs : ℤ) by exact_mod_cast h)

lemma norm_descent_bound (D x y s p u v : ℤ) (hn : x^2-D*y^2=s*p)
    (hmin : ∀ a b : ℤ, a^2-D*b^2=s*p → y≤|b|) (huv : u^2-D*v^2=1) :
    ¬ (-y < u*y-v*x ∧ u*y-v*x<y) := by
  intro hshort
  have h : (u*x-D*v*y)^2-D*(u*y-v*x)^2=s*p := calc
    _ = (u^2-D*v^2)*(x^2-D*y^2) := by ring
    _ = _ := by rw [huv, hn, one_mul]
  exact (not_lt_of_ge (hmin _ _ h)) (abs_lt.mpr hshort)

lemma norm_mod_three (D p s x y : ℤ) (hD : D=3 ∨ D=6) (hp : p%3≠0)
    (hs : s=1 ∨ s=-1) (hn : x^2-D*y^2=s*p) : x%3≠0 ∧ (s*p)%3=1 := by
  have hm := quad_mod 1 0 (-D) x y 3
  have hl : quad 1 0 (-D) x y = s*p := by unfold quad; linarith only [hn]
  rw [hl] at hm
  have hrl : 0≤x%3 := by omega
  have hru : x%3<3 := by omega
  have htl : 0≤y%3 := by omega
  have htu : y%3<3 := by omega
  generalize hx : x%3=r at hm hrl hru ⊢
  generalize hy : y%3=t at hm htl htu
  rcases hD with rfl|rfl <;> interval_cases r <;> interval_cases t <;>
    norm_num [quad] at hm ⊢ <;> rcases hs with rfl|rfl <;> omega

lemma norm_six_parity (x y : ℤ) (h : (x^2-6*y^2)%4=3) : x%2=1 ∧ y%2=1 := by
  have hm := quad_mod 1 0 (-6) x y 4
  have hl : quad 1 0 (-6) x y = x^2-6*y^2 := by unfold quad; ring
  rw [hl,h] at hm
  have hrl : 0≤x%4 := by omega
  have hru : x%4<4 := by omega
  have htl : 0≤y%4 := by omega
  have htu : y%4<4 := by omega
  generalize hx : x%4=r at hm hrl hru
  generalize hy : y%4=t at hm htl htu
  interval_cases r <;> interval_cases t <;> norm_num [quad] at hm <;> omega

-- Collision templates for D = 2, selected by the residues modulo three.
lemma twoOpp (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<y) (hv : 0<x-2*y)
    (hpX : (p : ℤ) = 1*(x^2-2*y^2))
    (r s : ℤ) (hx : x%3=r) (hy : y%3=s)
    (hdiv : 3 ∣ quad 0 0 6 r s ∧
      3 ∣ quad 3 (-12) 12 r s ∧
      3 ∣ quad (-3) 12 (-18) r s ∧
      3 ∣ quad 1 (-4) 6 r s ∧
      3 ∣ quad 0 6 (-12) r s ∧
      3 ∣ quad (-1) (-2) 6 r s) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-2*y^2=1*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 2 x y 1 (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad 0 0 6 x y
  let b := quad 3 (-12) 12 x y
  let c := quad (-3) 12 (-18) x y
  let d := quad 1 (-4) 6 x y
  let e := quad 0 6 (-12) x y
  let g := quad (-1) (-2) 6 x y
  rcases hdiv with ⟨haD,hbD,hcD,hdD,heD,hgD⟩
  have bounds :
      (-(3*(p : ℤ)) < a ∧ a < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < b ∧ b < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < c ∧ c < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < d ∧ d < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < e ∧ e < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < g ∧ g < 3*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (3 : ℤ)∣a := quad_dvd 0 0 6 x y 3 r s hx hy haD
  have bInt : (3 : ℤ)∣b := quad_dvd 3 (-12) 12 x y 3 r s hx hy hbD
  have cInt : (3 : ℤ)∣c := quad_dvd (-3) 12 (-18) x y 3 r s hx hy hcD
  have dInt : (3 : ℤ)∣d := quad_dvd 1 (-4) 6 x y 3 r s hx hy hdD
  have eInt : (3 : ℤ)∣e := quad_dvd 0 6 (-12) x y 3 r s hx hy heD
  have gInt : (3 : ℤ)∣g := quad_dvd (-1) (-2) 6 x y 3 r s hx hy hgD
  have aNe0 : a ≠ 0 := hne 0 0 6 (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 3 (-12) 12 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne (-3) 12 (-18) (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne 1 (-4) 6 (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 0 6 (-12) (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne (-1) (-2) 6 (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y 0 0 6 3 (-12) 12 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y 0 0 6 (-3) 12 (-18) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 3 (-12) 12 (-3) 12 (-18) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y 1 (-4) 6 0 6 (-12) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y 1 (-4) 6 (-1) (-2) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 0 6 (-12) (-1) (-2) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y 0 0 6 1 (-4) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y 0 0 6 0 6 (-12) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y 0 0 6 (-1) (-2) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 3 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

lemma twoPlus (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<y) (hv : 0<x-2*y)
    (hpX : (p : ℤ) = 1*(x^2-2*y^2))
    (r s : ℤ) (hx : x%3=r) (hy : y%3=s)
    (hdiv : 3 ∣ quad 3 (-12) 12 r s ∧
      3 ∣ quad (-3) 15 (-12) r s ∧
      3 ∣ quad 0 (-3) 0 r s ∧
      3 ∣ quad 0 (-1) 4 r s ∧
      3 ∣ quad 3 (-4) (-4) r s ∧
      3 ∣ quad (-3) 5 0 r s) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-2*y^2=1*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 2 x y 1 (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad 3 (-12) 12 x y
  let b := quad (-3) 15 (-12) x y
  let c := quad 0 (-3) 0 x y
  let d := quad 0 (-1) 4 x y
  let e := quad 3 (-4) (-4) x y
  let g := quad (-3) 5 0 x y
  rcases hdiv with ⟨haD,hbD,hcD,hdD,heD,hgD⟩
  have bounds :
      (-(3*(p : ℤ)) < a ∧ a < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < b ∧ b < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < c ∧ c < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < d ∧ d < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < e ∧ e < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < g ∧ g < 3*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (3 : ℤ)∣a := quad_dvd 3 (-12) 12 x y 3 r s hx hy haD
  have bInt : (3 : ℤ)∣b := quad_dvd (-3) 15 (-12) x y 3 r s hx hy hbD
  have cInt : (3 : ℤ)∣c := quad_dvd 0 (-3) 0 x y 3 r s hx hy hcD
  have dInt : (3 : ℤ)∣d := quad_dvd 0 (-1) 4 x y 3 r s hx hy hdD
  have eInt : (3 : ℤ)∣e := quad_dvd 3 (-4) (-4) x y 3 r s hx hy heD
  have gInt : (3 : ℤ)∣g := quad_dvd (-3) 5 0 x y 3 r s hx hy hgD
  have aNe0 : a ≠ 0 := hne 3 (-12) 12 (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne (-3) 15 (-12) (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne 0 (-3) 0 (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne 0 (-1) 4 (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 3 (-4) (-4) (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne (-3) 5 0 (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y 3 (-12) 12 (-3) 15 (-12) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y 3 (-12) 12 0 (-3) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y (-3) 15 (-12) 0 (-3) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y 0 (-1) 4 3 (-4) (-4) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y 0 (-1) 4 (-3) 5 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 3 (-4) (-4) (-3) 5 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y 3 (-12) 12 0 (-1) 4 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y 3 (-12) 12 3 (-4) (-4) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y 3 (-12) 12 (-3) 5 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 3 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

lemma twoMinus (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<y) (hv : 0<x-2*y)
    (hpX : (p : ℤ) = 1*(x^2-2*y^2))
    (r s : ℤ) (hx : x%3=r) (hy : y%3=s)
    (hdiv : 3 ∣ quad 0 0 6 r s ∧
      3 ∣ quad 3 (-9) 0 r s ∧
      3 ∣ quad (-3) 9 (-6) r s ∧
      3 ∣ quad 1 (-5) 6 r s ∧
      3 ∣ quad 0 8 (-10) r s ∧
      3 ∣ quad (-1) (-3) 4 r s) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-2*y^2=1*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 2 x y 1 (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad 0 0 6 x y
  let b := quad 3 (-9) 0 x y
  let c := quad (-3) 9 (-6) x y
  let d := quad 1 (-5) 6 x y
  let e := quad 0 8 (-10) x y
  let g := quad (-1) (-3) 4 x y
  rcases hdiv with ⟨haD,hbD,hcD,hdD,heD,hgD⟩
  have bounds :
      (-(3*(p : ℤ)) < a ∧ a < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < b ∧ b < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < c ∧ c < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < d ∧ d < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < e ∧ e < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < g ∧ g < 3*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (3 : ℤ)∣a := quad_dvd 0 0 6 x y 3 r s hx hy haD
  have bInt : (3 : ℤ)∣b := quad_dvd 3 (-9) 0 x y 3 r s hx hy hbD
  have cInt : (3 : ℤ)∣c := quad_dvd (-3) 9 (-6) x y 3 r s hx hy hcD
  have dInt : (3 : ℤ)∣d := quad_dvd 1 (-5) 6 x y 3 r s hx hy hdD
  have eInt : (3 : ℤ)∣e := quad_dvd 0 8 (-10) x y 3 r s hx hy heD
  have gInt : (3 : ℤ)∣g := quad_dvd (-1) (-3) 4 x y 3 r s hx hy hgD
  have aNe0 : a ≠ 0 := hne 0 0 6 (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 3 (-9) 0 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne (-3) 9 (-6) (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne 1 (-5) 6 (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 0 8 (-10) (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne (-1) (-3) 4 (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y 0 0 6 3 (-9) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y 0 0 6 (-3) 9 (-6) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 3 (-9) 0 (-3) 9 (-6) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y 1 (-5) 6 0 8 (-10) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y 1 (-5) 6 (-1) (-3) 4 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 0 8 (-10) (-1) (-3) 4 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y 0 0 6 1 (-5) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y 0 0 6 0 8 (-10) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y 0 0 6 (-1) (-3) 4 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 3 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

-- Collision templates for D = 3, selected by the sign of the norm.
lemma threePos (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<y) (hv : 0<x-3*y)
    (hpX : (p : ℤ) = 1*(x^2-3*y^2)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-3*y^2=1*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 3 x y 1 (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad 0 2 0 x y
  let b := quad 1 (-4) 3 x y
  let c := quad (-1) 2 (-3) x y
  let d := quad 0 1 (-3) x y
  let e := quad 1 (-2) 3 x y
  let g := quad (-1) 1 0 x y
  have bounds :
      (-(1*(p : ℤ)) < a ∧ a < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < b ∧ b < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < c ∧ c < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < d ∧ d < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < e ∧ e < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < g ∧ g < 1*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (1 : ℤ)∣a := one_dvd _
  have bInt : (1 : ℤ)∣b := one_dvd _
  have cInt : (1 : ℤ)∣c := one_dvd _
  have dInt : (1 : ℤ)∣d := one_dvd _
  have eInt : (1 : ℤ)∣e := one_dvd _
  have gInt : (1 : ℤ)∣g := one_dvd _
  have aNe0 : a ≠ 0 := hne 0 2 0 (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 1 (-4) 3 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne (-1) 2 (-3) (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne 0 1 (-3) (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 1 (-2) 3 (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne (-1) 1 0 (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y 0 2 0 1 (-4) 3 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y 0 2 0 (-1) 2 (-3) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 1 (-4) 3 (-1) 2 (-3) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y 0 1 (-3) 1 (-2) 3 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y 0 1 (-3) (-1) 1 0 (by
      apply hne; exact Or.inr (by norm_num))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 1 (-2) 3 (-1) 1 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y 0 2 0 0 1 (-3) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y 0 2 0 1 (-2) 3 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y 0 2 0 (-1) 1 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 1 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

lemma threeNeg (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<x) (hv : 0<y-x)
    (hpX : (p : ℤ) = (-1)*(x^2-3*y^2)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-3*y^2=(-1)*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 3 x y (-1) (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad 0 2 0 x y
  let b := quad 1 (-4) 3 x y
  let c := quad (-1) 2 (-3) x y
  let d := quad (-1) 1 0 x y
  let e := quad 1 (-2) 3 x y
  let g := quad 0 1 (-3) x y
  have bounds :
      (-(1*(p : ℤ)) < a ∧ a < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < b ∧ b < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < c ∧ c < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < d ∧ d < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < e ∧ e < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < g ∧ g < 1*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (1 : ℤ)∣a := one_dvd _
  have bInt : (1 : ℤ)∣b := one_dvd _
  have cInt : (1 : ℤ)∣c := one_dvd _
  have dInt : (1 : ℤ)∣d := one_dvd _
  have eInt : (1 : ℤ)∣e := one_dvd _
  have gInt : (1 : ℤ)∣g := one_dvd _
  have aNe0 : a ≠ 0 := hne 0 2 0 (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 1 (-4) 3 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne (-1) 2 (-3) (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne (-1) 1 0 (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 1 (-2) 3 (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne 0 1 (-3) (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y 0 2 0 1 (-4) 3 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y 0 2 0 (-1) 2 (-3) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 1 (-4) 3 (-1) 2 (-3) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y (-1) 1 0 1 (-2) 3 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y (-1) 1 0 0 1 (-3) (by
      apply hne; exact Or.inr (by norm_num))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 1 (-2) 3 0 1 (-3) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y 0 2 0 (-1) 1 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y 0 2 0 1 (-2) 3 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y 0 2 0 0 1 (-3) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 1 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

-- Collision templates for D = 6. The negative norm splits at 2*x = 3*y.
lemma sixNegLow (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<x) (hv : 0<3*y-2*x)
    (hpX : (p : ℤ) = (-1)*(x^2-6*y^2)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-6*y^2=(-1)*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 6 x y (-1) (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad (-3) 8 (-4) x y
  let b := quad 1 (-4) 5 x y
  let c := quad 2 (-4) (-1) x y
  let d := quad (-3) 11 (-6) x y
  let e := quad 1 (-4) 0 x y
  let g := quad 2 (-7) 6 x y
  have bounds :
      (-(1*(p : ℤ)) < a ∧ a < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < b ∧ b < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < c ∧ c < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < d ∧ d < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < e ∧ e < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < g ∧ g < 1*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (1 : ℤ)∣a := one_dvd _
  have bInt : (1 : ℤ)∣b := one_dvd _
  have cInt : (1 : ℤ)∣c := one_dvd _
  have dInt : (1 : ℤ)∣d := one_dvd _
  have eInt : (1 : ℤ)∣e := one_dvd _
  have gInt : (1 : ℤ)∣g := one_dvd _
  have aNe0 : a ≠ 0 := hne (-3) 8 (-4) (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 1 (-4) 5 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne 2 (-4) (-1) (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne (-3) 11 (-6) (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 1 (-4) 0 (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne 2 (-7) 6 (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y (-3) 8 (-4) 1 (-4) 5 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y (-3) 8 (-4) 2 (-4) (-1) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 1 (-4) 5 2 (-4) (-1) (by
      apply hne; exact Or.inr (by norm_num))
  have dNeE : d ≠ e :=
    quad_diff_ne x y (-3) 11 (-6) 1 (-4) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y (-3) 11 (-6) 2 (-7) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 1 (-4) 0 2 (-7) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y (-3) 8 (-4) (-3) 11 (-6) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y (-3) 8 (-4) 1 (-4) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y (-3) 8 (-4) 2 (-7) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 1 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

lemma sixNegHigh (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<2*x-3*y) (hv : 0<2*y-x)
    (hpX : (p : ℤ) = (-1)*(x^2-6*y^2))
    (r s : ℤ) (hx : x%2=r) (hy : y%2=s)
    (hdiv : 2 ∣ quad (-12) 55 (-63) r s ∧
      2 ∣ quad 2 (-5) 3 r s ∧
      2 ∣ quad 10 (-50) 60 r s ∧
      2 ∣ quad (-5) 17 (-12) r s ∧
      2 ∣ quad 2 (-10) 12 r s ∧
      2 ∣ quad 3 (-7) 0 r s) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-6*y^2=(-1)*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 6 x y (-1) (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad (-12) 55 (-63) x y
  let b := quad 2 (-5) 3 x y
  let c := quad 10 (-50) 60 x y
  let d := quad (-5) 17 (-12) x y
  let e := quad 2 (-10) 12 x y
  let g := quad 3 (-7) 0 x y
  rcases hdiv with ⟨haD,hbD,hcD,hdD,heD,hgD⟩
  have bounds :
      (-(2*(p : ℤ)) < a ∧ a < 2*(p : ℤ)) ∧
      (-(2*(p : ℤ)) < b ∧ b < 2*(p : ℤ)) ∧
      (-(2*(p : ℤ)) < c ∧ c < 2*(p : ℤ)) ∧
      (-(2*(p : ℤ)) < d ∧ d < 2*(p : ℤ)) ∧
      (-(2*(p : ℤ)) < e ∧ e < 2*(p : ℤ)) ∧
      (-(2*(p : ℤ)) < g ∧ g < 2*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (2 : ℤ)∣a := quad_dvd (-12) 55 (-63) x y 2 r s hx hy haD
  have bInt : (2 : ℤ)∣b := quad_dvd 2 (-5) 3 x y 2 r s hx hy hbD
  have cInt : (2 : ℤ)∣c := quad_dvd 10 (-50) 60 x y 2 r s hx hy hcD
  have dInt : (2 : ℤ)∣d := quad_dvd (-5) 17 (-12) x y 2 r s hx hy hdD
  have eInt : (2 : ℤ)∣e := quad_dvd 2 (-10) 12 x y 2 r s hx hy heD
  have gInt : (2 : ℤ)∣g := quad_dvd 3 (-7) 0 x y 2 r s hx hy hgD
  have aNe0 : a ≠ 0 := hne (-12) 55 (-63) (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 2 (-5) 3 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne 10 (-50) 60 (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne (-5) 17 (-12) (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 2 (-10) 12 (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne 3 (-7) 0 (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y (-12) 55 (-63) 2 (-5) 3 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y (-12) 55 (-63) 10 (-50) 60 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 2 (-5) 3 10 (-50) 60 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y (-5) 17 (-12) 2 (-10) 12 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y (-5) 17 (-12) 3 (-7) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 2 (-10) 12 3 (-7) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y (-12) 55 (-63) (-5) 17 (-12) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y (-12) 55 (-63) 2 (-10) 12 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y (-12) 55 (-63) 3 (-7) 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 2 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

-- The positive norm splits at x = 6*y, with three residue patterns above that point.
lemma sixPosMid (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<x-3*y) (hv : 0<6*y-x)
    (hpX : (p : ℤ) = 1*(x^2-6*y^2)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-6*y^2=1*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 6 x y 1 (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad (-4) 25 (-36) x y
  let b := quad 1 (-8) 12 x y
  let c := quad 3 (-17) 24 x y
  let d := quad (-3) 20 (-32) x y
  let e := quad 1 (-10) 19 x y
  let g := quad 2 (-10) 13 x y
  have bounds :
      (-(1*(p : ℤ)) < a ∧ a < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < b ∧ b < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < c ∧ c < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < d ∧ d < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < e ∧ e < 1*(p : ℤ)) ∧
      (-(1*(p : ℤ)) < g ∧ g < 1*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (1 : ℤ)∣a := one_dvd _
  have bInt : (1 : ℤ)∣b := one_dvd _
  have cInt : (1 : ℤ)∣c := one_dvd _
  have dInt : (1 : ℤ)∣d := one_dvd _
  have eInt : (1 : ℤ)∣e := one_dvd _
  have gInt : (1 : ℤ)∣g := one_dvd _
  have aNe0 : a ≠ 0 := hne (-4) 25 (-36) (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 1 (-8) 12 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne 3 (-17) 24 (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne (-3) 20 (-32) (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 1 (-10) 19 (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne 2 (-10) 13 (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y (-4) 25 (-36) 1 (-8) 12 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y (-4) 25 (-36) 3 (-17) 24 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 1 (-8) 12 3 (-17) 24 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y (-3) 20 (-32) 1 (-10) 19 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y (-3) 20 (-32) 2 (-10) 13 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 1 (-10) 19 2 (-10) 13 (by
      apply hne; exact Or.inr (by norm_num))
  have aNeD : a ≠ d :=
    quad_diff_ne x y (-4) 25 (-36) (-3) 20 (-32) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y (-4) 25 (-36) 1 (-10) 19 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y (-4) 25 (-36) 2 (-10) 13 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 1 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

lemma sixPosSame (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<x-6*y) (hv : 0<y)
    (hpX : (p : ℤ) = 1*(x^2-6*y^2))
    (r s : ℤ) (hx : x%3=r) (hy : y%3=s)
    (hdiv : 3 ∣ quad (-3) 12 (-18) r s ∧
      3 ∣ quad 0 3 0 r s ∧
      3 ∣ quad 3 (-15) 18 r s ∧
      3 ∣ quad (-2) 2 6 r s ∧
      3 ∣ quad 1 (-4) 6 r s ∧
      3 ∣ quad 1 2 (-12) r s) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-6*y^2=1*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 6 x y 1 (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad (-3) 12 (-18) x y
  let b := quad 0 3 0 x y
  let c := quad 3 (-15) 18 x y
  let d := quad (-2) 2 6 x y
  let e := quad 1 (-4) 6 x y
  let g := quad 1 2 (-12) x y
  rcases hdiv with ⟨haD,hbD,hcD,hdD,heD,hgD⟩
  have bounds :
      (-(3*(p : ℤ)) < a ∧ a < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < b ∧ b < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < c ∧ c < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < d ∧ d < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < e ∧ e < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < g ∧ g < 3*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (3 : ℤ)∣a := quad_dvd (-3) 12 (-18) x y 3 r s hx hy haD
  have bInt : (3 : ℤ)∣b := quad_dvd 0 3 0 x y 3 r s hx hy hbD
  have cInt : (3 : ℤ)∣c := quad_dvd 3 (-15) 18 x y 3 r s hx hy hcD
  have dInt : (3 : ℤ)∣d := quad_dvd (-2) 2 6 x y 3 r s hx hy hdD
  have eInt : (3 : ℤ)∣e := quad_dvd 1 (-4) 6 x y 3 r s hx hy heD
  have gInt : (3 : ℤ)∣g := quad_dvd 1 2 (-12) x y 3 r s hx hy hgD
  have aNe0 : a ≠ 0 := hne (-3) 12 (-18) (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 0 3 0 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne 3 (-15) 18 (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne (-2) 2 6 (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 1 (-4) 6 (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne 1 2 (-12) (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y (-3) 12 (-18) 0 3 0 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y (-3) 12 (-18) 3 (-15) 18 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 0 3 0 3 (-15) 18 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y (-2) 2 6 1 (-4) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y (-2) 2 6 1 2 (-12) (by
      apply hne; exact Or.inr (by norm_num))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 1 (-4) 6 1 2 (-12) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y (-3) 12 (-18) (-2) 2 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y (-3) 12 (-18) 1 (-4) 6 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y (-3) 12 (-18) 1 2 (-12) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 3 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

lemma sixPosZero (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<x-6*y) (hv : 0<y)
    (hpX : (p : ℤ) = 1*(x^2-6*y^2))
    (r s : ℤ) (hx : x%3=r) (hy : y%3=s)
    (hdiv : 3 ∣ quad (-3) 12 0 r s ∧
      3 ∣ quad 0 3 (-18) r s ∧
      3 ∣ quad 3 (-15) 18 r s ∧
      3 ∣ quad (-3) 20 (-32) r s ∧
      3 ∣ quad 0 5 (-10) r s ∧
      3 ∣ quad 3 (-25) 42 r s) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-6*y^2=1*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 6 x y 1 (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad (-3) 12 0 x y
  let b := quad 0 3 (-18) x y
  let c := quad 3 (-15) 18 x y
  let d := quad (-3) 20 (-32) x y
  let e := quad 0 5 (-10) x y
  let g := quad 3 (-25) 42 x y
  rcases hdiv with ⟨haD,hbD,hcD,hdD,heD,hgD⟩
  have bounds :
      (-(3*(p : ℤ)) < a ∧ a < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < b ∧ b < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < c ∧ c < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < d ∧ d < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < e ∧ e < 3*(p : ℤ)) ∧
      (-(3*(p : ℤ)) < g ∧ g < 3*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (3 : ℤ)∣a := quad_dvd (-3) 12 0 x y 3 r s hx hy haD
  have bInt : (3 : ℤ)∣b := quad_dvd 0 3 (-18) x y 3 r s hx hy hbD
  have cInt : (3 : ℤ)∣c := quad_dvd 3 (-15) 18 x y 3 r s hx hy hcD
  have dInt : (3 : ℤ)∣d := quad_dvd (-3) 20 (-32) x y 3 r s hx hy hdD
  have eInt : (3 : ℤ)∣e := quad_dvd 0 5 (-10) x y 3 r s hx hy heD
  have gInt : (3 : ℤ)∣g := quad_dvd 3 (-25) 42 x y 3 r s hx hy hgD
  have aNe0 : a ≠ 0 := hne (-3) 12 0 (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 0 3 (-18) (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne 3 (-15) 18 (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne (-3) 20 (-32) (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 0 5 (-10) (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne 3 (-25) 42 (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y (-3) 12 0 0 3 (-18) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y (-3) 12 0 3 (-15) 18 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 0 3 (-18) 3 (-15) 18 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y (-3) 20 (-32) 0 5 (-10) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y (-3) 20 (-32) 3 (-25) 42 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 0 5 (-10) 3 (-25) 42 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y (-3) 12 0 (-3) 20 (-32) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y (-3) 12 0 0 5 (-10) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y (-3) 12 0 3 (-25) 42 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 3 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

lemma sixPosOpp (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hu : 0<x-6*y) (hv : 0<y)
    (hpX : (p : ℤ) = 1*(x^2-6*y^2))
    (r s : ℤ) (hx : x%6=r) (hy : y%6=s)
    (hdiv : 6 ∣ quad (-6) 12 (-36) r s ∧
      6 ∣ quad 0 3 27 r s ∧
      6 ∣ quad 6 (-15) 9 r s ∧
      6 ∣ quad (-4) (-10) 24 r s ∧
      6 ∣ quad 2 (-4) 12 r s ∧
      6 ∣ quad 2 14 (-36) r s) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hnorm : x^2-6*y^2=1*(p : ℤ) := by linarith only [hpX]
  have hne := safe_quad_ne p hp 6 x y 1 (by norm_num) hnorm hpM
  have huu := pow_pos hu 2
  have hvv := pow_pos hv 2
  have huv := mul_pos hu hv
  let a := quad (-6) 12 (-36) x y
  let b := quad 0 3 27 x y
  let c := quad 6 (-15) 9 x y
  let d := quad (-4) (-10) 24 x y
  let e := quad 2 (-4) 12 x y
  let g := quad 2 14 (-36) x y
  rcases hdiv with ⟨haD,hbD,hcD,hdD,heD,hgD⟩
  have bounds :
      (-(6*(p : ℤ)) < a ∧ a < 6*(p : ℤ)) ∧
      (-(6*(p : ℤ)) < b ∧ b < 6*(p : ℤ)) ∧
      (-(6*(p : ℤ)) < c ∧ c < 6*(p : ℤ)) ∧
      (-(6*(p : ℤ)) < d ∧ d < 6*(p : ℤ)) ∧
      (-(6*(p : ℤ)) < e ∧ e < 6*(p : ℤ)) ∧
      (-(6*(p : ℤ)) < g ∧ g < 6*(p : ℤ)) := by
    dsimp [a,b,c,d,e,g,quad]
    rw [hpX]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith only [huu,hvv,huv]
  rcases bounds with ⟨aBounds,bBounds,cBounds,dBounds,eBounds,gBounds⟩
  have aInt : (6 : ℤ)∣a := quad_dvd (-6) 12 (-36) x y 6 r s hx hy haD
  have bInt : (6 : ℤ)∣b := quad_dvd 0 3 27 x y 6 r s hx hy hbD
  have cInt : (6 : ℤ)∣c := quad_dvd 6 (-15) 9 x y 6 r s hx hy hcD
  have dInt : (6 : ℤ)∣d := quad_dvd (-4) (-10) 24 x y 6 r s hx hy hdD
  have eInt : (6 : ℤ)∣e := quad_dvd 2 (-4) 12 x y 6 r s hx hy heD
  have gInt : (6 : ℤ)∣g := quad_dvd 2 14 (-36) x y 6 r s hx hy hgD
  have aNe0 : a ≠ 0 := hne (-6) 12 (-36) (Or.inl (by norm_num [resultantModulus]))
  have bNe0 : b ≠ 0 := hne 0 3 27 (Or.inl (by norm_num [resultantModulus]))
  have cNe0 : c ≠ 0 := hne 6 (-15) 9 (Or.inl (by norm_num [resultantModulus]))
  have dNe0 : d ≠ 0 := hne (-4) (-10) 24 (Or.inl (by norm_num [resultantModulus]))
  have eNe0 : e ≠ 0 := hne 2 (-4) 12 (Or.inl (by norm_num [resultantModulus]))
  have gNe0 : g ≠ 0 := hne 2 14 (-36) (Or.inl (by norm_num [resultantModulus]))
  have aNeB : a ≠ b :=
    quad_diff_ne x y (-6) 12 (-36) 0 3 27 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeC : a ≠ c :=
    quad_diff_ne x y (-6) 12 (-36) 6 (-15) 9 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have bNeC : b ≠ c :=
    quad_diff_ne x y 0 3 27 6 (-15) 9 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeE : d ≠ e :=
    quad_diff_ne x y (-4) (-10) 24 2 (-4) 12 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have dNeG : d ≠ g :=
    quad_diff_ne x y (-4) (-10) 24 2 14 (-36) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have eNeG : e ≠ g :=
    quad_diff_ne x y 2 (-4) 12 2 14 (-36) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeD : a ≠ d :=
    quad_diff_ne x y (-6) 12 (-36) (-4) (-10) 24 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeE : a ≠ e :=
    quad_diff_ne x y (-6) 12 (-36) 2 (-4) 12 (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have aNeG : a ≠ g :=
    quad_diff_ne x y (-6) 12 (-36) 2 14 (-36) (by
      apply hne; exact Or.inl (by norm_num [resultantModulus]))
  have hs : a+b+c=0 := by dsimp [a,b,c,quad]; ring
  have ht : d+e+g=0 := by dsimp [d,e,g,quad]; ring
  refine scaledCollision p hp 6 a b c d e g (by norm_num)
    ⟨aBounds,bBounds,cBounds,aNe0,bNe0,cNe0,aNeB,aNeC,bNeC,hs⟩
    ⟨dBounds,eBounds,gBounds,dNe0,eNe0,gNe0,dNeE,dNeG,eNeG,ht⟩
    aInt bInt cInt dInt eInt gInt aNeD aNeE aNeG ?_
  rw [hpX]
  dsimp [a,b,c,d,e,g,quad,numerator]
  ring

-- Choose a template using the norm sign, interval and relevant residues.
lemma odd_residue (p : ℕ) (hp : p.Prime) (h : 11<p) : p%2=1 :=
  (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)

lemma three_residue (p : ℕ) (hp : p.Prime) (h : 11<p) : p%3≠0 := by
  intro hz
  have hh := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
  omega

lemma sq_lt_to_lt (a b : ℤ) (ha : 0≤a) (hb : 0≤b) (h : a^2<b^2) : a<b := by
  by_contra! hg
  nlinarith only [h, mul_nonneg (show 0≤a-b by omega) (show 0≤a+b by omega)]

lemma signed_norm_seed (D p : ℕ) (hp : p.Prime) (h : 11<p) (hD : D=3∨D=6)
    (hsq : IsSquare (D : ZMod p)) :
    ∃ x y : ℤ, x^2-(D : ℤ)*y^2=(if p%3=1 then 1 else -1 : ℤ)*(p : ℤ) := by
  have hm := three_residue p hp h
  have hm' : (p : ℤ)%3≠0 := by omega
  have hD' : (D : ℤ)=3∨(D : ℤ)=6 := by omega
  obtain ⟨x,y,he|he⟩ := norm_seed D p hp (by omega) hsq
  · have hh := (norm_mod_three D p 1 x y hD' hm' (Or.inl rfl) (by simpa using he)).2
    simp at hh
    have hr : p%3=1 := by omega
    exact ⟨x,y,by simpa [hr] using he⟩
  · have hh := (norm_mod_three D p (-1) x y hD' hm' (Or.inr rfl) (by simpa using he)).2
    simp at hh
    have hr : p%3≠1 := by omega
    exact ⟨x,y,by simpa [hr] using he⟩

lemma collisionTwo (p : ℕ) (hp : p.Prime) (h : 11<p) (hpM : ¬p∣resultantModulus)
    (hsq : IsSquare (2 : ZMod p)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hpos : (0 : ℤ)<p := by exact_mod_cast hp.pos
  have ho := odd_residue p hp h
  have hs : ∃ x y : ℤ, x^2-(2 : ℤ)*y^2=(1 : ℤ)*(p : ℤ) := by
    have hsq' : IsSquare ((2 : ℕ) : ZMod p) := by exact_mod_cast hsq
    obtain ⟨a,b,hn|hn⟩ := norm_seed 2 p hp (Or.inl rfl) hsq'
    · exact ⟨a,b,by simpa using hn⟩
    · refine ⟨a+2*b,a+b,?_⟩
      change a^2-2*b^2=-(p : ℤ) at hn
      nlinarith only [hn]
  obtain ⟨x,y,hx,hy,hn,hmin⟩ := min_norm 2 p hp (by norm_num) (by omega) 1 (Or.inl rfl) hs
  change x^2-2*y^2=1*(p : ℤ) at hn
  have hxy : y<x := sq_lt_to_lt y x hy.le hx.le (by nlinarith only [hn,hpos,sq_nonneg y])
  have hd := norm_descent_bound 2 x y 1 p 3 2 hn hmin (by norm_num)
  have hle : 2*y≤x := by omega
  have hlt : 0<x-2*y := by
    by_contra! ht
    have he : x=2*y := by omega
    rw [he] at hn
    have heven : (p : ℤ)=2*y^2 := by nlinarith only [hn]
    omega
  have hpr : (p : ℤ)=1*(x^2-2*y^2) := by linarith only [hn]
  have rx : x%3=0∨x%3=1∨x%3=2 := by omega
  have ry : y%3=0∨y%3=1∨y%3=2 := by omega
  rcases rx with xr|xr|xr <;> rcases ry with yr|yr|yr
  · exact twoPlus p hp hpM x y hy hlt hpr 0 0 xr yr (by norm_num [quad])
  · exact twoOpp p hp hpM x y hy hlt hpr 0 1 xr yr (by norm_num [quad])
  · exact twoOpp p hp hpM x y hy hlt hpr 0 2 xr yr (by norm_num [quad])
  · exact twoPlus p hp hpM x y hy hlt hpr 1 0 xr yr (by norm_num [quad])
  · exact twoOpp p hp hpM x y hy hlt hpr 1 1 xr yr (by norm_num [quad])
  · exact twoMinus p hp hpM x y hy hlt hpr 1 2 xr yr (by norm_num [quad])
  · exact twoPlus p hp hpM x y hy hlt hpr 2 0 xr yr (by norm_num [quad])
  · exact twoMinus p hp hpM x y hy hlt hpr 2 1 xr yr (by norm_num [quad])
  · exact twoOpp p hp hpM x y hy hlt hpr 2 2 xr yr (by norm_num [quad])

lemma collisionThree (p : ℕ) (hp : p.Prime) (h : 11<p) (hpM : ¬p∣resultantModulus)
    (hsq : IsSquare (3 : ZMod p)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hp0 : (0 : ℤ)<p := by exact_mod_cast hp.pos
  have ho := odd_residue p hp h
  have hsq' : IsSquare ((3 : ℕ) : ZMod p) := by exact_mod_cast hsq
  have hs := signed_norm_seed 3 p hp h (Or.inl rfl) hsq'
  by_cases hc : p%3=1
  · rw [if_pos hc] at hs
    obtain ⟨x,y,hx,hy,hn,hmin⟩ := min_norm 3 p hp (by norm_num) (by omega) 1 (Or.inl rfl) hs
    change x^2-3*y^2=1*(p : ℤ) at hn
    have hxy : y<x := sq_lt_to_lt y x hy.le hx.le (by nlinarith only [hn,hp0,sq_nonneg y])
    have hd := norm_descent_bound 3 x y 1 p 2 1 hn hmin (by norm_num)
    have hle : 3*y≤x := by omega
    have ht : 0<x-3*y := by
      by_contra! ht
      have he : x=3*y := by omega
      rw [he] at hn
      have heven : (p : ℤ)=6*y^2 := by nlinarith only [hn]
      omega
    exact threePos p hp hpM x y hy ht (by linarith only [hn])
  · rw [if_neg hc] at hs
    obtain ⟨x,y,hx,hy,hn,hmin⟩ := min_norm 3 p hp (by norm_num) (by omega) (-1) (Or.inr rfl) hs
    change x^2-3*y^2=(-1)*(p : ℤ) at hn
    have hxy : x<3*y := sq_lt_to_lt x (3*y) hx.le (by omega)
      (by nlinarith only [hn,hp0,sq_nonneg y])
    have hd := norm_descent_bound 3 x y (-1) p 2 1 hn hmin (by norm_num)
    have hle : x≤y := by omega
    have ht : 0<y-x := by
      by_contra! ht
      have he : x=y := by omega
      rw [he] at hn
      have heven : (p : ℤ)=2*y^2 := by nlinarith only [hn]
      omega
    exact threeNeg p hp hpM x y hx ht (by linarith only [hn])

lemma selectSixPos (p : ℕ) (hp : p.Prime) (hpM : ¬p∣resultantModulus) (x y : ℤ)
    (hy : 0<y) (hlt : 3*y<x) (hn : x^2-6*y^2=(p : ℤ))
    (hx2 : x%2=1) (hy2 : y%2=1) (hx3 : x%3≠0) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hpr : (p : ℤ)=1*(x^2-6*y^2) := by linarith only [hn]
  by_cases hm : x<6*y
  · exact sixPosMid p hp hpM x y (by omega) (by omega) hpr
  have ht : 0<x-6*y := by omega
  have rx : x%6=1∨x%6=5 := by omega
  have ry : y%6=1∨y%6=3∨y%6=5 := by omega
  rcases rx with xr|xr <;> rcases ry with yr|yr|yr
  · exact sixPosSame p hp hpM x y ht hy hpr 1 1 (by omega) (by omega) (by norm_num [quad])
  · exact sixPosZero p hp hpM x y ht hy hpr 1 0 (by omega) (by omega) (by norm_num [quad])
  · exact sixPosOpp p hp hpM x y ht hy hpr 1 5 xr yr (by norm_num [quad])
  · exact sixPosOpp p hp hpM x y ht hy hpr 5 1 xr yr (by norm_num [quad])
  · exact sixPosZero p hp hpM x y ht hy hpr 2 0 (by omega) (by omega) (by norm_num [quad])
  · exact sixPosSame p hp hpM x y ht hy hpr 2 2 (by omega) (by omega) (by norm_num [quad])

lemma collisionSix (p : ℕ) (hp : p.Prime) (h : 11<p) (hpM : ¬p∣resultantModulus)
    (hc : p%24=5∨p%24=19) (hsq : IsSquare (6 : ZMod p)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have hp0 : (0 : ℤ)<p := by exact_mod_cast hp.pos
  have hsq' : IsSquare ((6 : ℕ) : ZMod p) := by exact_mod_cast hsq
  have hs := signed_norm_seed 6 p hp h (Or.inr rfl) hsq'
  by_cases hm : p%3=1
  · rw [if_pos hm] at hs
    obtain ⟨x,y,hx,hy,hn,hmin⟩ := min_norm 6 p hp (by norm_num) (by omega) 1 (Or.inl rfl) hs
    change x^2-6*y^2=1*(p : ℤ) at hn
    have hparen : (x^2-6*y^2)%4=3 := by rw [hn]; omega
    obtain ⟨hx2,hy2⟩ := norm_six_parity x y hparen
    have hx3 : x%3≠0 := (norm_mod_three 6 p 1 x y (Or.inr rfl) (by omega) (Or.inl rfl) hn).1
    have hxy : 2*y<x := sq_lt_to_lt (2*y) x (by omega) hx.le
      (by nlinarith only [hn,hp0,sq_nonneg y])
    have hd := norm_descent_bound 6 x y 1 p 5 2 hn hmin (by norm_num)
    have hlt : 3*y<x := by omega
    exact selectSixPos p hp hpM x y hy hlt (by simpa using hn) hx2 hy2 hx3
  · rw [if_neg hm] at hs
    obtain ⟨x,y,hx,hy,hn,hmin⟩ := min_norm 6 p hp (by norm_num) (by omega) (-1) (Or.inr rfl) hs
    change x^2-6*y^2=(-1)*(p : ℤ) at hn
    have hparen : (x^2-6*y^2)%4=3 := by rw [hn]; omega
    obtain ⟨hx2,hy2⟩ := norm_six_parity x y hparen
    have hxy : x<3*y := sq_lt_to_lt x (3*y) hx.le (by omega)
      (by nlinarith only [hn,hp0,sq_nonneg y])
    have hd := norm_descent_bound 6 x y (-1) p 5 2 hn hmin (by norm_num)
    have hlt : x<2*y := by omega
    have hpr : (p : ℤ)=(-1)*(x^2-6*y^2) := by linarith only [hn]
    by_cases hh : 2*x<3*y
    · exact sixNegLow p hp hpM x y hx (by omega) hpr
    · exact sixNegHigh p hp hpM x y (by omega) (by omega) hpr 1 1 hx2 hy2 (by norm_num [quad])

open ZMod

-- Quadratic reciprocity selects a norm for every prime in the target.
lemma legendre_three (p : ℕ) [Fact p.Prime] (hp2 : p≠2) (h3 : p%3≠0) :
    legendreSym p 3 = if p%12=1 ∨ p%12=11 then 1 else -1 := by
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  have hqp : legendreSym 3 (p : ℤ) = if p%3=1 then 1 else -1 := by
    by_cases hm : p%3=1
    · rw [legendreSym.mod, show (p : ℤ)%((3 : ℕ) : ℤ)=1 by omega, if_pos hm, legendreSym.at_one]
    · rw [legendreSym.mod, show (p : ℤ)%((3 : ℕ) : ℤ)=2 by omega, if_neg hm]
      have he : legendreSym 3 2 = legendreSym 3 (-1) := by
        simpa using (legendreSym.mod 3 (-1)).symm
      rw [he, legendreSym.at_neg_one (by norm_num), χ₄_nat_three_mod_four (by norm_num)]
  have hqr := legendreSym.quadratic_reciprocity' (p:=p) (q:=3) hp2 (by norm_num)
  rw [show (3:ℕ)/2=1 by norm_num, mul_one, ← χ₄_eq_neg_one_pow ho, hqp,
    χ₄_nat_eq_if_mod_four, ho] at hqr
  norm_cast at hqr
  have h4 : p%12%4=p%4 := Nat.mod_mod_of_dvd _ (by norm_num)
  have h3' : p%12%3=p%3 := Nat.mod_mod_of_dvd _ (by norm_num)
  have h2 : p%12%2=p%2 := Nat.mod_mod_of_dvd _ (by norm_num)
  by_cases hm4 : p%4=1 <;> by_cases hm3 : p%3=1 <;> simp [hm4,hm3] at hqr
  · rw [if_pos (by omega)]
    exact hqr.symm
  · rw [if_neg (by omega)]
    exact hqr.symm
  · rw [if_neg (by omega)]
    omega
  · rw [if_pos (by omega)]
    omega

lemma choose_square (p : ℕ) (hp : p.Prime) (h : 11<p) :
    IsSquare (2 : ZMod p) ∨ IsSquare (3 : ZMod p) ∨
      ((p%24=5∨p%24=19) ∧ IsSquare (6 : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p≠2 := by omega
  have ho := odd_residue p hp h
  have hp3 := three_residue p hp h
  by_cases h2 : p%8=1 ∨ p%8=7
  · exact Or.inl ((ZMod.exists_sq_eq_two_iff hp2).mpr h2)
  have l2 : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two hp2, χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_neg h2]
  have l3 := legendre_three p hp2 hp3
  have hn (a : ℕ) (ha : 0<a) (ha' : a<p) : (a : ZMod p) ≠ 0 := by
    intro hd
    have := Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp hd)
    omega
  by_cases h3 : p%12=1 ∨ p%12=11
  · exact Or.inr (Or.inl ((legendreSym.eq_one_iff' p (hn 3 (by norm_num) (by omega))).mp (by simpa [h3] using l3)))
  have h6 : legendreSym p 6 = 1 := by
    rw [show (6:ℤ) = 2*3 by norm_num, legendreSym.mul, l2, l3, if_neg h3]
    norm_num
  have h2' : p%24%2=p%2 := Nat.mod_mod_of_dvd _ (by norm_num)
  have h3' : p%24%3=p%3 := Nat.mod_mod_of_dvd _ (by norm_num)
  have h8 : p%24%8=p%8 := Nat.mod_mod_of_dvd _ (by norm_num)
  have h12 : p%24%12=p%12 := Nat.mod_mod_of_dvd _ (by norm_num)
  have hclass : p%24=5∨p%24=19 := by
    rw [← h2'] at ho
    rw [← h3'] at hp3
    rw [← h8] at h2
    rw [← h12] at h3
    have hlt : p%24<24 := Nat.mod_lt _ (by norm_num)
    generalize hr : p%24=r at ho hp3 h2 h3 hlt ⊢
    interval_cases r <;>
      first | (left; rfl) | (right; rfl) |
        (norm_num at ho <;> norm_num at hp3 <;> norm_num at h2 <;> norm_num at h3)
  exact Or.inr (Or.inr ⟨hclass,
    (legendreSym.eq_one_iff' p (hn 6 (by norm_num) (by omega))).mp h6⟩)

end MO315313Proof

open OMA.S_mo_315313 MO315313Proof

theorem OMA.solution : type_of% @OMA.S_mo_315313.main := by
  intro p hp hl
  by_cases h17 : p=17
  · subst p
    refine ⟨(8,18,25),(10,20,21),?_,?_,?_,?_⟩
    · norm_num [Admissible,Nat.Coprime]
    · norm_num [Admissible,Nat.Coprime]
    · norm_num
    · norm_num [f]
  by_cases h19 : p=19
  · subst p
    refine ⟨(5,22,30),(6,25,26),?_,?_,?_,?_⟩
    · norm_num [Admissible,Nat.Coprime]
    · norm_num [Admissible,Nat.Coprime]
    · norm_num
    · norm_num [f]
  by_cases h23 : p=23
  · subst p
    refine ⟨(2,25,42),(4,30,35),?_,?_,?_,?_⟩
    · norm_num [Admissible,Nat.Coprime]
    · norm_num [Admissible,Nat.Coprime]
    · norm_num
    · norm_num [f]
  by_cases h71 : p=71
  · subst p
    refine ⟨(6,88,119),(7,96,110),?_,?_,?_,?_⟩
    · norm_num [Admissible,Nat.Coprime]
    · norm_num [Admissible,Nat.Coprime]
    · norm_num
    · norm_num [f]
  have hM := prime_avoids_resultant p hp hl h17 h19 h23 h71
  rcases choose_square p hp hl with ht|ht|⟨hc,ht⟩
  · exact collisionTwo p hp hl hM ht
  · exact collisionThree p hp hl hM ht
  · exact collisionSix p hp hl hM hc ht
