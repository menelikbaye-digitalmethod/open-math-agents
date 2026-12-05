import OMAStatements.S_oeis_a329230

namespace OMA.R_oeis_a329230_R1

open OMA.S_oeis_a329230

/-- The proposed exclusion for primes in the only remaining congruence class.
The rescaled tail must enumerate the nonsquares with prescribed signed steps. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 < p → p%4 = 3 →
    ¬ ∃ f : ℕ → ZMod p, f 0 = 0 ∧
      (∀ i j : ℕ, i < j → j ≤ p/2 → f i ≠ f j) ∧
      (∀ j : ℕ, 0 < j → j ≤ p/2 → ¬ IsSquare (f j)) ∧
      ∀ j : ℕ, j+1 ≤ p/2 →
        let r := f j + 4*(2*(j : ZMod p)+1)
        let l := f j - 4*(2*(j : ZMod p)+1)
        (f (j+1) = r ∨ f (j+1) = l) ∧
        ((¬ IsSquare r ∧ (∀ i ≤ j, f i ≠ r)) → f (j+1) = r)

/-- For composite moduli, only a fresh counterclockwise target at the first
clockwise collision can keep the walk collision-free. -/
def H2 : Prop := ∀ n a b : ℕ, 1 < n → ¬ n.Prime → 0 < a → a ≤ b → Odd (a+b) → a*b = 2*n →
    (∀ s t : ℕ, 0 < s → 0 < t → Odd (s+t) → s*t = 2*n → a+b ≤ s+t) →
    let J := (a+b-1)/2
    let l := (((J-1)*J/2 % n)+n-J%n)%n
    J < n → (∀ i < J, i*(i+1)/2%n ≠ l) → (visited n n).card ≠ n

section



private lemma tri_step (j : ℕ) :
    (j+1)*(j+2)/2 = j*(j+1)/2 + (j+1) := by
  have h := Nat.even_mul_succ_self j
  obtain ⟨k,hk⟩ := h.two_dvd
  have e : (j+1)*(j+2)=j*(j+1)+2*(j+1) := by ring
  omega

/-- As long as clockwise triangular landings remain distinct, the visit
counts are the indicators of the triangular prefix. -/
private lemma triangular_prefix {n J : ℕ}
    (hinj : ∀ i j : ℕ, i < j → j ≤ J →
      i*(i+1)/2 % n ≠ j*(j+1)/2 % n) :
    ∀ k ≤ J, (state n k).1 = k*(k+1)/2 % n ∧
      ∀ t, (state n k).2 t = if ∃ i ≤ k, i*(i+1)/2 % n = t then 1 else 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · simp [state]
    · intro t; simp [state, eq_comm]
  | succ k ih =>
    intro hk
    obtain ⟨pos,counts⟩ := ih (by omega)
    have right : ((state n k).1+(k+1))%n = (k+1)*(k+2)/2%n := by
      rw [pos, Nat.mod_add_mod, tri_step]
    have fresh : ¬ ∃ i ≤ k, i*(i+1)/2 % n = (k+1)*(k+2)/2%n := by
      rintro ⟨i,hi,e⟩
      exact hinj i (k+1) (by omega) hk e
    have zeroVisits : (state n k).2 (((state n k).1+(k+1))%n) = 0 := by
      rw [right,counts,if_neg fresh]
    have stepEq : state n (k+1) =
        (((state n k).1+(k+1))%n,
          Function.update (state n k).2 (((state n k).1+(k+1))%n) 1) := by
      simp [state,step,zeroVisits]
    rw [stepEq]
    refine ⟨right,?_⟩
    intro t
    by_cases ht : ((state n k).1+(k+1))%n = t
    · subst t
      simp [right, show ∃ i ≤ k+1, i*(i+1)/2%n = (k+1)*(k+2)/2%n from ⟨k+1,by omega,rfl⟩]
    · simp only
      rw [Function.update_of_ne (Ne.symm ht),counts]
      congr 1
      apply propext
      constructor
      · rintro ⟨i,hi,e⟩; exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        have uneq : i ≠ k+1 := by rintro rfl; exact ht (right.trans e)
        exact ⟨i,by omega,e⟩



private lemma twice_tri (i : ℕ) : 2*(i*(i+1)/2) = i*(i+1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self i).two_dvd

private lemma discriminant (p i : ℕ) :
    (8 : ZMod p) * ((i*(i+1)/2 % p : ℕ) : ZMod p) + 1 = (2*(i : ZMod p)+1)^2 := by
  rw [ZMod.natCast_mod]
  have h := congrArg (fun x : ℕ => (x : ZMod p)) (twice_tri i)
  push_cast at h
  linear_combination 4*h

private lemma two_ne {p : ℕ} (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

private lemma prime_tri_inj {p : ℕ} [Fact p.Prime] {i j : ℕ}
    (hp3 : 3 ≤ p) (hij : i < j) (hj : j ≤ p/2) : i*(i+1)/2 % p ≠ j*(j+1)/2 % p := by
  have hp := (Fact.out : p.Prime).two_le
  intro he
  have hh : ((j : ZMod p)-(i : ZMod p))*((j : ZMod p)+(i : ZMod p)+1) = 0 := by
    have e := (discriminant p j).symm.trans
      ((congrArg (fun t : ℕ => (8:ZMod p)*(t : ZMod p)+1) he.symm).trans (discriminant p i))
    have h : (4 : ZMod p) * (((j : ZMod p)-(i : ZMod p))*((j : ZMod p)+(i : ZMod p)+1)) = 0 := by
      linear_combination e
    have hc : (4 : ZMod p) ≠ 0 := by
      have htwo : (2 : ZMod p) ≠ 0 := two_ne hp3
      convert mul_ne_zero htwo htwo using 1; ring
    exact (mul_eq_zero.mp h).resolve_left hc
  rcases mul_eq_zero.mp hh with h | h
  · have h := (ZMod.natCast_eq_natCast_iff' j i p).mp (sub_eq_zero.mp h)
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have he : ((j+i+1 : ℕ) : ZMod p) = 0 := by push_cast; exact h
    have hz := (ZMod.natCast_eq_natCast_iff' (j+i+1) 0 p).mp (by simpa using he)
    simp [Nat.mod_eq_of_lt (show j+i+1 < p by
      have hpodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
      omega)] at hz

private lemma sq_prefix {p t : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (ht : t < p)
    (hs : IsSquare ((8:ZMod p)*(t : ZMod p)+1)) :
    ∃ i ≤ p/2, i*(i+1)/2%p = t := by
  have htwo : (2 : ZMod p) ≠ 0 := two_ne hp3
  have h8 : (8 : ZMod p) ≠ 0 := by
    convert pow_ne_zero 3 htwo using 1; ring
  obtain ⟨b,hb⟩ := hs
  let k : ℕ := ((b-1)/2).val
  have hk : k < p := ZMod.val_lt _
  have hcast : (k : ZMod p) = (b-1)/2 := ZMod.natCast_zmod_val _
  have hplus : 2*(k : ZMod p)+1 = b := by
    rw [hcast]
    field_simp
    ring
  suffices h : ∃ i ≤ p/2, (2*(i : ZMod p)+1)^2 = b*b by
    obtain ⟨i,hi,he⟩ := h
    refine ⟨i,hi,?_⟩
    have e := (discriminant p i).trans (he.trans hb.symm)
    have ee : (8:ZMod p)*((i*(i+1)/2%p : ℕ) : ZMod p) = 8*(t : ZMod p) := by
      linear_combination e
    have hc := ((ZMod.natCast_eq_natCast_iff' _ _ p).mp (mul_left_cancel₀ h8 ee))
    simpa [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < p)),Nat.mod_eq_of_lt ht] using hc
  by_cases h : k ≤ p/2
  · exact ⟨k,h,by rw [hplus,pow_two]⟩
  let i := p-1-k
  have hi : i ≤ p/2 := by dsimp [i]; omega
  have e : i+k+1=p := by dsimp [i]; omega
  have ec := congrArg (fun x : ℕ => (x : ZMod p)) e
  push_cast at ec
  rw [ZMod.natCast_self] at ec
  refine ⟨i,hi,?_⟩
  have em : 2*(i : ZMod p)+1 = -b := by linear_combination 2*ec-hplus
  rw [em,neg_sq,pow_two]




private lemma visits_inj {n : ℕ} (h : (visited n n).card = n) :
    Set.InjOn (fun k => (state n k).1) (Finset.range n : Set ℕ) :=
  Finset.card_image_iff.mp (by simpa [visited] using h)

private lemma prime_first_collision {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (h4 : p%4 = 1) :
    (visited p p).card ≠ p := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let J := p/2
  have hJ : 2*J+1 = p := by dsimp [J]; omega
  have hj : J+1 < p := by omega
  obtain ⟨pos,_⟩ := triangular_prefix (n := p) (J := J) (fun _ _ => prime_tri_inj hp3) J le_rfl
  let r := ((state p J).1+(J+1))%p
  let l := ((state p J).1+p-(J+1)%p)%p
  have hr : r < p := Nat.mod_lt _ hp.pos
  have hl : l < p := Nat.mod_lt _ hp.pos
  have hJz := congrArg (fun x : ℕ => (x : ZMod p)) hJ
  push_cast at hJz
  rw [ZMod.natCast_self] at hJz
  have hpos : (8:ZMod p)*((state p J).1 : ZMod p)+1 = 0 := by
    rw [pos,discriminant,hJz]; simp
  have hrc : (r : ZMod p) = ((state p J).1 : ZMod p) + ((J : ZMod p)+1) := by
    dsimp [r]; rw [ZMod.natCast_mod]; push_cast; ring
  have hlc : (l : ZMod p) = ((state p J).1 : ZMod p) - ((J : ZMod p)+1) := by
    dsimp [l]; rw [ZMod.natCast_mod,Nat.cast_sub (by have := Nat.mod_lt (J+1) hp.pos; omega)]
    push_cast
    rw [ZMod.natCast_self,ZMod.natCast_mod]
    push_cast
    ring
  have hsr : IsSquare ((8:ZMod p)*(r:ZMod p)+1) := by
    refine ⟨2,?_⟩
    rw [hrc]
    linear_combination hpos + 4*hJz
  have hsl : IsSquare ((8:ZMod p)*(l:ZMod p)+1) := by
    obtain ⟨b,hb⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p%4 ≠ 3)
    refine ⟨2*b,?_⟩
    rw [hlc]
    linear_combination hpos - 4*hJz + 4*hb
  obtain ⟨i,hi,hir⟩ := sq_prefix hp3 hr hsr
  obtain ⟨j,hj',hjl⟩ := sq_prefix hp3 hl hsl
  have hprefix := triangular_prefix (n := p) (J := J) (fun _ _ => prime_tri_inj hp3)
  have hri : (state p i).1 = r := (hprefix i hi).1.trans hir
  have hlj : (state p j).1 = l := (hprefix j hj').1.trans hjl
  intro h
  have hinj := visits_inj h
  have hh : (state p (J+1)).1 = l ∨ (state p (J+1)).1 = r := by
    change (if (state p J).2 l < (state p J).2 r then l else r) = l ∨
      (if (state p J).2 l < (state p J).2 r then l else r) = r
    split_ifs <;> simp
  rcases hh with h | h
  · have := hinj (Finset.mem_range.mpr hj) (Finset.mem_range.mpr (by omega : j < p))
      (h.trans hlj.symm)
    omega
  · have := hinj (Finset.mem_range.mpr hj) (Finset.mem_range.mpr (by omega : i < p))
      (h.trans hri.symm)
    omega




private lemma tri_mono_local {i j : ℕ} (h : i ≤ j) :
    i*(i+1)/2 ≤ j*(j+1)/2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private lemma tri_eq_iff {n i j : ℕ} (h : i < j) :
    i*(i+1)/2%n = j*(j+1)/2%n ↔ 2*n ∣ (j-i)*(j+i+1) := by
  have hs : j-i+i=j := by omega
  have e : (j-i)*(j+i+1) = 2*(j*(j+1)/2-i*(i+1)/2) := by
    zify [h.le, tri_mono_local h.le]
    have e₁ := congrArg (fun t : ℕ => (t : ℤ)) (twice_tri i)
    have e₂ := congrArg (fun t : ℕ => (t : ℤ)) (twice_tri j)
    push_cast at *
    linear_combination e₁-e₂
  rw [e, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  exact (Nat.modEq_iff_dvd' (tri_mono_local h.le))

private lemma factor_to_repeat {n a b : ℕ} (ha : 0 < a) (hb : a ≤ b) (hpar : Odd (a+b))
    (hp : 2*n ∣ a*b) :
    ∃ i < (a+b-1)/2, i*(i+1)/2%n = ((a+b-1)/2)*(((a+b-1)/2)+1)/2%n := by
  let j := (a+b-1)/2
  let i := j-a
  have hpar' := Nat.odd_iff.mp hpar
  have hi : i < j := by dsimp [i,j]; omega
  refine ⟨i,hi, (tri_eq_iff hi).mpr ?_⟩
  have eq₁ : j-i=a := by dsimp [j,i]; omega
  have eq₂ : j+i+1=b := by dsimp [j,i]; omega
  rwa [eq₁,eq₂]

private lemma first_of_factor_pair {n a b : ℕ} (hn : 0 < n)
    (hmin : ∀ s t : ℕ, 0 < s → 0 < t → Odd (s+t) → s*t = 2*n → a+b ≤ s+t) :
    ∀ i j : ℕ, i < j → j < (a+b-1)/2 → i*(i+1)/2%n ≠ j*(j+1)/2%n := by
  intro i j hij hj he
  have hd := (tri_eq_iff hij).mp he
  obtain ⟨s,t,hs,ht,hst⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hsum : (j-i)+(j+i+1)=2*j+1 := by omega
  have ep : 2*n=s*t := hst
  have heven : Even (s*t) := by rw [← ep]; exact ⟨n, by omega⟩
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by intro e; simp [e] at ep; omega)
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro e; simp [e] at ep; omega)
  have hsle := Nat.le_of_dvd (by omega : 0 < j-i) hs
  have htle := Nat.le_of_dvd (by omega : 0 < j+i+1) ht
  have hstOdd : Odd (s+t) := by
    obtain ⟨k,hk⟩ := heven
    obtain ⟨u,hu⟩ := hs
    obtain ⟨v,hv⟩ := ht
    by_contra hh
    have hc₁ : (s*t)%2 = 0 := by rw [hk]; omega
    have hc₂ : ((s*u)+(t*v))%2 = 1 := by omega
    rw [Nat.mul_mod] at hc₁
    rw [Nat.add_mod, Nat.mul_mod s u, Nat.mul_mod t v] at hc₂
    rw [Nat.odd_iff, Nat.add_mod] at hh
    have hsr : s%2 < 2 := Nat.mod_lt _ (by decide)
    have htr : t%2 < 2 := Nat.mod_lt _ (by decide)
    have hur : u%2 < 2 := Nat.mod_lt _ (by decide)
    have hvr : v%2 < 2 := Nat.mod_lt _ (by decide)
    generalize s%2 = sr at hsr hc₁ hc₂ hh
    generalize t%2 = tr at htr hc₁ hc₂ hh
    generalize u%2 = ur at hur hc₂
    generalize v%2 = vr at hvr hc₂
    interval_cases sr <;> interval_cases tr <;> interval_cases ur <;> interval_cases vr <;>
      simp_all
  have := hmin s t hs0 ht0 hstOdd ep.symm
  omega

private lemma factor_minimum (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ Odd (a+b) ∧ a*b=2*n ∧
      ∀ s t : ℕ, 0 < s → 0 < t → Odd (s+t) → s*t = 2*n → a+b ≤ s+t := by
  classical
  let P := fun x : ℕ => ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ Odd (a+b) ∧ a*b=2*n ∧ a+b=x
  have h : ∃ x, P x := ⟨1+2*n,1,2*n,by omega,by omega,⟨n,by omega⟩,by omega,rfl⟩
  obtain ⟨a,b,ha,hb,ho,hp,hx⟩ := Nat.find_spec h
  refine ⟨a,b,ha,hb,ho,hp,?_⟩
  intro s t hs ht hodd heq
  rw [hx]
  by_cases e : s ≤ t
  · exact Nat.find_min' h ⟨s,t,hs,e,hodd,heq,rfl⟩
  · exact Nat.find_min' h ⟨t,s,ht,by omega,by simpa [add_comm] using hodd,
      by simpa [mul_comm] using heq,by omega⟩




private lemma two_part : ∀ n : ℕ, 0 < n → ∃ k d : ℕ, Odd d ∧ n = 2^k*d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨d,hd⟩ | h
    · obtain ⟨k,m,hm,eq⟩ := ih d (by omega) (by omega)
      exact ⟨k+1,m,hm,by rw [hd,eq]; ring⟩
    · exact ⟨0,n,h,by simp⟩

private lemma collision_lt {n a b : ℕ} (hn : 0 < n)
    (hpow : ¬ ∃ k : ℕ, n = 2^k)
    (hmin : ∀ s t : ℕ, 0 < s → 0 < t → Odd (s+t) → s*t = 2*n → a+b ≤ s+t) :
    (a+b-1)/2 < n := by
  obtain ⟨k,d,hd,hn'⟩ := two_part n hn
  have hd1 : d ≠ 1 := fun e => hpow ⟨k,by simpa [e] using hn'⟩
  have hd3 : 3 ≤ d := by have := Nat.odd_iff.mp hd; omega
  let e := 2^(k+1)
  have he : 2 ≤ e := by
    dsimp [e]
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^k := by positivity
    omega
  have heq : e*d = 2*n := by rw [hn']; dsimp [e]; ring
  have ho : Odd (e+d) := by
    obtain ⟨r,hr⟩ := hd
    refine ⟨2^k+r,?_⟩
    dsimp [e]; rw [pow_succ,hr]; ring
  have hm := hmin e d (by omega) (by omega) ho heq
  have hle : e+d ≤ e*d := by
    have hh := Nat.mul_le_mul_left (d-1) (show 2 ≤ e from he)
    have hd' : d-1+1=d := by omega
    calc
      e+d ≤ e+2*(d-1) := by omega
      _ ≤ e+e*(d-1) := by simpa [mul_comm] using Nat.add_le_add_left hh e
      _ = e*d := by rw [add_comm,← Nat.mul_succ]; exact congrArg (e * ·) hd'
  omega

/-- Adapted from the triangular-number argument for A329232 by its proof contributors. -/
private lemma pow_two_tri (m i j : ℕ) (hij : i < j) (hj : j < 2^m) :
    i*(i+1)/2%(2^m) ≠ j*(j+1)/2%(2^m) := by
  intro he
  have hd := (tri_eq_iff hij).mp he
  have hN : 2*2^m = 2^(m+1) := by ring
  rw [hN] at hd
  rcases Nat.even_or_odd (j-i) with ⟨t,ht⟩ | ho
  · have hodd : Odd (j+i+1) := ⟨i+t,by omega⟩
    have hcop := Nat.Coprime.pow_left (m+1) (Nat.coprime_two_left.mpr hodd)
    have hq := Nat.le_of_dvd (by omega : 0 < j-i) (hcop.dvd_of_dvd_mul_right hd)
    omega
  · have hcop := Nat.Coprime.pow_left (m+1) (Nat.coprime_two_left.mpr ho)
    have hq := Nat.le_of_dvd (by omega : 0 < j+i+1) (hcop.dvd_of_dvd_mul_left hd)
    omega

private lemma pow_two_visits (m : ℕ) : (visited (2^m) (2^m)).card = 2^m := by
  have h := triangular_prefix (n := 2^m) (J := 2^m-1)
    (fun i j hij hj => pow_two_tri m i j hij (by
      have hpos : 0 < (2:ℕ)^m := by positivity
      omega))
  unfold visited
  trans (Finset.range (2^m)).card
  · apply Finset.card_image_of_injOn
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    change (state (2^m) i).1 = (state (2^m) j).1 at he
    rw [(h i (by omega)).1,(h j (by omega)).1] at he
    rcases lt_trichotomy i j with hij | e | hji
    · exact False.elim (pow_two_tri m i j hij hj' he)
    · exact e
    · exact False.elim (pow_two_tri m j i hji hi' he.symm)
  · exact Finset.card_range _




private lemma positive_count {n : ℕ} : ∀ k q : ℕ, 0 < (state n k).2 q →
    ∃ i ≤ k, (state n i).1 = q := by
  intro k
  induction k with
  | zero =>
    intro q h
    by_cases e : q = 0
    · exact ⟨0,le_rfl,e.symm⟩
    · simp [state,e] at h
  | succ k ih =>
    intro q h
    let v := (state n (k+1)).1
    have update : (state n (k+1)).2 =
        Function.update (state n k).2 v ((state n k).2 v+1) := rfl
    by_cases e : v=q
    · exact ⟨k+1,le_rfl,e⟩
    · rw [update,Function.update_of_ne (Ne.symm e)] at h
      obtain ⟨i,hi,he⟩ := ih q h
      exact ⟨i,by omega,he⟩

private lemma pos_lt {p : ℕ} (hp : 0 < p) (k : ℕ) : (state p k).1 < p := by
  cases k with
  | zero => exact hp
  | succ k =>
    simp only [state,step]
    split_ifs <;> exact Nat.mod_lt _ hp

private lemma prime_tail {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hfull : (visited p p).card = p) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ f : ℕ → ZMod p, f 0 = 0 ∧
      (∀ i j : ℕ, i < j → j ≤ p/2 → f i ≠ f j) ∧
      (∀ j : ℕ, 0 < j → j ≤ p/2 → ¬ IsSquare (f j)) ∧
      ∀ j : ℕ, j+1 ≤ p/2 →
        let r := f j + 4*(2*(j : ZMod p)+1)
        let l := f j - 4*(2*(j : ZMod p)+1)
        (f (j+1) = r ∨ f (j+1) = l) ∧
        ((¬ IsSquare r ∧ (∀ i ≤ j, f i ≠ r)) → f (j+1) = r) := by
  let : Fact p.Prime := ⟨hp⟩
  let J := p/2
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hJ : 2*J+1=p := by dsimp [J]; omega
  have hJz := congrArg (fun x : ℕ => (x : ZMod p)) hJ
  push_cast at hJz
  rw [ZMod.natCast_self] at hJz
  have hprefix := triangular_prefix (n := p) (J := J) (fun _ _ => prime_tri_inj hp3)
  let f : ℕ → ZMod p := fun j => 8*((state p (J+j)).1 : ZMod p)+1
  have hInj := visits_inj hfull
  have hcast {i j : ℕ} (hi : i<p) (hj : j<p)
      (he : (8:ZMod p)*(i:ZMod p)+1 = 8*(j:ZMod p)+1) : i=j := by
    have h8 : (8 : ZMod p) ≠ 0 := by
      convert pow_ne_zero 3 (two_ne hp3) using 1; ring
    have hz : (8:ZMod p)*(i:ZMod p) = 8*(j:ZMod p) := by linear_combination he
    have h := (ZMod.natCast_eq_natCast_iff' i j p).mp (mul_left_cancel₀ h8 hz)
    simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h
  refine ⟨f,?_,?_,?_,?_⟩
  · dsimp [f]; rw [(hprefix J le_rfl).1,discriminant,hJz]; simp
  · intro i j hi hj e
    have hinj := hInj (Finset.mem_range.mpr (by omega : J+i<p))
      (Finset.mem_range.mpr (by omega : J+j<p))
      (hcast (pos_lt hp.pos _) (pos_lt hp.pos _) e)
    omega
  · intro j hj0 hj hs
    obtain ⟨i,hi,he⟩ := sq_prefix hp3 (pos_lt hp.pos (J+j)) hs
    have e := (hprefix i hi).1.trans he
    have hinj := hInj (Finset.mem_range.mpr (by omega : i<p))
      (Finset.mem_range.mpr (by omega : J+j<p)) e
    omega
  · intro j hj
    let k := J+j
    let R := ((state p k).1+(k+1))%p
    let L := ((state p k).1+p-(k+1)%p)%p
    have hR : (8:ZMod p)*(R:ZMod p)+1 = f j + 4*(2*(j:ZMod p)+1) := by
      dsimp [R,f,k]
      rw [ZMod.natCast_mod]
      push_cast
      linear_combination 4*hJz
    have hL : (8:ZMod p)*(L:ZMod p)+1 = f j - 4*(2*(j:ZMod p)+1) := by
      have hb := Nat.mod_lt (k+1) hp.pos
      dsimp [L]
      rw [ZMod.natCast_mod,Nat.cast_sub (by omega),ZMod.natCast_mod]
      dsimp [f,k]
      push_cast
      rw [ZMod.natCast_self]
      linear_combination -4*hJz
    change (f (j+1) = _ ∨ f (j+1) = _) ∧ _
    have ef : f (j+1) = 8*((state p (k+1)).1 : ZMod p)+1 := by simp [f,k,Nat.add_assoc]
    constructor
    · rw [ef,← hR,← hL]
      have step_position : (state p (k+1)).1 =
          if (state p k).2 L < (state p k).2 R then L else R := rfl
      rw [step_position]
      split_ifs <;> simp
    · rintro ⟨hs,hd⟩
      rw [ef,← hR]
      have hv : (state p k).2 R = 0 := by
        by_contra h
        obtain ⟨i,hi,he⟩ := positive_count k R (Nat.pos_of_ne_zero h)
        by_cases hib : i ≤ J
        · apply hs
          rw [← hR,← he,(hprefix i hib).1,discriminant]
          exact ⟨_,pow_two _⟩
        · obtain ⟨u,hu⟩ : ∃ u : ℕ, i=J+u := ⟨i-J,by omega⟩
          have huj : u ≤ j := by dsimp [k] at hi; omega
          apply hd u huj
          change (8:ZMod p)*((state p (J+u)).1 : ZMod p)+1 = _
          rw [← hu,he]
          exact hR
      have e : (state p (k+1)).1 = R := by
        change (if (state p k).2 L < (state p k).2 R then L else R) = R
        simp [hv]
      rw [e]



private lemma both_old {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b)
    (hodd : Odd (a+b)) (habprod : a*b = 2*n)
    (hmin : ∀ s t : ℕ, 0 < s → 0 < t → Odd (s+t) → s*t = 2*n → a+b ≤ s+t)
    (hj : (a+b-1)/2 < n)
    (hl : ∃ i < (a+b-1)/2, i*(i+1)/2%n =
      ((((a+b-1)/2-1)*((a+b-1)/2)/2 % n)+n-((a+b-1)/2)%n)%n) :
    (visited n n).card ≠ n := by
  let J := (a+b-1)/2
  have hJ : 0 < J := by
    have h := Nat.odd_iff.mp hodd
    dsimp [J]; omega
  obtain ⟨i,hi,he⟩ := factor_to_repeat ha hab hodd (by rw [habprod])
  obtain ⟨s,hs,hse⟩ := hl
  have pre := triangular_prefix (n := n) (J := J-1)
    (fun i j hij hj => first_of_factor_pair hn hmin i j hij (by omega))
  let l := ((state n (J-1)).1+n-J%n)%n
  let r := ((state n (J-1)).1+J)%n
  have left : (state n s).1 = l := by
    dsimp [l]
    rw [(pre (J-1) le_rfl).1,(pre s (by omega)).1]
    rw [show J-1+1=J by omega]
    exact hse
  have right : (state n i).1 = r := by
    dsimp [r]
    rw [(pre i (by omega)).1,(pre (J-1) le_rfl).1, Nat.mod_add_mod]
    have htri := tri_step (J-1)
    rw [show J-1+1=J by omega,show J-1+2=J+1 by omega] at htri
    rw [show J-1+1=J by omega,← htri]
    exact he
  have e : (state n J).1 = l ∨ (state n J).1 = r := by
    have h : (state n ((J-1)+1)).1 = l ∨ (state n ((J-1)+1)).1 = r := by
      simp only [state,step]
      rw [show J-1+1=J by omega]
      change (if (state n (J-1)).2 l < (state n (J-1)).2 r then l else r) = l ∨
        (if (state n (J-1)).2 l < (state n (J-1)).2 r then l else r) = r
      split_ifs <;> simp
    rwa [show J-1+1=J by omega] at h
  intro hf
  rcases e with e | e
  · have := visits_inj hf (Finset.mem_range.mpr hj) (Finset.mem_range.mpr (by omega : s<n))
      (e.trans left.symm)
    omega
  · have := visits_inj hf (Finset.mem_range.mpr hj) (Finset.mem_range.mpr (by omega : i<n))
      (e.trans right.symm)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329230.main := by
  intro h1 h2 n hn
  constructor
  · intro h
    by_cases h3 : n = 3
    · exact Or.inl h3
    by_cases h7 : n = 7
    · exact Or.inr (Or.inl h7)
    right; right
    by_contra hpow
    have hn1 : 1 < n := by
      by_contra! H
      exact hpow ⟨0,by omega⟩
    by_cases hp : n.Prime
    · have hn2 : n ≠ 2 := fun e => hpow ⟨1,by omega⟩
      have hn3 : 3 ≤ n := by omega
      have hnodd := Nat.odd_iff.mp (hp.odd_of_ne_two hn2)
      by_cases hmod : n % 4 = 1
      · exact prime_first_collision hp hn3 hmod h
      · have hc : n%4=3 := by omega
        exact h1 n hp (by omega) hc (prime_tail hp hn3 h)
    · obtain ⟨a,b,ha,hab,ho,he,hm⟩ := factor_minimum n (by omega)
      have hj := collision_lt (by omega) hpow hm
      by_cases hleft : ∃ i < (a+b-1)/2, i*(i+1)/2%n =
          ((((a+b-1)/2-1)*((a+b-1)/2)/2 % n)+n-((a+b-1)/2)%n)%n
      · exact both_old (by omega) ha hab ho he hm hj hleft h
      · exact h2 n a b hn1 hp ha hab ho he hm hj (fun i hi e => hleft ⟨i,hi,e⟩) h
  · rintro (rfl | rfl | ⟨m,rfl⟩)
    · decide
    · decide
    · exact pow_two_visits m

end
end OMA.R_oeis_a329230_R1
