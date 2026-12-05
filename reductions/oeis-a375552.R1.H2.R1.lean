import OMAReductions.R_oeis_a375552_R1

/-!
# Range of the first-occurrence sequence of concatenation witnesses

The first condition rules out the zero default of an empty candidate search.
Under the two-linear-form Dickson conjecture, every prescribed prime other
than 2 and 5 can be isolated as a least witness on a suitable progression.
The reduction preserves the exact range equality. The two assumptions are
mathematically different: Dickson suffices for coverage, while individual
existence ensures that zero is never inserted.

Source: https://oeis.org/A375552 and https://oeis.org/A375553
Credit: @YouXiangyu
-/

namespace OMA.R_oeis_a375552_R1_H2_R1

open OMA.S_oeis_a375552

/-- Every prime input has a prime witness; this prevents the default value zero. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ q : ℕ, q.Prime ∧ (cat (Nat.nth Nat.Prime n + q) q).Prime

/-- Dickson's conjecture for two positive-slope linear forms. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < c →
    (∀ r : ℕ, r.Prime → ∃ t : ℕ, (¬r ∣ a*t+b) ∧ ¬r ∣ c*t+d) →
    ∃ t : ℕ, (a*t+b).Prime ∧ (c*t+d).Prime

section

private theorem first_value (n : ℕ) : ∃ i ∈ firstIdx, b i = b n := by
  classical
  have hex : ∃ j : ℕ, b j = b n := ⟨n,rfl⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro j hj h
  exact Nat.find_min hex hj (h.trans (Nat.find_spec hex))

private theorem pair_locally_avoidable {a b c d r : ℕ} (hr : r.Prime) (hthree : 2 < r)
    (ha : ¬r ∣ a) (hc : ¬r ∣ c) :
    ∃ t : ℕ, (¬r ∣ a*t+b) ∧ ¬r ∣ c*t+d := by
  let : Fact r.Prime := ⟨hr⟩
  let bad : Finset (ZMod r) := {-(b : ZMod r) / a, -(d : ZMod r) / c}
  have hcard : bad.card < Fintype.card (ZMod r) := by
    rw [ZMod.card]
    have h := Finset.card_insert_le (-(b : ZMod r) / a) {-(d : ZMod r) / c}
    simp only [Finset.card_singleton] at h
    exact h.trans_lt hthree
  obtain ⟨u,hu⟩ : ∃ u : ZMod r, u ∉ bad := by
    by_contra! e
    have h := Finset.eq_univ_of_forall e
    rw [h,Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  have avoid (A B : ℕ) (hA : ¬r ∣ A) (hroot : -(B : ZMod r) / A ∈ bad) :
      ¬r ∣ A*u.val+B := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hz
    have hAz : (A : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hA
    have he : u = -(B : ZMod r) / A := (eq_div_iff hAz).2
      ((mul_comm _ _).trans (eq_neg_of_add_eq_zero_left hz))
    exact hu (he ▸ hroot)
  exact ⟨u.val,avoid a b ha (by simp [bad]),avoid c d hc (by simp [bad])⟩

private theorem positive_radix (v : ℕ) : 0 < (10 ^ (Nat.digits 10 v).length) := by
  positivity

private theorem determinant_pos {v q : ℕ} (h : v < q) :
    (10 ^ (Nat.digits 10 q).length) * ((10 ^ (Nat.digits 10 v).length + 1) * v) < (10 ^ (Nat.digits 10 v).length) * ((10 ^ (Nat.digits 10 q).length + 1) * q) := by
  have hd : v < (10 ^ (Nat.digits 10 v).length) := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hq := positive_radix q
  have hv := positive_radix v
  calc
    (10 ^ (Nat.digits 10 q).length) * ((10 ^ (Nat.digits 10 v).length + 1) * v) = (10 ^ (Nat.digits 10 q).length) * ((10 ^ (Nat.digits 10 v).length) * v + v) := by ring
    _ < (10 ^ (Nat.digits 10 q).length) * ((10 ^ (Nat.digits 10 v).length) * (v + 1)) := by
      apply Nat.mul_lt_mul_of_pos_left _ hq
      rw [Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ (10 ^ (Nat.digits 10 q).length) * ((10 ^ (Nat.digits 10 v).length) * q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ < (10 ^ (Nat.digits 10 v).length) * ((10 ^ (Nat.digits 10 q).length + 1) * q) := by
      have hp : 0 < (10 ^ (Nat.digits 10 v).length) * q := Nat.mul_pos hv (by omega)
      nlinarith

/-- A single modular constraint can forbid candidate v without imposing a
prime divisor on the input or the prescribed target concatenation at q.
The auxiliary prime may exceed any chosen bound, so constraints for
different v can use pairwise distinct moduli. -/
theorem separate_candidates {v q : ℕ} (hv : 0 < v) (hvq : v < q) (X : ℕ) :
    ∃ r t : ℕ, r.Prime ∧ X < r ∧ r ∣ cat (t+v) v ∧ ¬r ∣ t ∧ ¬r ∣ cat (t+q) q := by
  let a := (10 ^ (Nat.digits 10 v).length)
  let b := ((10 ^ (Nat.digits 10 v).length + 1) * v)
  let c := (10 ^ (Nat.digits 10 q).length)
  let d := ((10 ^ (Nat.digits 10 q).length + 1) * q)
  have ha : 0 < a := positive_radix v
  have hb : 0 < b := by dsimp [b]; positivity
  have delta : c*b < a*d := determinant_pos hvq
  obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (X+a*d+c*b+b+a+2)
  let : Fact r.Prime := ⟨hp⟩
  have az : (a : ZMod r) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have bz : (b : ZMod r) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hb ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  let t : ZMod r := -(b : ZMod r) / a
  have elim : (a : ZMod r)*t+b=0 := by dsimp [t]; field_simp; ring
  have ev (k : ℕ) : (cat (t.val+k) k : ZMod r) = ((10 ^ (Nat.digits 10 k).length : ℕ) : ZMod r)*t+(((10 ^ (Nat.digits 10 k).length + 1) * k : ℕ) : ZMod r) := by
    simp only [cat,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    ring
  refine ⟨r,t.val,hp,by omega,(ZMod.natCast_eq_zero_iff _ _).mp (by rw [ev]; exact elim),?_,?_⟩
  · intro h
    have ht := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [ZMod.natCast_zmod_val] at ht
    have hb0 : (b : ZMod r) = 0 := by simpa [ht] using elim
    exact bz hb0
  · intro h
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [ev] at hzero
    change (c : ZMod r)*t+d=0 at hzero
    have he : ((a*d : ℕ) : ZMod r) = ((c*b : ℕ) : ZMod r) := by
      push_cast
      linear_combination (a : ZMod r)*hzero - (c : ZMod r)*elim
    have heNat := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
      (show a*d < r by omega) (show c*b < r by omega)
    omega

private theorem cat_congr {m x y : ℕ} (h : x ≡ y [MOD m]) (v : ℕ) :
    cat (x+v) v ≡ cat (y+v) v [MOD m] :=
  ((h.add_right v).mul_right _).add_right v

private theorem build_system {q : ℕ} (hq : q.Prime) (hne2 : q ≠ 2) (hne5 : q ≠ 5)
    (k : ℕ) (hk : k ≤ q) : ∃ m b : ℕ, 0 < m ∧ 10 ∣ m ∧
  (∀ s : ℕ, s.Prime → s ∣ m → ¬s ∣ b ∧ ¬s ∣ cat (b+q) q) ∧
  ∀ v < k, v.Prime → ∃ s : ℕ, s.Prime ∧ s ∣ m ∧ s ∣ cat (b+v) v := by
  induction k with
  | zero =>
    refine ⟨10,1,by decide,dvd_refl _,?_,by omega⟩
    intro s hs hten
    refine ⟨hs.not_dvd_one, ?_⟩
    intro hcat
    have hpow : s ∣ 10 ^ (Nat.digits 10 q).length := by
      have hlen : 0 < (Nat.digits 10 q).length := by
        by_contra! he
        have hz : Nat.digits 10 q = [] := List.length_eq_zero_iff.mp (by omega)
        exact hq.ne_zero (Nat.digits_eq_nil_iff_eq_zero.mp hz)
      exact hten.trans (dvd_pow_self _ (by omega))
    have hdq : s ∣ q := (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right hpow (1+q))).mpr hcat
    have he := (Nat.prime_dvd_prime_iff_eq hs hq).mp hdq
    rcases hs.dvd_mul.mp (show s ∣ 2*5 from hten) with h|h
    · exact hne2 (he.symm.trans ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h))
    · exact hne5 (he.symm.trans ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp h))
  | succ k ih =>
    obtain ⟨m,b,hm,h10,good,old⟩ := ih (by omega)
    by_cases hkp : k.Prime
    · obtain ⟨r,t,hr,hrbig,block,rinput,rtarget⟩ :=
        separate_candidates hkp.pos (by omega : k < q) m
      have hc : m.Coprime r := (hr.coprime_iff_not_dvd.mpr
        (fun hd => (Nat.le_of_dvd hm hd).not_gt hrbig)).symm
      let u := Nat.chineseRemainder hc b t
      have hb : (u:ℕ) ≡ b [MOD m] := u.prop.1
      have ht : (u:ℕ) ≡ t [MOD r] := u.prop.2
      refine ⟨m*r,u,Nat.mul_pos hm hr.pos,h10.trans (dvd_mul_right ..),?_,?_⟩
      · intro s hs hd
        rcases hs.dvd_mul.mp hd with hsm | hsr
        · exact ⟨mt (hb.dvd_iff hsm).mp (good s hs hsm).1,
            mt ((cat_congr hb q).dvd_iff hsm).mp (good s hs hsm).2⟩
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hr).mp hsr
          exact ⟨mt (ht.dvd_iff (dvd_refl _)).mp rinput,
            mt ((cat_congr ht q).dvd_iff (dvd_refl _)).mp rtarget⟩
      · intro v hv hvp
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · obtain ⟨s,hs,hsm,hd⟩ := old v hlt hvp
          exact ⟨s,hs,hsm.trans (dvd_mul_right ..),((cat_congr hb v).dvd_iff hsm).mpr hd⟩
        · exact ⟨r,hr,dvd_mul_left ..,((cat_congr ht _).dvd_iff (dvd_refl _)).mpr block⟩
    · refine ⟨m,b,hm,h10,good,?_⟩
      intro v hv hvp
      have hne : v ≠ k := fun e => hkp (e ▸ hvp)
      exact old v (by omega) hvp

/-- Under two-form Dickson, each prescribed prime except 2 and 5 is the least
concatenation witness for an arbitrarily large prime input. -/
theorem each_prime_is_least (h : H2) {q : ℕ} (hq : q.Prime)
    (hne2 : q ≠ 2) (hne5 : q ≠ 5) (X : ℕ) :
    ∃ n, X < Nat.nth Nat.Prime n ∧ b n = q := by
  obtain ⟨m,b0,hm,h10,good,old⟩ := build_system hq hne2 hne5 q le_rfl
  let b' := b0 + m*(X+m+1)
  have mge10 := Nat.le_of_dvd hm h10
  have bbig : X+m < b' := by
    have hle := Nat.le_mul_of_pos_left (X+m+1) hm
    dsimp [b']; omega
  have hbb : b' ≡ b0 [MOD m] := by simp [b',Nat.ModEq,Nat.add_mod]
  let A := 10 ^ (Nat.digits 10 q).length
  have hA : 0 < A := by dsimp [A]; positivity
  have hadm (s : ℕ) (hs : s.Prime) : ∃ t : ℕ,
      ¬s ∣ m*t+b' ∧ ¬s ∣ (m*A)*t+cat (b'+q) q := by
    by_cases hsM : s ∣ m
    · refine ⟨0,?_,?_⟩
      · simpa only [Nat.mul_zero,Nat.zero_add] using mt (hbb.dvd_iff hsM).mp (good s hs hsM).1
      · simpa only [Nat.mul_zero,Nat.zero_add] using
          mt ((cat_congr hbb q).dvd_iff hsM).mp (good s hs hsM).2
    · have hs10 : ¬s ∣ 10 := fun hd => hsM (hd.trans h10)
      have hs2 : s ≠ 2 := fun he => hs10 (he ▸ (by decide : 2 ∣ 10))
      have hsA : ¬s ∣ m*A := fun hd => (hs.dvd_mul.mp hd).elim hsM (fun hg => hs10 (hs.dvd_of_dvd_pow hg))
      exact pair_locally_avoidable hs (by have := hs.two_le; omega) hsM hsA
  obtain ⟨t,htp,htq⟩ := h m b' (m*A) (cat (b'+q) q) hm (Nat.mul_pos hm hA) hadm
  let p := m*t+b'
  let n := Nat.count Nat.Prime p
  have hp : p.Prime := htp
  have hpn : Nat.nth Nat.Prime n = p := Nat.nth_count hp
  have hpt : p ≡ b0 [MOD m] := by
    have he : p ≡ b' [MOD m] := by simp [p,Nat.ModEq,Nat.add_mod]
    exact he.trans hbb
  have hcat : (cat (p+q) q).Prime := by
    have he : cat (p+q) q = m*A*t+cat (b'+q) q := by dsimp [cat,p,A]; ring
    rwa [he]
  have hmem : q ∈ {v : ℕ | v.Prime ∧ (cat (Nat.nth Nat.Prime n + v) v).Prime} :=
    ⟨hq,by simpa only [hpn] using hcat⟩
  refine ⟨n,by rw [hpn]; dsimp [p]; omega,le_antisymm (Nat.sInf_le hmem) ?_⟩
  apply le_csInf ⟨q,hmem⟩
  rintro v ⟨hvp,hvprime⟩
  by_contra! hv
  obtain ⟨s,hs,hsm,hd⟩ := old v hv hvp
  have hd' := ((cat_congr hpt v).dvd_iff hsm).mpr hd
  rw [hpn] at hvprime
  have hsp : s < p := by have := Nat.le_of_dvd hm hsm; dsimp [p]; omega
  have hw : 0 < 10^(Nat.digits 10 v).length := by positivity
  have hvlt : s < cat (p+v) v := by
    dsimp [cat]
    have := Nat.le_mul_of_pos_right (p+v) hw
    omega
  exact (Nat.not_prime_of_dvd_of_lt hd' hs.two_le hvlt) hvprime

private theorem b_mem_range (n : ℕ) : b n ∈ Set.range c := by
  classical
  obtain ⟨j,hj,he⟩ := first_value n
  refine ⟨Nat.count (fun i => i ∈ firstIdx) j + 2, ?_⟩
  change b (Nat.nth (fun i => i ∈ firstIdx) (Nat.count (fun i => i ∈ firstIdx) j)) = b n
  rw [Nat.nth_count (p := fun i => i ∈ firstIdx) hj,he]

/-- Conditional coverage of every prime, including the two prepended entries. -/
theorem covers_primes (h : H2) {q : ℕ} (hq : q.Prime) : q ∈ Set.range c := by
  by_cases h2 : q = 2
  · exact ⟨0,h2.symm⟩
  by_cases h5 : q = 5
  · exact ⟨1,h5.symm⟩
  obtain ⟨n,_,hn⟩ := each_prime_is_least h hq h2 h5 0
  exact hn ▸ b_mem_range n

theorem main : H1 → H2 → OMA.R_oeis_a375552_R1.H2 := by
  intro total dickson
  refine Set.Subset.antisymm ?_ (fun _ hq => covers_primes dickson hq)
  rintro _ ⟨k,rfl⟩
  rcases k with _ | (_ | k)
  · exact Nat.prime_two
  · exact (by decide : Nat.Prime 5)
  · let n := Nat.nth (fun j => j ∈ firstIdx) k
    change (b n).Prime
    exact (Nat.sInf_mem (show {v : ℕ | v.Prime ∧
      (cat (Nat.nth Nat.Prime n + v) v).Prime}.Nonempty from total n)).1

end

end OMA.R_oeis_a375552_R1_H2_R1
