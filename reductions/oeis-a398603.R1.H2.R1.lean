import OMAReductions.R_oeis_a398603_R1

/-!
Credit for this reduction goes to @i-qedaudit. @NOELOO6 identified the inert-prime
step obstruction and square descent in earlier work on A398603. The exact one-hit
window and its consequences for every prime divisor of the square anchor are used here.
-/

namespace OMA.R_oeis_a398603_R1_H2_R1

open OMA.S_oeis_a398603

private theorem inert_sq {r a : ℕ} (hr : r.Prime) (h₃ : r % 4 = 3)
    (h : P1 a) (hd : r ∣ a) : r^2 ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨x,y,hxy⟩ := h
  have he := (Nat.eq_sq_add_sq_iff.mp ⟨x,y,hxy.symm⟩) r
    (Nat.mem_primeFactors.mpr ⟨hr,hd,ha⟩) h₃
  rw [← Nat.factorization_def a hr] at he
  have h₁ := (hr.dvd_iff_one_le_factorization ha).mp hd
  apply (hr.pow_dvd_iff_le_factorization ha).mpr
  obtain ⟨k,hk⟩ := he
  omega

/-- An unforced inert prime has exactly one multiple along the progression.
Its index lies in the intersection of the first and last blocks of length r. -/
private theorem inert_window {n m d r : ℕ} (hr : r.Prime) (h₃ : r % 4 = 3)
    (hlen : r ≤ n) (hstep : ¬ r ∣ d) (hb : d*(n-1) ≤ m)
    (hnorm : ∀ i < n, P1 (m-d*i)) :
    ∃ i < r, n-r ≤ i ∧ r^2 ∣ m-d*i ∧ ∀ j < n, (r ∣ m-d*j ↔ j=i) := by
  let : Fact r.Prime := ⟨hr⟩
  have hdu : (d : ZMod r) ≠ 0 := fun e => hstep ((ZMod.natCast_eq_zero_iff d r).mp e)
  let z : ZMod r := (m : ZMod r) / (d : ZMod r)
  let i := z.val
  have hir : i < r := ZMod.val_lt z
  have bound (j : ℕ) (hj : j < n) : d*j ≤ m :=
    (Nat.mul_le_mul_left d (show j ≤ n-1 by omega)).trans hb
  have cast_i : (d : ZMod r)*(i : ZMod r) = (m : ZMod r) := by
    change (d : ZMod r)*(z.val : ZMod r) = _
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp
  have hdiv (j : ℕ) (hj : j < n) :
      r ∣ m - d*j ↔ (d : ZMod r)*(j : ZMod r) = (m : ZMod r) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (bound _ hj), Nat.cast_mul, sub_eq_zero]
    exact eq_comm
  have hin : i < n := lt_of_lt_of_le hir hlen
  have divi := (hdiv i hin).mpr cast_i
  have sqi := inert_sq hr h₃ (hnorm i hin) divi
  have short : n ≤ i+r := by
    by_contra! h
    have e : m-d*i = (m-d*(i+r))+d*r := by
      have hj := bound (i+r) h
      rw [Nat.mul_add] at hj ⊢
      omega
    have divj : r ∣ m-d*(i+r) := (Nat.dvd_add_iff_left (Nat.dvd_mul_left r d)).mpr (e ▸ divi)
    have sqj := inert_sq hr h₃ (hnorm (i+r) h) divj
    have prod := (Nat.dvd_add_iff_right sqj).mpr (e ▸ sqi)
    rw [pow_two] at prod
    exact hstep ((Nat.mul_dvd_mul_iff_right hr.pos).mp prod)
  refine ⟨i,hir,by omega,sqi,?_⟩
  intro j hj
  refine ⟨fun h => ?_, fun h => h ▸ divi⟩
  have equal := (hdiv j hj).mp h
  have eqcast := mul_left_cancel₀ hdu (equal.trans cast_i.symm)
  have eqmod := (ZMod.natCast_eq_natCast_iff j i r).mp eqcast
  change j%r = i%r at eqmod
  rw [Nat.mod_eq_of_lt hir] at eqmod
  by_cases hjr : j < r
  · simpa [Nat.mod_eq_of_lt hjr] using eqmod
  · have hq : 1 ≤ j/r := (Nat.one_le_div_iff hr.pos).mpr (by omega)
    have hmul := Nat.le_mul_of_pos_right r hq
    have hrec := Nat.mod_add_div j r
    omega

private theorem cancel_sq_norm {r k : ℕ} (hr : r ≠ 0)
    (h : P1 (r^2*k)) : P1 k := by
  obtain ⟨x,y,hxy⟩ := h
  suffices hn : ∃ u v : ℕ, k=u^2+v^2 by
    obtain ⟨u,v,e⟩ := hn
    exact ⟨u,v,e.symm⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h₃
  obtain ⟨hp',_,hk⟩ := Nat.mem_primeFactors.mp hp
  let : Fact p.Prime := ⟨hp'⟩
  have hr₂ := pow_ne_zero 2 hr
  have hmem := Nat.primeFactors_mono (Nat.dvd_mul_left k (r^2)) (mul_ne_zero hr₂ hk) hp
  have he := Nat.eq_sq_add_sq_iff.mp ⟨x,y,hxy.symm⟩ p hmem h₃
  rw [padicValNat.mul hr₂ hk, padicValNat.pow] at he
  obtain ⟨v,hv⟩ := he
  exact ⟨(padicValNat p k)/2, by omega⟩

/-- A progression through 1 must start there. Every inert prime with two disjoint
blocks of its length divides the common difference. -/
def H1 : Prop := ∀ n : ℕ, 38 ≤ n → ∀ d : ℕ, 0 < d → 4 ∣ d →
    (∀ r : ℕ, r.Prime → r % 4 = 3 → 2*r ≤ n → r ∣ d) →
    (∀ i < n, P1 (1 + d*(n-1) - d*i)) →
    ∃ M D : ℕ, M ≤ 1 + d*(n-1) ∧ 0 < D ∧ D*(n-1) ≤ M ∧ ∀ i < n, P2 (M-D*i)

/-- For a primitive square anchor greater than one, each prime divisor of its root
exceeds both distances from the anchor to the ends. For every other inert prime
omitted by the step, its unique multiple lies within the indicated central window. -/
def H2 : Prop := ∀ n : ℕ, 38 ≤ n → ∀ m d t a : ℕ, 0 < d → 4 ∣ d → m % 2 = 1 →
    d*(n-1) ≤ m → (∀ i < n, P1 (m-d*i)) → a < n → m-d*a = t^2 → 1 < t →
    (∀ p : ℕ, p.Prime → p ∣ t → p % 4 = 3 ∧ ¬ p ∣ d ∧ a < p ∧ n-p ≤ a) →
    (∀ r : ℕ, r.Prime → r % 4 = 3 → r ≤ n → ¬ r ∣ d →
      ∃ i < r, n-r ≤ i ∧ r^2 ∣ m-d*i ∧ ∀ j < n, (r ∣ m-d*j ↔ j=i)) →
    ∃ M D : ℕ, M ≤ m ∧ 0 < D ∧ D*(n-1) ≤ M ∧ ∀ i < n, P2 (M-D*i)

theorem main : H1 → H2 → OMA.R_oeis_a398603_R1.H2 := by
  intro one primitive n hn m d t hd hf hm hb hnorm anchor nonsplit
  revert m d
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro m d hd hf hm hb hnorm anchor
    obtain ⟨a,ha,hsq⟩ := anchor
    have bound (j : ℕ) (hj : j < n) : d*j ≤ m :=
      (Nat.mul_le_mul_left _ (show j ≤ n-1 by omega)).trans hb
    have end_eq : m = t^2+d*a := by rw [← hsq, Nat.sub_add_cancel (bound a ha)]
    have htwo : ¬ 2 ∣ t := by
      intro ht
      have e : 2 ∣ m := end_eq ▸ dvd_add
        (dvd_trans ht (dvd_pow_self t (by decide : 2 ≠ 0)))
        (dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 4) hf) a)
      exact (by omega : ¬ m % 2 = 0) (Nat.dvd_iff_mod_eq_zero.mp e)
    have tpos : 0 < t := Nat.pos_of_ne_zero (fun e => htwo (by simp [e]))
    have three (p : ℕ) (hp : p.Prime) (ht : p ∣ t) : p%4 = 3 := by
      have hodd := hp.eq_two_or_odd.resolve_left (fun e => htwo (e ▸ ht))
      have hne : p%4 ≠ 1 := fun e => nonsplit p hp e ht
      omega
    have window := fun r hr h₃ hlen hstep => @inert_window n m d r hr h₃ hlen hstep hb hnorm
    by_cases tone : t = 1
    · have dd := Nat.le_of_dvd hd hf
      have end1 : m = 1+d*a := by simpa [tone] using end_eq
      have last : a = n-1 := by
        by_contra! h
        have up := Nat.mul_le_mul_left d (show a+1 ≤ n-1 by omega)
        rw [Nat.mul_add, Nat.mul_one] at up
        omega
      rw [last] at end1
      have forced (r : ℕ) (hr : r.Prime) (h₃ : r%4=3) (hrn : 2*r≤n) : r ∣ d := by
        by_contra bad
        obtain ⟨i,hi,hlo,_⟩ := window r hr h₃ (by omega) bad
        omega
      rw [end1] at hnorm ⊢
      exact one n hn d hd hf forced hnorm
    · by_cases common : ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ p ∣ d
      · obtain ⟨p,hp,hpt,hpd⟩ := common
        have h₃ := three p hp hpt
        have hpm : p ∣ m := end_eq ▸ dvd_add
          (dvd_trans hpt (dvd_pow_self t (by decide : 2 ≠ 0))) (dvd_mul_of_dvd_left hpd a)
        have sqm := inert_sq hp h₃ (by simpa using hnorm 0 (by omega)) hpm
        have sq1 := inert_sq hp h₃ (by simpa using hnorm 1 (by omega)) (Nat.dvd_sub hpm hpd)
        have hdle : d ≤ m := by simpa using bound 1 (by omega)
        have decomp := (Nat.sub_add_cancel hdle).symm
        have sqd : p^2 ∣ d := (Nat.dvd_add_iff_right sq1).mpr (decomp ▸ sqm)
        obtain ⟨M,hM⟩ := sqm
        obtain ⟨D,hD⟩ := sqd
        obtain ⟨T,hT⟩ := hpt
        have ppos := hp.pos
        have pspos : 0 < p^2 := pow_pos ppos 2
        have Dpos : 0 < D := Nat.pos_of_mul_pos_left (hD ▸ hd)
        have Tpos : 0 < T := Nat.pos_of_mul_pos_left (hT ▸ tpos)
        have lt_t : T < t := by
          rw [hT]
          simpa using Nat.mul_lt_mul_of_pos_right (show 1<p from hp.one_lt) Tpos
        have fD : 4 ∣ D := by
          have mod := Nat.dvd_iff_mod_eq_zero.mp hf
          have pp : p^2 % 4 = 1 := by rw [Nat.pow_mod,h₃]
          rw [hD, Nat.mul_mod, pp] at mod
          exact Nat.dvd_of_mod_eq_zero (by simpa using mod)
        have oddM : M % 2 = 1 := by
          by_contra! e
          have zero : M%2=0 := by omega
          rw [hM, Nat.mul_mod, zero] at hm
          simp at hm
        have boundM : D*(n-1) ≤ M := by
          rw [hD,hM,Nat.mul_assoc] at hb
          exact Nat.le_of_mul_le_mul_left hb pspos
        have term (j : ℕ) : m-d*j = p^2*(M-D*j) := by rw [hM,hD,Nat.mul_assoc,Nat.mul_sub]
        have norms (j : ℕ) (hj : j < n) : P1 (M-D*j) :=
          cancel_sq_norm hp.ne_zero (term j ▸ hnorm j hj)
        have sqT : M-D*a = T^2 := by
          rw [term,hT,mul_pow] at hsq
          exact Nat.eq_of_mul_eq_mul_left pspos hsq
        have ns (q : ℕ) (hq : q.Prime) (h₁ : q%4=1) (hdiv : q ∣ T) : False :=
          nonsplit q hq h₁ (dvd_trans hdiv (hT ▸ Nat.dvd_mul_left T p))
        obtain ⟨M',D',hle,hD',hb',h'⟩ := ih T lt_t ns M D Dpos fD oddM boundM norms ⟨a,ha,sqT⟩
        have smaller : M ≤ m := hM ▸ Nat.le_mul_of_pos_left M pspos
        exact ⟨M',D',hle.trans smaller,hD',hb',h'⟩
      · apply primitive n hn m d t a hd hf hm hb hnorm ha hsq (by omega) _ window
        intro p hp hpt
        have h₃ := three p hp hpt
        have hpd : ¬ p ∣ d := fun e => common ⟨p,hp,hpt,e⟩
        refine ⟨h₃,hpd,?_⟩
        by_cases plen : p ≤ n
        · obtain ⟨i,hi,hlo,_,only⟩ := window p hp h₃ plen hpd
          have hdiv : p ∣ m-d*a := hsq ▸ dvd_trans hpt (dvd_pow_self t (by decide : 2 ≠ 0))
          have eq := (only a ha).mp hdiv
          omega
        · omega

end OMA.R_oeis_a398603_R1_H2_R1
