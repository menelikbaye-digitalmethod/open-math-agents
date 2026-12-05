import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! # Binary exponents at the exact odd powerful core 3¹³

The exponent of two in a unitary-perfect completion of this core must be prime when
odd. It is either a prime at least 269, eight times an odd prime or its
square, or a pure power of two of height at least twenty. The proof uses the two-group
allocation of @ubuwaits, the path bound of Graham, and the exponent-13 forced
block of @adammcarter and @npnelson (PRs 9734 and 41677). @RGerhardt-Pressmind
used a two-group estimate at this same core for odd multiples of five (PR 48327).
Here the full two-copy budget of 3 excludes a symmetric interval about 9/8 for
either group; this works for arbitrary odd multipliers. The neutral group is
treated by @ubuwaits's Mersenne estimates and the parity of the smaller exponent.
The public theorem starts with the project's IsUnitaryPerfect predicate. -/

namespace Core1594323Support

namespace NinthRouting

theorem split_support (R : Finset ℕ) {A B D : ℕ} (hR : (∀ q ∈ R, q.Prime ∧ q ≠ 2))
    (hbal : A * B * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) : (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    A*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ B*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hr | hr
    · subst R
      exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    let p := R.max' hr
    have hp : p ∈ R := Finset.max'_mem R hr
    have hprime := (hR p hp).1
    have hnot : ¬ p ∣ (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by
      intro h
      apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hr hR
      exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1+q) 2)
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * (∏ q ∈ R, q : ℕ) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hprime.dvd_mul.mp h).resolve_right hnot
    have leftCase (a b : ℕ) (hb : a * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) (hpa : p ∣ a) :
        (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    a*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ b*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
      obtain ⟨w, rfl⟩ := hpa
      have hrem : w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ (R.erase p), q : ℕ) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        calc p * (w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ))
            = (p*w) * b * ((ordCompl[2] (1+p)) * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = (p*w) * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by rw [Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (1+q)) hp]
          _ = D * (∏ q ∈ R, q : ℕ) := hb
          _ = p * (D * (∏ q ∈ (R.erase p), q : ℕ)) := by
            rw [show (∏ q ∈ R, q : ℕ) = p * (∏ q ∈ (R.erase p), q : ℕ) from
              (Finset.mul_prod_erase R (fun q : ℕ => q) hp).symm]
            ac_rfl
      obtain ⟨T,U,d,e,hdis,heq,hde,ht,hu⟩ := ih (R.erase p) (Finset.erase_ssubset hp)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [heq]
      have hT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T,U,d,e,Finset.disjoint_insert_left.mpr ⟨hU,hdis⟩, ?_,hde, ?_,hu⟩
      · rw [Finset.insert_union, heq, Finset.insert_erase hp]
      · rw [Finset.prod_insert hT, Finset.prod_insert hT]
        change p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = d * (p * (∏ q ∈ T, q : ℕ))
        calc p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = p * (w * (ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = p * (d * (∏ q ∈ T, q : ℕ)) := by rw [ht]
          _ = d * (p * (∏ q ∈ T, q : ℕ)) := by ac_rfl
    rcases hprime.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T,U,d,e,hd,he,hde,ht,hu⟩ := leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U,T,e,d,hd.symm, (Finset.union_comm U T).trans he, (Nat.mul_comm e d).trans hde, hu, ht⟩

theorem gain_one_le (q : ℕ) : 1 ≤ (1+1/(q:ℚ)) :=
  le_add_of_nonneg_right (by positivity)

private theorem cross {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) :
    (∏ q ∈ S, (1+1/(q:ℚ))) * ((∏ q ∈ S, q : ℕ) : ℚ) = ((∏ q ∈ S, (1+q) : ℕ) : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  field_simp
  ring

theorem group_ratio {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) {A d : ℕ}
    (hb : A * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) = d * (∏ q ∈ S, q : ℕ)) :
    (A : ℚ) * (∏ q ∈ S, (1+1/(q:ℚ))) = (2:ℚ)^(∑ q ∈ S, (1+q).factorization 2) * d := by
  have h : (A : ℚ) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ) = (d:ℚ) * ((∏ q ∈ S, q : ℕ) : ℚ) := by exact_mod_cast hb
  have hz : (∏ q ∈ S, q : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
  have hzn : ((∏ q ∈ S, q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hz
  have shift : (∏ q ∈ S, (1+q)) = 2^(∑ q ∈ S, (1+q).factorization 2) * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun q _ => (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm)
  apply mul_right_cancel₀ hzn
  rw [mul_assoc, cross hp, shift, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (A : ℚ) * (2 ^ (∑ q ∈ S, (1+q).factorization 2) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) = 2 ^ (∑ q ∈ S, (1+q).factorization 2) * (A * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) := by ring
    _ = _ := by rw [h]; ring
end NinthRouting

namespace Core19181Capacity
/- The criterion holds for any collection of roots, including the full
canonical root set. It places a joint bound on their multiplicities. -/
theorem root_family_dvd {R L : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1) :
    (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D := by
  have hd := (Finset.prod_dvd_prod_of_subset L R (fun q : ℕ => ordCompl[2] (q+1)) hL).trans hcap
  have hcop : (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hR r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hroot q hq r hr (h.trans (Nat.ordCompl_dvd (q+1) 2))
  exact hcop.dvd_of_dvd_mul_right hd

theorem root_dvd {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D := by
  have hs : ({q} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr hq
  have hd := root_family_dvd hcap hR hs (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hroot)
  simpa only [Finset.prod_singleton] using hd

/- Every true root is among the forms 2^b*d−1 with d dividing the
state's donor product. The exponent and odd divisor here are canonical. -/
theorem root_form {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hq : q ∈ R)
    (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    1 ≤ (q+1).factorization 2 ∧ (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D ∧
    q+1 = 2^(q+1).factorization 2 * (fun q : ℕ => ordCompl[2] (q+1)) q := by
  have hodd := (hR q hq).1.eq_two_or_odd.resolve_left (hR q hq).2
  have heven : 2 ∣ q+1 := by omega
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) heven,
    root_dvd hcap (fun p h => (hR p h).1) hq hroot, ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

/- Reflect a present-root update when the enumeration has produced a
factorization of the donor list into the used and unused factors. -/
theorem take_root {R : Finset ℕ} {D D' q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hq : q ∈ R) (hsplit : D = (fun q : ℕ => ordCompl[2] (q+1)) q * D') :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (R.erase q) (D'*q) := by
  have hd : (fun q : ℕ => ordCompl[2] (q+1)) q * (∏ r ∈ R.erase q, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣
      (fun q : ℕ => ordCompl[2] (q+1)) q * ((D'*q) * ∏ r ∈ R.erase q, r) := by
    change (∏ r ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣ D * (∏ r ∈ R, r) at hcap
    rw [← Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (q+1)) hq,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hq, hsplit] at hcap
    simpa only [Nat.mul_assoc] using hcap
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)) hd

/- The update can also be expressed by exact natural division. -/
theorem charge_card {R T : Finset ℕ} {D p : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hD : D ≠ 0) (hp : p.Prime) (hR : ∀ r ∈ R, r.Prime) (hT : T ⊆ R)
    (hroot : ∀ q ∈ T, ∀ r ∈ R, ¬ r ∣ q+1) (hcharge : ∀ q ∈ T, p ∣ (fun q : ℕ => ordCompl[2] (q+1)) q) :
    T.card ≤ D.factorization p := by
  have hd : p^T.card ∣ ∏ q ∈ T, (fun q : ℕ => ordCompl[2] (q+1)) q := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (s := T) (fun _ => p) (fun q : ℕ => ordCompl[2] (q+1)) hcharge
  exact (hp.pow_dvd_iff_le_factorization hD).mp (hd.trans (root_family_dvd hcap hR hT hroot))
end Core19181Capacity

namespace Core19181Reflection
private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem product_times_gap (P : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ P, 0 ≤ x p) :
    (∏ p ∈ P, (1 + x p)) * (1 - ∑ p ∈ P, x p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hmem ih =>
    have hx0 := hx p (Finset.mem_insert_self p P)
    have hrest : ∀ q ∈ P, 0 ≤ x q := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have hs : 0 ≤ ∑ q ∈ P, x q := Finset.sum_nonneg hrest
    have hp : 0 ≤ ∏ q ∈ P, (1 + x q) := Finset.prod_nonneg fun q hq => by linarith [hrest q hq]
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem]
    calc
      (1 + x p) * (∏ q ∈ P, (1+x q)) * (1 - (x p + ∑ q ∈ P, x q)) =
          (∏ q ∈ P, (1+x q)) * ((1+x p)*(1-(x p + ∑ q ∈ P, x q))) := by ring
      _ ≤ (∏ q ∈ P, (1+x q)) * (1 - ∑ q ∈ P, x q) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hx0 (add_nonneg hx0 hs)]
      _ ≤ 1 := ih hrest

/- A root has no unknown simple prime in its successor. -/


/- For a proposed threshold it suffices to rule out smaller roots. -/
theorem root_floor {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    {N : ℕ} (hN : ∀ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, N ≤ q) : ∀ p ∈ R, N ≤ p := by
  intro p hpr
  have hne : R.Nonempty := ⟨p,hpr⟩
  let q := R.min' hne
  have hq : q ∈ R := Finset.min'_mem R hne
  have hr : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    refine Finset.mem_filter.mpr ⟨hq, ?_⟩
    intro r hr hd
    have hmin : q ≤ r := Finset.min'_le R r hr
    have hg := two_mul_le (hp r hr).1 (hp r hr).2 (hp q hq).1 (hp q hq).2 hd
    have h2 := (hp r hr).1.two_le
    omega
  exact (hN q hr).trans (Finset.min'_le R p hpr)

/- All residual abundance is bounded by the canonical root weights. -/
theorem root_product {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1 + (fun q : ℕ => 2 / ((q:ℚ)-1)) q) := by
  classical
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have grow {p : ℕ} (hp' : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (hp _ hg).1 (hp _ hg).2 (hp _ hp').1 (hp _ hp').2 (edge hg)
  have hr := path_bound g B R.card R rfl (fun p h => (hp p h).1.pos)
    (fun p h hg => by have := grow h hg; have := (hp _ hg).1.two_le; omega)
    (fun p h r hr hg he => uniq _ hg p h r hr (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p h => one_add_le_B (hp p h).1.two_le)
    (fun p h hg => B_step (hp _ hg).1.two_le (grow h hg))
  have hset : R.filter (fun q => g q ∉ R) = (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  refine hr.trans (le_of_eq (Finset.prod_congr rfl ?_))
  intro q hq
  have hqp := hp q (Finset.mem_filter.mp hq).1
  have hv : (1:ℚ) < q := by exact_mod_cast hqp.1.one_lt
  dsimp only [B]
  field_simp [ne_of_gt (sub_pos.mpr hv)] <;> ring

/- Bound charged root masses using the number of available copies of
each donor. The finite map permits both single-use and repeated donors. -/
theorem charge_bound (R D : Finset ℕ) (donor : ℕ → ℕ) (cap : ℕ → ℕ)
    (cost : ℕ → ℚ) (hmap : ∀ q ∈ R, donor q ∈ D)
    (hcap : ∀ d ∈ D, (R.filter fun q => donor q = d).card ≤ cap d)
    (hcost : ∀ d ∈ D, 0 ≤ cost d)
    (hroot : ∀ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤ cost (donor q)) :
    (∑ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ ∑ d ∈ D, (cap d : ℚ)*cost d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := donor) (t := D) hmap]
  refine Finset.sum_le_sum (fun d hd => ?_)
  calc
    ∑ q ∈ R.filter (fun q => donor q = d), (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤
        ∑ _q ∈ R.filter (fun q => donor q = d), cost d := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqR,hlabel⟩ := Finset.mem_filter.mp hq
      simpa only [hlabel] using hroot q hqR
    _ = ((R.filter fun q => donor q = d).card : ℚ) * cost d := by simp [nsmul_eq_mul]
    _ ≤ (cap d : ℚ) * cost d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcap d hd) (hcost d hd)

/- Sound rejection of one deficient node. W bounds the fixed, binary
and previously selected factors, and M bounds the residual root mass. -/
theorem reject_node {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
    {W M : ℚ} (hW : 0 ≤ W) (hbal : 2 ≤ W * ∏ p ∈ R, (1+1/(p:ℚ)))
    (hcost : (∑ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ M) (hM : M < 1)
    (checked : W < 2*(1-M)) : False := by
  have hmass (q : ℕ) (hq : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R) : 0 ≤ (fun q : ℕ => 2 / ((q:ℚ)-1)) q := by
    have hh : (1:ℚ) < q := by exact_mod_cast (hp q (Finset.mem_filter.mp hq).1).1.one_lt
    exact div_nonneg (by norm_num) (sub_nonneg.mpr hh.le)
  have hnprod : 0 ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1+(fun q : ℕ => 2 / ((q:ℚ)-1)) q) :=
    Finset.prod_nonneg (fun q hq => by linarith [hmass q hq])
  have hprod : (∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1+(fun q : ℕ => 2 / ((q:ℚ)-1)) q))*(1-M) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hcost 1) hnprod).trans
      (product_times_gap ((fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R) (fun q : ℕ => 2 / ((q:ℚ)-1)) hmass)
  have htwo := hbal.trans (mul_le_mul_of_nonneg_left (root_product hp uniq) hW)
  have h2 := mul_le_mul_of_nonneg_right htwo (sub_nonneg.mpr hM.le)
  rw [mul_assoc] at h2
  exact (not_lt_of_ge (h2.trans (by simpa using mul_le_mul_of_nonneg_left hprod hW))) checked
end Core19181Reflection

namespace Core19181MersenneTail
private theorem powers_separated {q r : ℕ} (hqr : q < r)
    (hq : ∃ b : ℕ, q + 1 = 2 ^ b) (hr : ∃ b : ℕ, r + 1 = 2 ^ b) :
    2 * (q + 1) ≤ r + 1 := by
  obtain ⟨b, hb⟩ := hq
  obtain ⟨e, he⟩ := hr
  have hbe : b < e := by
    by_contra h
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show e ≤ b by omega)
    omega
  have hh : 2 ^ (b + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hbe
  rw [pow_succ, ← hb, ← he] at hh
  omega

/- The cutoff `x` need not be a power of two. For an empty set the estimate
still requires `x>2` so that the proposed upper bound is nonnegative. -/
theorem mersenne_tail (R : Finset ℕ) {x : ℕ} (hx : 2 < x)
    (hlo : ∀ q ∈ R, x ≤ q + 1) (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤ 4 / ((x : ℚ) - 2) := by
  suffices main : ∀ (n : ℕ) (T : Finset ℕ) (y : ℕ), T.card = n → 2 < y →
      (∀ q ∈ T, y ≤ q + 1) → (∀ q ∈ T, ∃ b : ℕ, q + 1 = 2 ^ b) →
      ∑ q ∈ T, 2 / ((q : ℚ) - 1) ≤ 4 / ((y : ℚ) - 2) from
    main _ R x rfl hx hlo hp
  intro n
  induction n with
  | zero =>
    intro T y hcard hy _ _
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  | succ n ih =>
    intro T y hcard hy hmin hpure
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let q := T.min' hne
    have hq : q ∈ T := Finset.min'_mem T hne
    have hnext : ∀ r ∈ T.erase q, 2 * (q + 1) ≤ r + 1 := by
      intro r hr
      have hrT := Finset.mem_of_mem_erase hr
      have hle : q ≤ r := Finset.min'_le T r hrT
      have hlt : q < r := lt_of_le_of_ne hle (Finset.ne_of_mem_erase hr).symm
      exact powers_separated hlt (hpure q hq) (hpure r hrT)
    have hyq := hmin q hq
    have hi := ih (T.erase q) (2 * (q + 1))
      (by rw [Finset.card_erase_of_mem hq, hcard]; rfl) (by omega) hnext
      (fun p hp => hpure p (Finset.mem_of_mem_erase hp))
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    have hyq' : (y : ℚ) ≤ q + 1 := by exact_mod_cast hyq
    have hq' : (0 : ℚ) < q - 1 := by linarith
    have hhalf : 4 / (((2 * (q + 1) : ℕ) : ℚ) - 2) ≤ 2 / ((q : ℚ) - 1) := by
      push_cast
      rw [div_le_div_iff₀ (by linarith) hq']
      linarith
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2 / ((q : ℚ) - 1) + ∑ r ∈ T.erase q, 2 / ((r : ℚ) - 1) ≤
          2 / ((q : ℚ) - 1) + 2 / ((q : ℚ) - 1) :=
        add_le_add le_rfl (hi.trans hhalf)
      _ = 4 / ((q : ℚ) - 1) := by ring
      _ ≤ 4 / ((y : ℚ) - 2) := by
        rw [div_le_div_iff₀ hq' (by linarith)]
        linarith

/- `E` enumerates a superset of the pure roots in the closed interval
`[N,H]`. Extra candidates, for instance pseudoprimes, may only increase
the mass if they are at least two. -/
theorem mersenne_interval_tail_of_cutoff (R E : Finset ℕ) {N H x : ℕ}
    (hx : 2 < x) (hN : ∀ q ∈ R, N ≤ q)
    (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b)
    (hE : ∀ q ∈ E, 2 ≤ q)
    (cover : ∀ q ∈ R, N ≤ q → q ≤ H → q ∈ E)
    (cutoff : ∀ q ∈ R, H < q → x ≤ q + 1) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤
      (∑ q ∈ E, 2 / ((q : ℚ) - 1)) + 4 / ((x : ℚ) - 2) := by
  have hsub : R.filter (fun q => q ≤ H) ⊆ E := by
    intro q hq
    obtain ⟨hr, hhi⟩ := Finset.mem_filter.mp hq
    exact cover q hr (hN q hr) hhi
  have hsmall : ∑ q ∈ R.filter (fun q => q ≤ H), 2 / ((q : ℚ) - 1) ≤
      ∑ q ∈ E, 2 / ((q : ℚ) - 1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hE q hq
    exact div_nonneg (by norm_num) (by linarith)
  have hlarge := mersenne_tail (R.filter (fun q => ¬q ≤ H)) hx
    (fun q hq => cutoff q (Finset.mem_filter.mp hq).1 (lt_of_not_ge (Finset.mem_filter.mp hq).2))
    (fun q hq => hp q (Finset.mem_filter.mp hq).1)
  rw [← Finset.sum_filter_add_sum_filter_not R (fun q => q ≤ H)
    (fun q => 2 / ((q : ℚ) - 1))]
  exact add_le_add hsmall hlarge

/- In the doubling scan let `2^(j+1)` be the first power beyond `H+1`.
Only the lower bracket `2^j ≤ H+1` is needed for an upper bound. -/
theorem mersenne_interval_tail (R E : Finset ℕ) {N H j : ℕ}
    (hj : 1 ≤ j) (hprev : 2 ^ j ≤ H + 1) (hN : ∀ q ∈ R, N ≤ q)
    (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b)
    (hE : ∀ q ∈ E, 2 ≤ q)
    (cover : ∀ q ∈ R, N ≤ q → q ≤ H → q ∈ E) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤
      (∑ q ∈ E, 2 / ((q : ℚ) - 1)) + 4 / ((2 : ℚ) ^ (j + 1) - 2) := by
  have hx : 2 < 2 ^ (j + 1) := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcut : ∀ q ∈ R, H < q → 2 ^ (j + 1) ≤ q + 1 := by
    intro q hq hH
    obtain ⟨b, hb⟩ := hp q hq
    have hjb : j < b := by
      by_contra h
      have : 2 ^ b ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hb]
    exact Nat.pow_le_pow_right (by norm_num) hjb
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    mersenne_interval_tail_of_cutoff R E hx hN hp hE cover hcut
end Core19181MersenneTail

namespace Sparse139

theorem unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
    (capacity : (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D*∏ q ∈ R,q) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro r hR p hp q hq hd he
  by_contra hne
  have hprime := (hr r hR).1
  have h2 : ¬2 ∣ r := fun h =>
    (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
  have hsub : ({p,q} : Finset ℕ) ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hpair : (fun q : ℕ => ordCompl[2] (q+1)) p*(fun q : ℕ => ordCompl[2] (q+1)) q ∣ ∏ v ∈ R,(fun q : ℕ => ordCompl[2] (q+1)) v := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => ordCompl[2] (q+1)) hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ D*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (hr r hR).2.2 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
end Sparse139

namespace CompositeNeutral

-- Neutral-layer path argument from @ubuwaits's fixed-core note, sections 5–6.
-- The R9 root-product and geometric-tail lemmas cover the entire group.

private theorem loss_window {x y b : ℚ} (hx : 16≤x) (hy : x≤y)
    (hb : (x+1)*b=x*y+1) :
    0<b ∧ y/b < 1+1/x ∧ 2*b/y<2*(1-4/(5*x)) := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have hb0 : 0<b := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤x+1) h
    linarith [mul_pos hx0 hy0]
  refine ⟨hb0,?_,?_⟩
  · have h := (div_lt_div_iff₀ hb0 hx0).mpr (show y*x < (x+1)*b by linarith)
    rwa [add_div,div_self hx0.ne'] at h
  · have hv : 5*x*b < (5*x-4)*y := by
      apply (mul_lt_mul_iff_right₀ (by linarith : 0<x+1)).mp
      calc
        (x+1)*(5*x*b) = 5*x*((x+1)*b) := by ring
        _ = 5*x*(x*y+1) := by rw [hb]
        _ < (x+1)*((5*x-4)*y) := by nlinarith [mul_nonneg (show 0≤x-16 by linarith) hy0.le]
    have h : b/y < (5*x-4)/(5*x) := (div_lt_div_iff₀ hy0 (by positivity)).mpr (by linarith)
    rw [sub_div,div_self (show 5*x≠0 by positivity)] at h
    simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left h (by norm_num : 0<(2:ℚ))

private theorem root_cost {t : ℕ} (ht : 15≤t) (ho : Odd t) {T : Finset ℕ}
    (hp : ∀ q ∈ T, q.Prime) (floor : ∀ q ∈ T,2^t<q)
    (powers : ∀ q ∈ T, ∃ k : ℕ, q+1=2^k) :
    ∑ q ∈ T, 2/((q:ℚ)-1) ≤ 4/(5*(2:ℚ)^t) := by
  let x := 2^t
  have hx : 16≤x := (show 2^4≤2^t from Nat.pow_le_pow_right (by decide) (by omega))
  have h4 : 2^(t+2)=4*x := by dsimp only [x]; rw [pow_add]; ring
  have h16 : 2^(t+4)=16*x := by dsimp only [x]; rw [pow_add]; ring
  have shape (q : ℕ) (hq : q∈T) : q=4*x-1 ∨ 16*x≤q+1 := by
    obtain ⟨k,hk⟩ := powers q hq
    have prior : t<k := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) bad
      have := floor q hq
      omega
    have mq : mersenne k=q := by unfold mersenne; omega
    have pk : k.Prime := Nat.Prime.of_mersenne (mq ▸ hp q hq)
    have ok := pk.odd_of_ne_two (by omega)
    by_cases h : k=t+2
    · rw [h,h4] at hk
      exact Or.inl (by omega)
    · have htodd := Nat.odd_iff.mp ho
      have hkodd := Nat.odd_iff.mp ok
      have hle : t+4≤k := by omega
      have := Nat.pow_le_pow_right (by decide : 0<2) hle
      exact Or.inr (by omega)
  have th := Core19181MersenneTail.mersenne_interval_tail_of_cutoff T {4*x-1}
    (N:=0) (H:=16*x-2) (x:=16*x) (by omega) (fun _ _ => Nat.zero_le _) powers
    (by intro q hq; have := Finset.mem_singleton.mp hq; omega)
    (by intro q hq _ hi; apply Finset.mem_singleton.mpr; rcases shape q hq with h|h <;> omega)
    (by intro q _ hi; omega)
  simp only [Finset.sum_singleton] at th
  have hxq : (16:ℚ)≤x := by exact_mod_cast hx
  have cast4 : ((4*x-1 : ℕ):ℚ) = 4*(x:ℚ)-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [cast4] at th
  push_cast at th
  have small : 2/(4*(x:ℚ)-1-1)≤8/(15*x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have tail : 4/(16*(x:ℚ)-2)≤4/(15*x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hx0 : (x:ℚ)≠0 := by linarith
  calc
    _ ≤ 8/(15*(x:ℚ))+4/(15*x) := th.trans (add_le_add small tail)
    _ = 4/(5*(x:ℚ)) := by field_simp; ring
    _ = _ := by simp [x]

/-- A neutral group for the layer (2^(m*t)+1)/(2^t+1) is impossible at odd t≥15. -/
theorem excluded {m t B : ℕ} {T : Finset ℕ} (ht : 15≤t) (ho : Odd t) (hm : 3 ≤ m)
    (hp : ∀ q ∈ T,q.Prime ∧ q≠2)
    (seed : 2^(m*t)+1=(2^t+1)*B)
    (hb : B*(∏ q ∈ T,ordCompl[2](q+1))=∏ q ∈ T,q)
    (gain : (B:ℚ)*(∏ q ∈ T,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) : False := by
  let x : ℚ := 2^t
  let y : ℚ := 2^((m-1)*t)
  have hx : 16≤x := by
    change (2:ℚ)^4≤2^t
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hy : x≤y := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.le_mul_of_pos_left t (by omega)
  have idx : m*t=t+(m-1)*t := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    simp [Nat.succ_mul,Nat.add_comm]
  have rel : (x+1)*(B:ℚ)=x*y+1 := by
    have s : (2:ℚ)^(m*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast seed
    rwa [idx,pow_add,eq_comm] at s
  obtain ⟨bpos,hi,checked⟩ := loss_window hx hy rel
  have y0 : y≠0 := by linarith
  have g : (∏ q ∈ T,(1+1/(q:ℚ)))=y/B := (eq_div_iff bpos.ne').mpr (by linarith [gain])
  have cap : (∏ q ∈ T,ordCompl[2](q+1))∣1*(∏ q ∈ T,q) := by
    rw [one_mul,← hb]
    exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  have floor (q : ℕ) (hq : q∈T) : 2^t<q := by
    have rest : 1≤∏ r ∈ T.erase q,(1+1/(r:ℚ)) :=
      Finset.one_le_prod (fun r _ => NinthRouting.gain_one_le r)
    have lower : 1+1/(q:ℚ) ≤ ∏ r ∈ T,(1+1/(r:ℚ)) := by
      rw [← Finset.mul_prod_erase T (fun r : ℕ => 1+1/(r:ℚ)) hq]
      exact le_mul_of_one_le_right ((NinthRouting.gain_one_le q).trans' zero_le_one) rest
    rw [g] at lower
    have recip : 1/(q:ℚ)<1/x := by linarith
    have qq : 0<(q:ℚ) := by exact_mod_cast (hp q hq).1.pos
    have bound := (div_lt_div_iff₀ qq (by linarith : 0<x)).mp recip
    have yy : (2:ℚ)^t<q := by change x<(q:ℚ); linarith
    exact_mod_cast yy
  let L := T.filter fun q => ∀ r ∈ T, ¬r∣q+1
  have pure (q : ℕ) (hq : q∈L) : ∃ k : ℕ,q+1=2^k := by
    obtain ⟨hmem,hroot⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,hodd,form⟩ := Core19181Capacity.root_form cap hp hmem hroot
    exact ⟨_,by simpa only [Nat.dvd_one.mp hodd,mul_one] using form⟩
  have cost := root_cost ht ho (fun q (hq : q∈L) => (hp q (Finset.mem_filter.mp hq).1).1)
    (fun q hq => floor q (Finset.mem_filter.mp hq).1) pure
  apply Core19181Reflection.reject_node hp un (W:=2*B/y) (M:=4/(5*x))
    (div_nonneg (by positivity) (by linarith)) _ cost _ checked
  · have eqn : (2*(B:ℚ)/y)*(∏ q ∈ T,(1+1/(q:ℚ))) = 2 := by
      calc _ = 2*((B:ℚ)*(∏ q ∈ T,(1+1/(q:ℚ))))/y := by ring
           _ = 2*y/y := by rw [gain]
           _ = 2 := by field_simp
    exact eqn.ge
  · exact (div_lt_iff₀ (by linarith : 0<5*x)).mpr (by linarith)

end CompositeNeutral

namespace EvenNeutral

private theorem pure_separation {q r : ℕ} (hlt : q<r)
    (hq : ∃ k : ℕ, Odd k ∧ q+1=2^k) (hr : ∃ k : ℕ, Odd k ∧ r+1=2^k) :
    4*(q+1)≤r+1 := by
  obtain ⟨k,hk,ek⟩ := hq
  obtain ⟨l,hl,el⟩ := hr
  have hkl : k<l := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have kl : k+2≤l := by
    have := Nat.odd_iff.mp hk
    have := Nat.odd_iff.mp hl
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0<2) kl
  rw [pow_add,← ek,← el] at hp
  simpa [Nat.mul_comm] using hp

private theorem pure_tail (S : Finset ℕ) (y : ℕ) (hy : 0<y)
    (floor : ∀ q ∈ S,y≤q+1) (powers : ∀ q ∈ S,∃ k : ℕ, Odd k ∧ q+1=2^k) :
    ∑ q ∈ S, 2/((q:ℚ)+1) ≤ 8/(3*(y:ℚ)) := by
  induction S using Finset.strongInductionOn generalizing y
  rename_i S ih
  by_cases he : S.Nonempty
  · let q := S.min' he
    have hq : q∈S := S.min'_mem he
    have hnext (r : ℕ) (hr : r∈S.erase q) : 4*(q+1)≤r+1 := by
      have hr' := Finset.mem_of_mem_erase hr
      have hlt : q<r := lt_of_le_of_ne (S.min'_le r hr') (Finset.ne_of_mem_erase hr).symm
      exact pure_separation hlt (powers q hq) (powers r hr')
    have ht := ih (S.erase q) (Finset.erase_ssubset hq) (4*(q+1)) (by positivity)
      hnext (fun r hr => powers r (Finset.mem_of_mem_erase hr))
    have fy : (y:ℚ)≤q+1 := by exact_mod_cast floor q hq
    have yp : 0<(y:ℚ) := by exact_mod_cast hy
    rw [← Finset.add_sum_erase S _ hq]
    push_cast at ht
    calc
      _ ≤ 2/((q:ℚ)+1)+8/(3*(4*(q+1))) := add_le_add le_rfl ht
      _ = 8/(3*((q:ℚ)+1)) := by field_simp [show (q:ℚ)+1≠0 by positivity]; ring
      _ ≤ 8/(3*(y:ℚ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    positivity

private theorem loss_product (S : Finset ℕ) (f : ℕ → ℚ)
    (h0 : ∀ q ∈ S, 0≤f q) (h1 : ∀ q ∈ S, f q≤1) :
    1-∑ q ∈ S,f q ≤ ∏ q ∈ S,(1-f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have q0 := h0 q (Finset.mem_insert_self q S)
    have q1 := h1 q (Finset.mem_insert_self q S)
    have s0 : 0≤∑ p ∈ S,f p := Finset.sum_nonneg fun p h => h0 p (Finset.mem_insert_of_mem h)
    have hmul := mul_le_mul_of_nonneg_left
      (ih (fun p h => h0 p (Finset.mem_insert_of_mem h)) (fun p h => h1 p (Finset.mem_insert_of_mem h)))
      (sub_nonneg.mpr q1)
    rw [Finset.prod_insert hq,Finset.sum_insert hq]
    exact le_trans (by nlinarith [mul_nonneg q0 s0]) hmul

private theorem reciprocal_bound (S : Finset ℕ) (hp : ∀ p ∈ S,p.Prime ∧ p≠2)
    (uniq : ∀ r ∈ S,∀ p ∈ S,∀ q ∈ S,r∣p+1 → r∣q+1 → p=q) :
    1-∑ q ∈ S.filter (fun q => ∀ r ∈ S, ¬r∣q+1),2/((q:ℚ)+1)
      ≤ 1/(∏ p ∈ S,(1+1/(p:ℚ))) := by
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have pos (q : ℕ) (h : q∈L) : (1:ℚ)<q := by exact_mod_cast (hp q (Finset.mem_filter.mp h).1).1.one_lt
  have loss := loss_product L (fun q => 2/((q:ℚ)+1))
    (fun _ _ => by positivity) (fun q h => (div_le_one (by positivity)).mpr (by linarith [pos q h]))
  have pr := Core19181Reflection.root_product hp uniq
  change (∏ p ∈ S,(1+1/(p:ℚ))) ≤ ∏ q ∈ L,(1+2/((q:ℚ)-1)) at pr
  have gpos : 0<∏ p ∈ S,(1+1/(p:ℚ)) := Finset.prod_pos fun _ _ => by positivity
  have mpos : 0≤∏ q ∈ L,(1-2/((q:ℚ)+1)) := Finset.prod_nonneg fun q h =>
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [pos q h]))
  apply loss.trans
  apply (le_div_iff₀ gpos).mpr
  refine (mul_le_mul_of_nonneg_left pr mpos).trans ?_
  rw [← Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_eq_one
  intro q h
  have hv := pos q h
  field_simp [show (q:ℚ)-1≠0 by linarith,show (q:ℚ)+1≠0 by linarith]
  ring

private theorem cutoff_mod {h : ℕ} (hh : 4≤h) (hp : Nat.Prime (2^h+1)) :
    2^h%10=6 := by
  obtain ⟨k,hk⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : h≠0) hp
  have kn : 2≤k := by
    by_contra! u
    interval_cases k <;> simp_all
  have hd : 4∣h := hk ▸ (show (2:ℕ)^2∣2^k from pow_dvd_pow _ kn)
  obtain ⟨j,ej⟩ := hd
  have mod5 : 2^h %5=1 := by
    have v := (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow j
    rw [ej,pow_mul]
    exact (show ((2^4)^j:ℕ)%5=1%5 from by simpa only [Nat.ModEq,one_pow] using v)
  have ev : 2∣2^h := dvd_pow_self _ (by omega)
  omega

private theorem residue11 {t : ℕ} (ht : t%10=6) : 2^t%11=9 := by
  have et : t=10*(t/10)+6 := by omega
  have v := ((show (2:ℕ)^10 ≡ 1 [MOD 11] by decide).pow (t/10)).mul_right (2^6)
  change ((2^10)^(t/10)*2^6)%11=(1^(t/10)*2^6)%11 at v
  conv_lhs => rw [et,pow_add,pow_mul]
  exact (show _=(2^6)%11 from by simpa only [one_pow,one_mul] using v).trans (by decide)

private theorem residue3 {t : ℕ} (ht : 2∣t) : 2^t%3=1 := by
  obtain ⟨j,rfl⟩ := ht
  have v := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
  rw [pow_mul]
  exact (show ((2^2)^j:ℕ)%3=1%3 from by simpa only [Nat.ModEq,one_pow] using v)


private theorem no_three {T : Finset ℕ} {B : ℕ} (hp : ∀r∈T,r.Prime ∧ r≠2)
    (h3 : 3∉T) (hb : B*(∏ q ∈ T,ordCompl[2](q+1))=∏ q ∈ T,q) {r : ℕ}
    (hr : r∈T) : ¬3∣r+1 := by
  intro hd
  have ho : 3∣ordCompl[2](r+1) := Nat.dvd_ordCompl_of_dvd_not_dvd hd (by decide)
  have hv := dvd_mul_of_dvd_right (ho.trans (Finset.dvd_prod_of_mem (fun p : ℕ => ordCompl[2](p+1)) hr)) B
  rw [hb] at hv
  obtain ⟨s,hs,hd⟩ := ((by decide : Nat.Prime 3).prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hp s hs).1).mp hd
  exact h3 (eq ▸ hs)

private theorem next_large {h t x Q r : ℕ} (hh : 4≤h) (tval : t=2^h)
    (xval : x=2^t) (qval : Q+1=2*x) (hq : Q.Prime ∧ Q≠2)
    (hr : r.Prime ∧ r≠2) (_lr : 11<r) (hd : Q∣r+1) (no3 : ¬3∣r+1) : 8*Q≤r+1 := by
  have mq : mersenne (t+1)=Q := by unfold mersenne; rw [pow_succ,←xval]; omega
  have pt := Nat.Prime.of_mersenne (mq ▸ hq.1)
  have m10 := cutoff_mod hh (tval ▸ pt)
  have m11 : x%11=9 := xval ▸ residue11 (tval ▸ m10)
  have tv : 2∣t := tval ▸ dvd_pow_self 2 (by omega)
  have m3 : x%3=1 := xval ▸ residue3 tv
  have he := Nat.odd_iff.mp (hr.1.odd_of_ne_two hr.2)
  have ec : Nat.Coprime 2 Q := (Nat.coprime_primes Nat.prime_two hq.1).mpr hq.2.symm
  obtain ⟨j,eq⟩ := ec.mul_dvd_of_dvd_of_dvd (show 2∣r+1 by omega) hd
  by_cases large : 4≤j
  · exact (show 8*Q=(2*Q)*4 by ring) ▸ (eq ▸ Nat.mul_le_mul_left (2*Q) large)
  · interval_cases j
    · simp at eq
    · simp at eq
      have k : 11∣r := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hr.1).mp k
      omega
    · have k : 3∣r := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr.1).mp k
      omega
    · exact False.elim (no3 (by omega))

private theorem root_shape {t x Q q : ℕ} (et : 2∣t) (ht : 16≤t)
    (xval : x=2^t) (qval : Q+1=2*x) (pp : q.Prime) (floor : x<q) (ne : q≠Q)
    (power : ∃k:ℕ,q+1=2^k) : 8*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k := by
  obtain ⟨k,hk⟩ := power
  have prior : t<k := by
    by_contra! h
    have sm := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have mq : mersenne k=q := by unfold mersenne; omega
  have pk := Nat.Prime.of_mersenne (mq ▸ pp)
  have ok := pk.odd_of_ne_two (by omega)
  have ne1 : k≠t+1 := by
    intro e
    rw [e,pow_succ,← xval] at hk
    omega
  have ok' := Nat.odd_iff.mp ok
  have hle : t+3≤k := by omega
  have hv := Nat.pow_le_pow_right (by decide : 0<2) hle
  rw [pow_add,←xval,←hk] at hv
  exact ⟨by omega,⟨k,ok,hk⟩⟩

private theorem roots_after_erase {h t x Q : ℕ} {T : Finset ℕ} (hh : 4≤h)
    (tval : t=2^h) (xval : x=2^t) (qval : Q+1=2*x)
    (ht : 16≤t) (hx : 48≤x) (hp : ∀r∈T,r.Prime ∧ r≠2) (floor : ∀r∈T,x<r)
    (cap : (∏ q ∈ T,ordCompl[2](q+1))∣1*(∏q∈T,q))
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    (n3 : ∀r∈T,¬3∣r+1) :
    ∑ q ∈ (T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1), 2/((q:ℚ)+1) ≤
      1/(3*(x:ℚ))+1/(4*(Q:ℚ)) := by
  classical
  let L := (T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1)
  let original := fun (q : ℕ) => ∀r∈T, ¬r∣q+1
  let P := L.filter original
  let Z := L.filter fun q => ¬original q
  have actual {q} (hq : q∈L) : q∈T := Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
  have shape (q : ℕ) (hq : q∈P) :
      8*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k := by
    obtain ⟨l,orig⟩ := Finset.mem_filter.mp hq
    have ne := Finset.ne_of_mem_erase (Finset.mem_filter.mp l).1
    have qr := actual l
    obtain ⟨_,ho,form⟩ := Core19181Capacity.root_form cap hp qr orig
    exact root_shape (tval ▸ dvd_pow_self 2 (by omega)) ht xval qval (hp q qr).1
      (floor q qr) ne ⟨_,by simpa only [Nat.dvd_one.mp ho,mul_one] using form⟩
  have psmall := pure_tail P (8*x) (by omega) (fun q v => (shape q v).1) (fun q v => (shape q v).2)
  have ps : ∑q∈P,2/((q:ℚ)+1) ≤ 1/(3*(x:ℚ)) := by
    push_cast at psmall
    convert psmall using 1
    field_simp
  have donor (q : ℕ) (hq : q∈Z) : Q∈T ∧ Q∣q+1 := by
    obtain ⟨l,bad⟩ := Finset.mem_filter.mp hq
    change ¬∀r∈T,¬r∣q+1 at bad
    push Not at bad
    obtain ⟨r,hr,hd⟩ := bad
    by_cases eq : r=Q
    · exact eq ▸ ⟨hr,hd⟩
    · exact False.elim ((Finset.mem_filter.mp l).2 r (Finset.mem_erase.mpr ⟨eq,hr⟩) hd)
  have zsmall : ∑q∈Z,2/((q:ℚ)+1) ≤ 1/(4*(Q:ℚ)) := by
    by_cases ze : Z.Nonempty
    · obtain ⟨q,hq⟩ := ze
      have d := donor q hq
      have qt := actual (Finset.mem_filter.mp hq).1
      have eq : Z={q} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hq,fun r hr => ?_⟩
        exact uniq Q d.1 r (actual (Finset.mem_filter.mp hr).1) q qt (donor r hr).2 d.2
      rw [eq,Finset.sum_singleton]
      have bound := next_large hh tval xval qval (hp Q d.1) (hp q qt)
        (by have := floor q qt; omega) d.2 (n3 q qt)
      have bq : 8*(Q:ℚ) ≤ q+1 := by exact_mod_cast bound
      have Qp : 0<(Q:ℚ) := by exact_mod_cast (hp Q d.1).1.pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp ze,Finset.sum_empty]
      positivity
  change ∑q∈L,2/((q:ℚ)+1) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not L original]
  exact add_le_add ps zsmall

private theorem loss_window {x y b : ℚ} (hx : 48≤x) (hy : x≤y)
    (hb : (x+1)*b=x*y+1) :
    0<b ∧ y/b < 1+1/x ∧ b/y<1-23/(24*x) := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have hb0 : 0<b := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤x+1) h
    linarith [mul_pos hx0 hy0]
  refine ⟨hb0,?_,?_⟩
  · have result := (div_lt_div_iff₀ hb0 hx0).mpr (show y*x < (x+1)*b by linarith)
    rwa [add_div,div_self hx0.ne'] at result
  · have hv : 24*x*b < (24*x-23)*y := by
      apply (mul_lt_mul_iff_right₀ (by linarith : 0<x+1)).mp
      calc
        (x+1)*(24*x*b) = 24*x*((x+1)*b) := by ring
        _ = 24*x*(x*y+1) := by rw [hb]
        _ < (x+1)*((24*x-23)*y) := by nlinarith [mul_nonneg (show 0≤x-48 by linarith) hy0.le]
    have res : b/y < (24*x-23)/(24*x) := (div_lt_div_iff₀ hy0 (by positivity)).mpr (by linarith)
    rwa [sub_div,div_self (show 24*x≠0 by positivity)] at res

private theorem erased_reciprocal {T : Finset ℕ} {Q : ℕ}
    (hp : ∀r∈T,r.Prime ∧ r≠2)
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    {x : ℚ} (hx : 48≤x) (eq : (Q:ℚ)+1=2*x)
    (cost : ∑q∈(T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1),2/((q:ℚ)+1)
      ≤ 1/(3*x)+1/(4*(Q:ℚ))) :
    1-23/(24*x) ≤ 1/(∏ q∈T, (1+1/(q:ℚ))) := by
  let R := T.erase Q
  have rb := reciprocal_bound R (fun p hp' => hp p (Finset.mem_of_mem_erase hp'))
    (fun r hr p hp q hq => uniq r (Finset.mem_of_mem_erase hr) p (Finset.mem_of_mem_erase hp)
      q (Finset.mem_of_mem_erase hq))
  have tpos : 0<∏q∈T,(1+1/(q:ℚ)) := Finset.prod_pos fun _ _ => by positivity
  have full : ∏q∈T,(1+1/(q:ℚ)) ≤ (1+1/(Q:ℚ))*(∏q∈R,(1+1/(q:ℚ))) := by
    by_cases hQ : Q∈T
    · exact (Finset.mul_prod_erase T (fun q : ℕ => (1+1/(q:ℚ))) hQ).symm.le
    · simp only [R,Finset.erase_eq_of_notMem hQ]
      exact le_mul_of_one_le_left tpos.le (NinthRouting.gain_one_le Q)
  have Qp : 0<(Q:ℚ) := by linarith
  have factor : 0<1+1/(Q:ℚ) := by positivity
  have ls : 1-(1/(3*x)+1/(4*(Q:ℚ))) ≤ 1/(∏q∈R,(1+1/(q:ℚ))) := by
    exact (sub_le_sub_left cost 1).trans rb
  have num : (1-23/(24*x))*(1+1/(Q:ℚ)) ≤ 1-(1/(3*x)+1/(4*(Q:ℚ))) := by
    field_simp [Qp,show 0<x by linarith]
    nlinarith
  calc
    _ ≤ (1/(∏q∈R,(1+1/(q:ℚ))))/(1+1/(Q:ℚ)) := (le_div_iff₀ factor).mpr (num.trans ls)
    _ = 1/((1+1/(Q:ℚ))*(∏q∈R,(1+1/(q:ℚ)))) := by rw [div_div,mul_comm]
    _ ≤ _ := one_div_le_one_div_of_le tpos full

/-- The quotient (2^(m*t)+1)/(2^t+1) has no neutral group for t=2^h and h≥4.
The exceptional Mersenne-root estimate follows @ubuwaits, fixed-core note §6. -/
theorem excluded {m t h B : ℕ} {T : Finset ℕ} (hh : 4≤h) (tval : t=2^h) (hm : 3 ≤ m)
    (hp : ∀q∈T,q.Prime ∧ q≠2)
    (seed : 2^(m*t)+1=(2^t+1)*B)
    (hb : B*(∏ q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (gain : (B:ℚ)*(∏q∈T,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) : False := by
  let X : ℕ := 2^t
  let Q := 2*X-1
  let x : ℚ := 2^t
  let y : ℚ := 2^((m-1)*t)
  have ht : 16≤t := tval ▸ Nat.pow_le_pow_right (by decide : 0<2) hh
  have hX : 48≤X := calc
    48 ≤ 2^6 := by decide
    _ ≤ X := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have castX : (X:ℚ)=x := by simp [X,x]
  have eq : Q+1=2*X := by dsimp only [Q]; omega
  have eqrat : (Q:ℚ)+1=2*x := by rw [←castX]; exact_mod_cast eq
  have hx : 48≤x := by rw [←castX]; exact_mod_cast hX
  have hy : x≤y := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.le_mul_of_pos_left t (by omega)
  have idx : m*t=t+(m-1)*t := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    simp [Nat.succ_mul,Nat.add_comm]
  have rel : (x+1)*(B:ℚ)=x*y+1 := by
    have s : (2:ℚ)^(m*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast seed
    rwa [idx,pow_add,eq_comm] at s
  obtain ⟨bpos,hi,checked⟩ := loss_window hx hy rel
  have g : (∏ q∈T,(1+1/(q:ℚ)))=y/B := (eq_div_iff bpos.ne').mpr (by linarith [gain])
  have cap : (∏ q∈T,ordCompl[2](q+1))∣1*(∏q∈T,q) := by
    rw [one_mul,← hb]
    exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  have floor (q : ℕ) (hq : q∈T) : X<q := by
    have rest : 1≤∏ r∈T.erase q,(1+1/(r:ℚ)) :=
      Finset.one_le_prod (fun r _ => NinthRouting.gain_one_le r)
    have lower : 1+1/(q:ℚ) ≤ ∏r∈T,(1+1/(r:ℚ)) := by
      rw [← Finset.mul_prod_erase T (fun r : ℕ => 1+1/(r:ℚ)) hq]
      exact le_mul_of_one_le_right ((NinthRouting.gain_one_le q).trans' zero_le_one) rest
    rw [g] at lower
    have recip : 1/(q:ℚ)<1/x := by linarith
    have qq : 0<(q:ℚ) := by exact_mod_cast (hp q hq).1.pos
    have bound := (div_lt_div_iff₀ qq (by linarith : 0<x)).mp recip
    have yy : (X:ℚ)<q := by rw [castX]; linarith
    exact_mod_cast yy
  have n3 : 3∉T := by intro e; have := floor 3 e; omega
  have cost := roots_after_erase hh tval (show X=2^t from rfl) eq ht hX hp floor cap un
    (fun _ hq => no_three hp n3 hb hq)
  rw [castX] at cost
  have lower := erased_reciprocal hp un hx eqrat cost
  rw [g,one_div_div] at lower
  exact (not_lt_of_ge lower) checked

end EvenNeutral

namespace EvenCoreLeft

/-- If a positive exponent is not a pure power of two, its odd part is at least three. -/
theorem odd_factor {a : ℕ} (ha : 0<a) (hne : a≠2^(a.factorization 2)) :
    ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ a=m*2^(a.factorization 2) := by
  let m := ordCompl[2] a
  have eqn : a=m*2^(a.factorization 2) := by
    simpa only [m,Nat.mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have hodd : Odd m := Nat.odd_iff.mpr (by
    have h : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
    omega)
  have hone : m≠1 := by
    intro h
    exact hne (by simpa only [h,one_mul] using eqn)
  refine ⟨m,hodd,?_,eqn⟩
  obtain ⟨j,hj⟩ := hodd
  omega

end EvenCoreLeft

end Core1594323Support

open Core1594323Support

/- The forced prime chain and stripped exponent-13 balance follow
@adammcarter’s PR 9734 and @npnelson’s PR 41677. The R2 decomposition uses
the unitary-divisor product formula credited to @adammcarter. -/

namespace Core1594323Seed

theorem block_subset {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*(1+3^13)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^13)*(∏ p ∈ S,p)) :
    ({5,7,13,17,19,103,617,398581} : Finset ℕ) ⊆ S := by
  have force (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^13 : ℕ))
      (hd : q ∣ (2^a+1)*(1+3^13)*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [E] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
      · exact (hc h).elim
    · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hpr (hp r hr)).mp hdq]
  have source (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^13 : ℕ))
      (hd : q ∣ (1+3^13 : ℕ)) : q ∈ S :=
    force q hpr h2 hc ((hd.mul_left _).mul_right _)
  have shift (r q : ℕ) (hr : r ∈ S) (hpr : q.Prime) (h2 : q ≠ 2)
      (hc : ¬q ∣ (3^13 : ℕ)) (hd : q ∣ r+1) : q ∈ S :=
    force q hpr h2 hc ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hr)).mul_left _)
  have h398581 := source 398581 (by norm_num1) (by decide) (by decide) (by decide)
  have h17 := shift 398581 17 h398581 (by norm_num1) (by decide) (by decide) (by decide)
  have h19 := shift 398581 19 h398581 (by norm_num1) (by decide) (by decide) (by decide)
  have h617 := shift 398581 617 h398581 (by norm_num1) (by decide) (by decide) (by decide)
  have h103 := shift 617 103 h617 (by norm_num1) (by decide) (by decide) (by decide)
  have h13 := shift 103 13 h103 (by norm_num1) (by decide) (by decide) (by decide)
  have h7 := shift 13 7 h13 (by norm_num1) (by decide) (by decide) (by decide)
  have h5 := shift 19 5 h19 (by norm_num1) (by decide) (by decide) (by decide)
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro h5 ⟨h7,h13,h17,h19,h103,h617,h398581⟩

theorem nat_balance {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*(1+3^13)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^13)*(∏ p ∈ S,p))
    (hf : ({5,7,13,17,19,103,617,398581} : Finset ℕ) ⊆ S) :
    let P := S \ {5,7,13,17,19,103,617,398581}
    (2^a+1)*2^15*(∏ q ∈ P,(q+1)) = 2^(a+1)*19683*(∏ q ∈ P,q) := by
  let F : Finset ℕ := {5,7,13,17,19,103,617,398581}
  let P := S \ F
  change F ⊆ S at hf
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
      ← Finset.prod_sdiff hf (f := fun p => p)] at E
  change (2^a+1)*(1+3^13)*((∏ p ∈ P, (p+1))*(∏ p ∈ F, (p+1))) =
    2^(a+1)*(3^13)*((∏ p ∈ P,p)*(∏ p ∈ F,p)) at E
  rw [show (∏ p ∈ F, (p+1)) = 6197424864583680 by decide,
      show (∏ p ∈ F,p) = 3722655948517415 by decide] at E
  change (2^a+1)*2^15*(∏ p ∈ P, (p+1)) = 2^(a+1)*19683*(∏ p ∈ P,p)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 301535131829910615)
  calc
    _ = (2^a+1)*(1+3^13)*((∏ p ∈ P, (p+1))*6197424864583680) := by ring
    _ = 2^(a+1)*(3^13)*((∏ p ∈ P,p)*3722655948517415) := E
    _ = _ := by ring

theorem residual_prime {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) :
    ∀ q ∈ S \ ({5,7,13,17,19,103,617,398581} : Finset ℕ),
      q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,13,17,19,103,617,398581} : Finset ℕ) := by
  intro q hq
  obtain ⟨hS,hF⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨h1,h2,h3⟩ := hp q hS
  exact ⟨h1,h2,h3,hF⟩

theorem residual_odd {a : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*2^15*(∏ q ∈ P,(q+1)) = 2^(a+1)*19683*(∏ q ∈ P,q)) :
    (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 19683*(∏ q ∈ P,q) := by
  have odd_map (A : Finset ℕ) (f : ℕ → ℕ) :
      ordCompl[2] (∏ q ∈ A, f q) = ∏ q ∈ A, ordCompl[2] (f q) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih => simp only [Finset.prod_insert hx, Nat.ordCompl_mul, ih]
  have hd : 2 ∣ 2^a := dvd_pow_self _ ha.ne'
  have ho : ordCompl[2] (2^a+1) = 2^a+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  have hD : ordCompl[2] (19683 : ℕ) = 19683 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide))
  have hprod : (∏ p ∈ P,ordCompl[2] p) = ∏ p ∈ P,p := by
    apply Finset.prod_congr rfl
    intro p h
    refine (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr ?_)
    exact fun hd => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp hd).symm
  simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two, ho, hD, odd_map, hprod,
    mul_one, one_mul] using congrArg (fun x : ℕ => ordCompl[2] x) E

theorem residual_mass_exact {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^15*(∏ q ∈ P,(q+1)) = 2^(a+1)*19683*(∏ q ∈ P,q)) :
    (∏ q ∈ P,((q:ℚ)+1)/(q:ℚ)) = (2*19683/((2:ℚ)^15))*((2:ℚ)^a/((2:ℚ)^a+1)) := by
  have hcast : ((2:ℚ)^a+1)*2^15*(∏ q ∈ P,((q:ℚ)+1)) =
      (2:ℚ)^(a+1)*19683*(∏ q ∈ P,(q:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using congrArg (Nat.cast : ℕ → ℚ) E
  have hprod : (0:ℚ) < ∏ p ∈ P,(p:ℚ) := Finset.prod_pos fun q h => by exact_mod_cast hp q h
  rw [pow_succ (2 : ℚ) a] at hcast
  rw [Finset.prod_div_distrib]
  have ha : 0 < (2:ℚ)^a+1 := by positivity
  field_simp [hprod.ne',ha.ne']
  linear_combination hcast / 2

theorem residual_mass_lt {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^15*(∏ q ∈ P,(q+1)) = 2^(a+1)*19683*(∏ q ∈ P,q)) :
    (∏ q ∈ P,((q:ℚ)+1)/(q:ℚ)) < 2 / (32768/19683 : ℚ) := by
  rw [residual_mass_exact hp E]
  have h : (2:ℚ)^a / ((2:ℚ)^a+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  calc
    _ < (2*19683/((2:ℚ)^15))*1 := mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by norm_num

theorem mass_add_inv {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p) :
    (∏ q ∈ P,(1+1/(q:ℚ))) = ∏ q ∈ P,((q:ℚ)+1)/(q:ℚ) := by
  apply Finset.prod_congr rfl
  intro q hq
  have hpos : (0:ℚ) < q := by exact_mod_cast hp q hq
  field_simp [hpos.ne']

theorem residual_mass_add_inv_lt {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^15*(∏ q ∈ P,(q+1)) = 2^(a+1)*19683*(∏ q ∈ P,q)) :
    (∏ q ∈ P,(1+1/(q:ℚ))) < 2 / (32768/19683 : ℚ) := by
  rw [mass_add_inv hp]
  exact residual_mass_lt hp E

/-- All initial data for the support partition and the finite small-exponent check. -/
theorem residual {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^a+1)*(1+3^13)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^13)*(∏ p ∈ S,p)) :
    let F : Finset ℕ := {5,7,13,17,19,103,617,398581}
    let P := S \ F
    F ⊆ S ∧ Disjoint P F ∧
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ F) ∧
      (2^a+1)*2^15*(∏ q ∈ P,(q+1)) = 2^(a+1)*19683*(∏ q ∈ P,q) ∧
      (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 19683*(∏ q ∈ P,q) ∧
      (∏ q ∈ P,(1+1/(q:ℚ))) < 2 / (32768/19683 : ℚ) := by
  intro F P
  have hF : F ⊆ S := block_subset (fun p h => (hp p h).1) E
  have hdis : Disjoint P F := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have hP := residual_prime hp
  have hnat := nat_balance E hF
  exact ⟨hF,hdis,hP,hnat,residual_odd ha (fun q h => ⟨(hP q h).1,(hP q h).2.1⟩) hnat,
    residual_mass_add_inv_lt (fun q h => (hP q h).1.pos) hnat⟩

/-- Counting the binary valuations in the stripped natural balance. -/
theorem binary_ledger {a : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : ∀q∈P,q.Prime ∧ q≠2)
    (E : (2^a+1)*2^15*(∏q∈P,(q+1))=2^(a+1)*19683*(∏q∈P,q)) :
    15+(∑q∈P,(q+1).factorization 2)=a+1 := by
  have hn : ∀p∈P,p≠0 := fun p h => (hp p h).1.ne_zero
  have hz : ∑q∈P,q.factorization 2=0 := Finset.sum_eq_zero fun q h =>
    Nat.factorization_eq_zero_of_not_dvd (fun d => (hp q h).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp q h).1).mp d).symm)
  have ae : 2∣2^a := dvd_pow_self 2 ha.ne'
  have e0 : (2^a+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have d0 : (19683:ℕ).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have v := congrArg (fun x:ℕ => x.factorization 2) E
  change ((2^a+1)*2^15*(∏q∈P,(q+1))).factorization 2 =
    (2^(a+1)*19683*(∏q∈P,q)).factorization 2 at v
  have sn : ∀q∈P,q+1≠0 := fun _ _ => by omega
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr sn),
      Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hn),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by decide)] at v
  simpa only [Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_prod_apply sn,Nat.factorization_prod_apply hn,hz,e0,d0,zero_add,add_zero] using v

private theorem core_sum :
    (∏p∈(3^13:ℕ).primeFactors,(1+p^(3^13:ℕ).factorization p))=1+3^13 := by
  rw [Nat.primeFactors_prime_pow (by decide) Nat.prime_three,Finset.prod_singleton,
    Nat.factorization_pow_self Nat.prime_three]

private theorem sigma {a:ℕ} (ha:0<a) :
    (∏p∈(2^a*3^13:ℕ).primeFactors,(1+p^(2^a*3^13:ℕ).factorization p))=(2^a+1)*(1+3^13) := by
  have e2 : (2:ℕ)^a≠0 := by positivity
  have e3 : (3:ℕ)^13≠0 := by decide
  rw [Nat.primeFactors_mul e2 e3,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_three,Finset.singleton_union,
    Finset.prod_pair (by decide : (2:ℕ)≠3), Nat.factorization_mul e2 e3,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow]
  simp only [Finsupp.add_apply,Finsupp.single_apply,if_true,
    if_neg (by decide : (2:ℕ)≠3),if_neg (by decide : (3:ℕ)≠2),zero_add,add_zero]
  rw [Nat.add_comm 1 (2^a)]

/-- The residual support for an exponent that passes the original R2 test. -/
theorem of_test {a : ℕ} {S : Finset ℕ} (ha : 0<a)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^13)
    (E : (∏q∈(2^a*3^13:ℕ).primeFactors,(1+q^(2^a*3^13:ℕ).factorization q))*
      (∏p∈S,(1+p))=(2*(2^a*3^13))*(∏p∈S,p)) :
    ∃P : Finset ℕ, 14≤a ∧ (∀p∈P,p.Prime ∧ p≠2 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ)) ∧
      (2^a+1)*2^15*(∏p∈P,(p+1))=2^(a+1)*19683*(∏p∈P,p) ∧
      (2^a+1)*(∏p∈P,ordCompl[2](p+1))=19683*(∏p∈P,p) ∧
      (∏p∈P,(1+1/(p:ℚ))) < 19683/16384 := by
  have h2 := (dvd_pow_self 2 ha.ne').mul_right (3^13)
  have h3 := (dvd_pow_self 3 (by decide : 13≠0)).mul_left (2^a)
  have full (q:ℕ) (v:q∈S) : q.Prime ∧ q≠2 ∧ q≠3 :=
    ⟨(hp q v).1,by rintro rfl; exact (hp _ v).2 h2,by rintro rfl; exact (hp _ v).2 h3⟩
  rw [sigma ha] at E
  have repl : (∏p∈S,(1+p))=∏p∈S,(p+1) := Finset.prod_congr rfl fun p _ => Nat.add_comm _ _
  rw [repl] at E
  have e : (2^a+1)*(1+3^13)*(∏p∈S,(p+1))=2^(a+1)*3^13*(∏p∈S,p) := by
    rw [E,pow_succ (2:ℕ) a]
    ac_rfl
  let F : Finset ℕ := {5,7,13,17,19,103,617,398581}
  let P := S \ F
  obtain ⟨_,_,pr,hn,ho,hm⟩ := residual ha full e
  have ps (p:ℕ) (h:p∈P) : p.Prime ∧ p≠2 ∧ p∉insert 3 F := by
    obtain ⟨prime,odd,off,outside⟩ := pr p h
    exact ⟨prime,odd,fun v => (Finset.mem_insert.mp v).elim off outside⟩
  have v := binary_ledger ha (fun p (h:p∈P) => ⟨(ps p h).1,(ps p h).2.1⟩) hn
  exact ⟨P,by omega,ps,hn,ho,hm.trans_le (by norm_num)⟩

/-- Every unitary perfect integer with exact odd powerful core 3¹³ produces
the same residual data, including the bound excluding the odd exponent one. -/
theorem of_unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),p^n.factorization p) = 3^13) :
    let a := n.factorization 2
    ∃P : Finset ℕ, 14≤a ∧ (∀p∈P,p.Prime ∧ p≠2 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ)) ∧
      (2^a+1)*2^15*(∏p∈P,(p+1))=2^(a+1)*19683*(∏p∈P,p) ∧
      (2^a+1)*(∏p∈P,ordCompl[2](p+1))=19683*(∏p∈P,p) ∧
      (∏p∈P,(1+1/(p:ℚ))) < 19683/16384 := by
  intro a
  have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at h
  rw [hc] at h
  obtain ⟨_,_,S,hS,hp,E,_,_⟩ := h
  have pos : 0<a := by
    by_contra! nz
    have eq : n.factorization 2=0 := by change a=0; omega
    simp only [eq,pow_zero,one_mul,core_sum] at E
    have dv := dvd_mul_of_dvd_left (by decide : 4∣(1+3^13:ℕ)) (∏p∈S,(1+p))
    rw [E,Nat.mul_assoc] at dv
    have two := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      (show 2*2∣2*(3^13*(∏p∈S,p)) from dv)
    have supply := (by decide : Nat.Coprime 2 (3^13)).dvd_of_dvd_mul_left two
    obtain ⟨r,hr,hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun r:ℕ => r)).mp supply
    have e2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp r hr).1).mp hd
    have low := (Finset.mem_Icc.mp (hS hr)).1
    omega
  exact of_test pos hp E

end Core1594323Seed


/- Small odd-factor pairs for the exact odd core 3¹³. The seed and shift
collisions are specializations of @adammcarter’s merged exponent-13 sieve
(PR 9734 and its parents). The 24-by-24 disjunction packages the subset needed
to obtain a cofactor at least 24. -/
namespace Core1594323Small

private theorem prime49 : Nat.Prime 4363953127297 := by
  refine lucas_primality _ (5 : ZMod 4363953127297) ?_ ?_
  · reduce_mod_char
  intro q hq hd
  have H : q=2 ∨ q=3 ∨ q=7 ∨ q=127 ∨ q=337 ∨ q=5419 := by
    rw [show 4363953127297-1 = (2^7*3*7^2*127*337*5419 : ℕ) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h))
    · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h)
    · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    · right; right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime23 : Nat.Prime 2796203 := by norm_num1

private theorem small_table :
    ∀ i j : Fin 24, 3 ≤ i.val → 3 ≤ j.val → Odd i.val → Odd j.val →
      let s := 2^(i.val*j.val)+1
      19∣s ∨ 683∣s ∨ 2731∣s ∨ 331∣s ∨ 43691∣s ∨ 174763∣s ∨ 5419∣s ∨ 2796203∣s ∨ 251∣s ∨ 86171∣s ∨ 4363953127297∣s := by
  decide +kernel

/-- Given the stripped odd balance, an odd composite exponent greater than one
has an odd complementary factor at least 24. -/
theorem of_residual {a : ℕ} {P : Finset ℕ} (ha : Odd a) (hc : ¬a.Prime) (apos : 1<a)
    (hp : ∀p∈P,p.Prime) (h5 : 5∉P) (h7 : 7∉P) (h19 : 19∉P)
    (E : (2^a+1)*(∏p∈P,ordCompl[2](p+1))=19683*(∏p∈P,p)) :
    ∃ m t : ℕ, a=m*t ∧ m.Prime ∧ Odd m ∧ Odd t ∧ 3 ≤ m ∧ 24≤t := by
  let m := a.minFac
  let t := a/m
  have pm : m.Prime := Nat.minFac_prime (by omega)
  have mt : m*t=a := Nat.mul_div_cancel' (Nat.minFac_dvd a)
  have le : m≤t := Nat.minFac_le_div (by omega) hc
  obtain ⟨om,ot⟩ := Nat.odd_mul.mp (mt ▸ ha)
  have low : 3 ≤ m := by have := pm.two_le; have := Nat.odd_iff.mp om; omega
  refine ⟨m,t,mt.symm,pm,om,ot,low,?_⟩
  by_contra! small
  have mem {p : ℕ} (pp : p.Prime) (pd : ¬p∣19683)
      (dd : p∣(2^a+1)*(∏q∈P,ordCompl[2](q+1))) : p∈P := by
    rw [E] at dd
    obtain ⟨r,hr,dv⟩ := (pp.prime.dvd_finsetProd_iff (fun p:ℕ => p)).mp ((pp.dvd_mul.mp dd).resolve_left pd)
    rwa [(Nat.prime_dvd_prime_iff_eq pp (hp r hr)).mp dv]
  have seed {p : ℕ} (pp : p.Prime) (pd : ¬p∣19683) (dv : p∣2^a+1) : p∈P :=
    mem pp pd (dvd_mul_of_dvd_left dv _)
  have shift {p q : ℕ} (pp : p.Prime) (pd : ¬p∣19683) (oddp : ¬2∣p)
      (hq : q∈P) (dv : p∣q+1) : p∈P :=
    mem pp pd (dvd_mul_of_dvd_right ((Nat.dvd_ordCompl_of_dvd_not_dvd dv oddp).trans
      (Finset.dvd_prod_of_mem (fun r:ℕ => ordCompl[2](r+1)) hq)) _)
  have no83 (hz : 83∈P) : False :=
    h7 (shift (p:=7) (by norm_num1) (by decide) (by decide) hz (by decide))
  have no331 (hz : 331∈P) : False :=
    no83 (shift (p:=83) (by norm_num1) (by decide) (by decide) hz (by decide))
  have no43691 (hz : 43691∈P) : False :=
    no331 (shift (p:=331) (by norm_num1) (by decide) (by decide) hz (by decide))
  have no683 (hz : 683∈P) : False :=
    h19 (shift (p:=19) (by norm_num1) (by decide) (by decide) hz (by decide))
  have no5419 (hz : 5419∈P) : False :=
    h5 (shift (p:=5) (by norm_num1) (by decide) (by decide) hz (by decide))
  have no167 (hz : 167∈P) : False :=
    h7 (shift (p:=7) (by norm_num1) (by decide) (by decide) hz (by decide))
  have row := small_table ⟨m,by omega⟩ ⟨t,small⟩ low (low.trans le) om ot
  change 19∣2^(m*t)+1 ∨ 683∣2^(m*t)+1 ∨ 2731∣2^(m*t)+1 ∨ 331∣2^(m*t)+1 ∨ 43691∣2^(m*t)+1 ∨ 174763∣2^(m*t)+1 ∨ 5419∣2^(m*t)+1 ∨ 2796203∣2^(m*t)+1 ∨ 251∣2^(m*t)+1 ∨ 86171∣2^(m*t)+1 ∨ 4363953127297∣2^(m*t)+1 at row
  rw [mt] at row
  rcases row with dv | dv | dv | dv | dv | dv | dv | dv | dv | dv | dv
  · exact h19 (seed (by norm_num1) (by decide) dv)
  · exact no683 (seed (by norm_num1) (by decide) dv)
  · exact no683 (shift (p:=683) (by norm_num1) (by decide) (by decide)
      (seed (p:=2731) (by norm_num1) (by decide) dv) (by decide))
  · exact no331 (seed (by norm_num1) (by decide) dv)
  · exact no43691 (seed (by norm_num1) (by decide) dv)
  · exact no43691 (shift (p:=43691) (by norm_num1) (by decide) (by decide)
      (seed (p:=174763) (by norm_num1) (by decide) dv) (by decide))
  · exact no5419 (seed (by norm_num1) (by decide) dv)
  · exact no5419 (shift (p:=5419) (by norm_num1) (by decide) (by decide)
      (seed (p:=2796203) prime23 (by decide) dv) (by decide))
  · exact h7 (shift (p:=7) (by norm_num1) (by decide) (by decide)
      (seed (p:=251) (by norm_num1) (by decide) dv) (by decide))
  · exact no167 (shift (p:=167) (by norm_num1) (by decide) (by decide)
      (seed (p:=86171) (by norm_num1) (by decide) dv) (by decide))
  · exact h19 (shift (p:=19) (by norm_num1) (by decide) (by decide)
      (seed (p:=4363953127297) prime49 (by decide) dv) (by decide))

end Core1594323Small


namespace Core3ThirteenMass

open Core19181Capacity Core19181Reflection Core19181MersenneTail

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem d9_excluded :
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := [3,3]
  let target : ℚ := 9/8
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/16777216) ≤ gain R)
      (hhi : gain R < target*(1+1/16777216)),
    False := by
  intro gain Eligible oddPart Capacity initialL target
  let coefficient : ℕ := 134217728
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := 16777215*D
  let high (D : ℕ) := 16777217*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [3,5,7,11,17,19,23,37,41,47,97,149,181,1103]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b

  have take_interval {B D q t D' b : ℕ} {R : Finset ℕ} (E : invariant B D R)
      (hq : q ∈ R) (ht : 0 < t) (hform : q+1 = 2^b*t) (hD : D=t*D') :
      invariant (B+b) (D'*q) (R.erase q) := by
    have EQ (f : ℕ) : t*((f*(D'*q))*(∏ p ∈ R.erase q,p)) = f*D*(∏ p ∈ R,p) := by
      rw [hD,← Finset.mul_prod_erase R (fun r : ℕ => r) hq]
      ac_rfl
    have EC : t*(lin (B+b)*(∏ p ∈ R.erase q,(p+1))) = lin B*(∏ p ∈ R,(p+1)) := by
      rw [← Finset.mul_prod_erase R (fun r : ℕ => r+1) hq,hform]
      simp only [lin,pow_add]
      ac_rfl
    constructor
    · exact Nat.le_of_mul_le_mul_left (c := t) (by rw [EC]; exact (EQ _).trans_le E.1) ht
    · apply Nat.lt_of_mul_lt_mul_left (a := t)
      rw [EC]
      exact E.2.trans_eq (EQ _).symm
  have residual_le (R : Finset ℕ) : (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have state_head {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) : lin B < high D := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h (residual_le R))) E.2
  have cutoff_floor {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) {p : ℕ} (hp : p ∈ R) :
      (lin B)/(high D-lin B)+1 ≤ p := by
    have hd := state_head E
    have e := E.2
    rw [← Finset.mul_prod_erase R (fun r => r+1) hp,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hp] at e
    have h : lin B*(p+1) < high D*p := by
      by_contra! hn
      apply (not_lt_of_ge ?_) e
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul hn (residual_le (R.erase p))
    have hg : lin B*(p+1) = lin B*p+lin B := by ring
    have hg' : high D*p = lin B*p + p*(high D-lin B) := by
      have hsum : lin B+(high D-lin B) = high D := by omega
      calc _ = (lin B+(high D-lin B))*p := congrArg (·*p) hsum.symm
           _ = _ := by ring
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    omega
  have gain_cross {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p) :
      gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := by
    dsimp only [gain]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hq : (p:ℚ) ≠ 0 := by exact_mod_cast (hp p h).ne'
    field_simp
  have lower_gain {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
      (hp : ∀ p ∈ R, 0 < p) : (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := by
    have hL : (0:ℚ)<(low D:ℚ) := by exact_mod_cast (Nat.mul_pos (by decide : 0<16777215) hD)
    have hP : (0:ℚ)<∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
    have h1 : (low D:ℚ)*(∏ p ∈ R,(p:ℚ)) ≤ (lin B:ℚ)*(∏ p ∈ R,((p:ℚ)+1)) := by
      have z := (Nat.cast_le (α := ℚ)).mpr E.1
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using z
    rw [← gain_cross hp] at h1
    have hx : (low D:ℚ) ≤ (lin B:ℚ)*gain R := by
      apply le_of_mul_le_mul_right ?_ hP
      simpa only [mul_assoc] using h1
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith
  have checked_below {B D scale m : ℕ} (hs : 0 < scale)
      (E : lin B*scale < low D*(scale-m)) :
      m < scale ∧ 2*(lin B:ℚ)/(low D:ℚ) < 2*(1-(m:ℚ)/(scale:ℚ)) := by
    have hm : m < scale := by
      by_contra! hz
      rw [Nat.sub_eq_zero_of_le hz,mul_zero] at E
      omega
    have hd : 0 < low D := by
      by_contra! h
      rw [show low D = 0 by omega,zero_mul] at E
      omega
    have hq : (lin B:ℚ)*(scale:ℚ)<(low D:ℚ)*((scale:ℚ)-(m:ℚ)) := by
      have h := (show ((lin B*scale:ℕ):ℚ)<((low D*(scale-m):ℕ):ℚ) from by exact_mod_cast E)
      simpa only [Nat.cast_mul,Nat.cast_sub hm.le] using h
    refine ⟨hm,?_⟩
    have hd' : 0<(low D:ℚ) := by exact_mod_cast hd
    have hs' : 0<(scale:ℚ) := by exact_mod_cast hs
    apply (div_lt_iff₀ hd').mpr
    apply (lt_of_mul_lt_mul_right _ hs'.le)
    field_simp [hs'.ne']
    linarith
  have debit_prod (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
      (ht : t ∣ L.prod) : L.prod = t * (debit L t).prod := by
    induction L generalizing t with
    | nil =>
      have ht' : t = 1 := Nat.dvd_one.mp (by simpa using ht)
      simp [ht',debit]
    | cons p ps ih =>
      have hp := hL p List.mem_cons_self
      have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have deq (a : ℕ) : debit (p::ps) a =
          (if a%p=0 then debit ps (a/p) else p::debit ps a) := rfl
      rw [List.prod_cons] at ht ⊢
      by_cases h : p ∣ t
      · obtain ⟨v,rfl⟩ := h
        have hdiv : p ∣ p*v := dvd_mul_right p v
        have hv : v ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left hp.pos ht
        have hv' : (p*v)/p = v := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [mul_comm p ((p*v)/p),Nat.div_mul_cancel hdiv]
        have hind : ps.prod = v*(debit ps v).prod := by apply ih <;> assumption
        rw [deq,if_pos (Nat.mod_eq_zero_of_dvd hdiv),hv',hind]
        ring
      · have hcop := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
        have hv : t ∣ ps.prod := Nat.Coprime.dvd_of_dvd_mul_right hcop (by simpa [mul_comm] using ht)
        have hn : ¬ t%p = 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have hind : ps.prod = t*(debit ps t).prod := by apply ih <;> assumption
        rw [deq,if_neg hn,List.prod_cons,hind]
        ring
  have mem_of_mem_debit {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t) : p ∈ L := by
    induction L generalizing t with
    | nil => simp [debit] at h
    | cons a xs ih =>
      have deq : debit (a::xs) t =
          (if t%a=0 then debit xs (t/a) else a::debit xs t) := rfl
      by_cases he : t%a=0
      · apply List.mem_cons_of_mem
        apply ih (t := t/a)
        simpa only [deq,if_pos he] using h
      · rw [deq,if_neg he,List.mem_cons] at h
        rcases h with ha | hx
        · exact List.mem_cons.mpr (Or.inl ha)
        · exact List.mem_cons_of_mem _ (ih (t := t) hx)
  have rounded_upper {k d : ℕ} (hd : 0 < d) :
      (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := by
    have hpos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
    apply (div_le_div_iff₀ (by exact_mod_cast hd) hpos).mpr
    have hnat : k*scale ≤ d*rounded k d := by
      unfold rounded
      have h1 := Nat.div_add_mod (k*scale+d-1) d
      have h2 := Nat.mod_lt (k*scale+d-1) hd
      omega
    exact_mod_cast (hnat.trans_eq (Nat.mul_comm _ _))
  have lowerWalk_top (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) :
      v.foldl (lowerStep L p) a ≤ a := by
    induction v generalizing a with
    | nil => exact le_rfl
    | cons h v ih =>
      apply (ih (lowerStep L p a h)).trans
      by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
      · simpa only [lowerStep,if_pos e] using min_le_left a h.1
      · simp [lowerStep,e]
  have lower_le_cap (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) :
      lower N L v p ≤ 64*N+1 := lowerWalk_top L p v _
  have lowerWalk_hit (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p) :
      v.foldl (lowerStep L p) a ≤ r.1 := by
    induction v generalizing a with
    | nil => simp at hr
    | cons h v ih =>
      rcases List.mem_cons.mp hr with hr | hr
      · subst h
        apply (lowerWalk_top L p v (lowerStep L p a r)).trans
        simpa only [lowerStep,if_pos e] using min_le_right a r.1
      · exact ih (lowerStep L p a h) hr
  have lower_le_hit {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1) :
      lower N L v (label L r.2.1) ≤ r.1 := lowerWalk_hit L _ v _ hr ⟨e,rfl⟩
  have lowerWalk_floor (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
      (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1) : b ≤ v.foldl (lowerStep L p) a := by
    induction v generalizing a with
    | nil => exact ha
    | cons h v ih =>
      apply ih (lowerStep L p a h)
      · by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
        · simpa only [lowerStep,if_pos e] using le_min ha (hv h List.mem_cons_self)
        · simpa only [lowerStep,if_neg e] using ha
      · exact fun r hr => hv r (List.mem_cons_of_mem _ hr)
  have lower_range {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1) : N ≤ lower N L v p := lowerWalk_floor L p v _ _ (by omega) hv
  have prime_mem_of_dvd_list {p : ℕ} (hp : p.Prime) {L : List ℕ}
      (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod) : p ∈ L := by
    induction L with
    | nil => exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    | cons d ds ih =>
      rw [List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
          (hL d List.mem_cons_self)).mp h))
      · exact List.mem_cons_of_mem _ (ih (fun e he => hL e (List.mem_cons_of_mem _ he)) h)
  have find_donor (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t) :
      ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := by
    induction v with
    | nil =>
      obtain ⟨p,hm,_⟩ := hd
      simp at hm
    | cons p ps ih =>
      by_cases e : p ∣ t
      · refine ⟨p,List.mem_cons_self,e,?_⟩
        simp [List.find?,Nat.mod_eq_zero_of_dvd e]
      · obtain ⟨d,hd,he⟩ := hd
        rcases List.mem_cons.mp hd with h | h
        · subst d
          exact (e he).elim
        · obtain ⟨s,hm,hs,hf⟩ := ih ⟨d,h,he⟩
          refine ⟨s,List.mem_cons_of_mem _ hm,hs,?_⟩
          have hz : ¬ t%p = 0 := fun hh => e (Nat.dvd_of_mod_eq_zero hh)
          have hb : (t % p == 0) = false := by simpa using hz
          simpa only [List.find?,hb] using hf
  have label_dvd_mem {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p) : label L t ∈ L ∧ label L t ∣ t := by
    have hm := prime_mem_of_dvd_list (Nat.minFac_prime hne) hp ((Nat.minFac_dvd t).trans hd)
    obtain ⟨p,hp',hd',hf⟩ := find_donor L.reverse t
      ⟨t.minFac,by simpa using hm,Nat.minFac_dvd t⟩
    have hl : label L t = p := by simp [label,hf]
    rw [hl]
    exact ⟨by simpa using hp',hd'⟩
  have divisor_sublist {L : List ℕ} {d : ℕ}
      (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod) :
      ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := by
    induction L generalizing d with
    | nil =>
      have hone : d = 1 := Nat.dvd_one.mp (by simpa using hd)
      subst d
      exact ⟨[], .slnil, rfl, by simp [subProducts]⟩
    | cons p ps ih =>
      have hp : Nat.Prime p := hprime p (by simp)
      have hps : ∀ r ∈ ps, Nat.Prime r := fun r hr => hprime r (by simp [hr])
      change d ∣ p * ps.prod at hd
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        obtain ⟨S,hS,hprod,hrow⟩ :=
          ih hps (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
        refine ⟨p :: S, ?_, by simpa [hprod], ?_⟩
        · first | exact .cons_cons p hS | exact .cons₂ p hS
        · change p * e ∈ subProducts ps ++ (subProducts ps).map (p * ·)
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,hrow,rfl⟩))
      · have hd' : d ∣ ps.prod :=
          (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
        obtain ⟨S,hS,hprod,hrow⟩ := ih hps hd'
        refine ⟨S,.cons p hS,hprod,?_⟩
        change d ∈ subProducts ps ++ (subProducts ps).map (p * ·)
        exact List.mem_append.mpr (Or.inl hrow)
  have exponent_in_row {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N) :
      ∃ j ∈ List.range 7, start N t + j = b := by
    have hquot : N / t < 2 ^ b := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
    have hstart_eq : start N t = Nat.log 2 (N / t) + 1 := by
      dsimp only [start]
      rw [Nat.log2_eq_log_two, max_eq_right (by omega)]
    have hstart_le : start N t ≤ b := by
      rw [hstart_eq]
      by_cases hz : N / t = 0
      · simpa [hz] using hb
      · have := Nat.log_lt_of_lt_pow hz hquot
        omega
    have hfirst : N < 2 ^ start N t * t := by
      apply (Nat.div_lt_iff_lt_mul ht).mp
      rw [hstart_eq]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hlast : b < start N t + 7 := by
      by_contra! h
      have hbig := Nat.mul_le_mul_right t
        (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      have hscale : 2 ^ (start N t + 7) * t = 128 * (2 ^ start N t * t) := by
        rw [pow_add]
        ring
      rw [hscale, ← heq] at hbig
      omega
    refine ⟨b - start N t, List.mem_range.mpr (by omega), by omega⟩
  have proper_prime {q : ℕ} (hq : Nat.Prime q) (d : ℕ) : proper q d = false := by
    have h : ¬ (1 < d ∧ d < q ∧ q % d = 0) := by
      rintro ⟨hd,hdq,hm⟩
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hdq hq
    exact decide_eq_false h
  have screen_prime {q : ℕ} (hq : Nat.Prime q) (he : Eligible q) :
      screen q = true := by
    have hany : trialPrimes.any (proper q) = false :=
      List.any_eq_false.mpr (fun d _ h => Bool.false_ne_true ((proper_prime hq d).symm.trans h))
    simp only [screen,decide_eq_true he,hany,Bool.not_false,Bool.and_self]
  have mem_row_of_form {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
      (hs : screen q = true) : (⟨q,t,b⟩ : Hit) ∈ row N t := by
    obtain ⟨j,hj,hjb⟩ := exponent_in_row ht hb heq hlo hhi
    have hpow : 2 ≤ 2 ^ b := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have hmul := Nat.mul_le_mul_right t hpow
    have hguard : ¬64*N+1 < 2*t := by omega
    have hq : 2^b*t-1 = q := by omega
    simp only [row, if_neg hguard]
    apply List.mem_filterMap.mpr
    refine ⟨j,hj,?_⟩
    try dsimp only
    rw [hjb, hq]
    simp [hlo, hhi, hs]
  have root_mem_hits {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N) :
      (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
    obtain ⟨hb,hd,hform⟩ := root_form hcap hR hq hroot
    obtain ⟨_,_,_,ht⟩ := divisor_sublist hL hd
    have hp : 0 < oddPart q := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
    exact List.mem_flatMap.mpr ⟨_,ht,
      mem_row_of_form hp hb hform hlo hhi (screen_prime (hR q hq).1 he)⟩
  have subProduct_closed {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
      (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
      (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L) : P t := by
    induction L generalizing t with
    | nil =>
      have he : t = 1 := by simpa [subProducts] using ht
      simpa only [he] using hone
    | cons p L ih =>
      have htail : ∀ r ∈ L, P r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
      change t ∈ subProducts L ++ (subProducts L).map (p * ·) at ht
      rcases List.mem_append.mp ht with hx | hx
      · exact ih htail hx
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        exact hmul p u (hL p (by simp)) (ih htail hu)
  have row_spec {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
    dsimp only [row] at hr
    split at hr
    · simp at hr
    · obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hr
      try dsimp only at hj
      split at hj
      next hwin =>
        have he := Option.some.inj hj
        subst h
        have hb : 1 ≤ start N t + j := by dsimp only [start]; omega
        have hpos := Nat.mul_pos (Nat.two_pow_pos (start N t+j)) ht
        exact ⟨hwin.1,hwin.2.1,rfl,hb,by dsimp only; omega⟩
      next _ => simp at hj
  have hits_spec {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hh
    have htpos : 0 < t := subProduct_closed (by decide : 0 < 1)
      (fun _ _ => Nat.mul_pos) hpos ht
    obtain ⟨hlo,hhi,ho,hb,hform⟩ := row_spec htpos hr
    exact ⟨hlo,hhi,by simpa only [ho] using ht,hb,by simpa only [ho] using hform⟩
  have hits_canonical {N : ℕ} {L : List ℕ} {h : Hit}
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L) :
      h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := by
    obtain ⟨_,_,ht,_,hform⟩ := hits_spec (fun p hp => (hL p hp).1.pos) hh
    have hn : ¬ 2 ∣ h.2.1 := subProduct_closed (by decide : ¬ 2 ∣ (1:ℕ))
      (fun _ _ => Nat.prime_two.not_dvd_mul)
      (fun p hp hd => (hL p hp).2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hL p hp).1).mp hd).symm) ht
    have ht0 : h.2.1 ≠ 0 := fun hz => hn (by simp [hz])
    have hv : (h.1+1).factorization 2 = h.2.2 := by
      rw [hform, Nat.factorization_mul (pow_ne_zero _ (by decide)) ht0,
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
    refine ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h.2.2) ?_,hv.symm⟩
    calc 2^h.2.2*h.2.1 = h.1+1 := hform.symm
         _ = 2^h.2.2*oddPart h.1 := by
           rw [← hv]
           exact (Nat.ordProj_mul_ordCompl_eq_self (h.1+1) 2).symm
  have ledger_pos {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p) : 0 < L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      exact Nat.mul_pos (hp a (by simp)).pos (ih (fun p h => hp p (by simp [h])))
  have ledger_count {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a) :
      L.prod.factorization p = L.count p := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := hp a (by simp)
      have hr : ∀ z ∈ L, Nat.Prime z := fun z hz => hp z (by simp [hz])
      have hf : a.factorization = Finsupp.single a 1 := ha.factorization
      rw [List.prod_cons, Nat.factorization_mul ha.ne_zero (ledger_pos hr).ne',
        Finsupp.add_apply, hf, ih hr]
      by_cases h : a = p
      · subst p
        simp [List.count_cons, Nat.add_comm]
      · simp [Finsupp.single_apply, List.count_cons, h, Ne.symm h]
  have ledger_sum (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
      (inc : ∀ p ∈ L, p ∈ D) :
      (∑ p ∈ D, L.count p * w p) = (L.map w).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := inc a (by simp)
      have hr : ∀ p ∈ L, p ∈ D := fun p h => inc p (by simp [h])
      have atom (p : ℕ) : (a :: L).count p * w p =
          (if p = a then w a else 0) + L.count p * w p := by
        by_cases h : p = a
        · subst p
          simp [List.count_cons, Nat.add_mul, Nat.add_comm]
        · simp [List.count_cons, h, Ne.symm h]
      rw [Finset.sum_congr rfl (fun p _ => atom p), Finset.sum_add_distrib, ih hr]
      simp [ha]
  have covered_sum (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
      (inc : ∀ q ∈ Q, q ∈ v) :
      ∑ q ∈ Q, w q ≤ (v.map w).sum := by
    have sub : Q ⊆ v.toFinset := fun q hq => List.mem_toFinset.mpr (inc q hq)
    calc
      ∑ q ∈ Q, w q ≤ ∑ q ∈ Q, v.count q * w q := by
        apply Finset.sum_le_sum
        intro q hq
        have hc : 0 < v.count q := List.count_pos_iff.mpr (inc q hq)
        simpa only [one_mul] using Nat.mul_le_mul_right (w q) (show 1 ≤ v.count q from hc)
      _ ≤ ∑ q ∈ v.toFinset, v.count q * w q :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := ledger_sum v.toFinset w v (fun p h => List.mem_toFinset.mpr h)
  have atom_bound {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q) :
      mass q ≤ (rounded 2 (m-1) : ℚ) / scale := by
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hmq' : (m : ℚ) ≤ q := by exact_mod_cast hmq
    calc
      mass q ≤ 2 / ((m : ℚ)-1) := by
        dsimp only [mass]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      _ ≤ _ := by
        simpa only [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_ofNat] using
          (rounded_upper (k:=2) (d:=m-1) (by omega))
  have pure_cost {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
      (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
      (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)) :
      ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := by
    let E := Q.filter (fun q => q ≤ 64*N)
    let j := (64*N+1).log2
    have hj : 1 ≤ j := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      apply Nat.le_log_of_pow_le (by decide)
      simpa using (show 2 ≤ 64*N+1 by omega)
    have hprev : 2^j ≤ 64*N+1 := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
    have hE : ∀ q ∈ E, 2 ≤ q := fun q hq => hN.trans (hfloor q (Finset.mem_filter.mp hq).1)
    have hs := mersenne_interval_tail Q E hj hprev hfloor hpow hE
      (fun q hq _ hhi => Finset.mem_filter.mpr ⟨hq,hhi⟩)
    let w := fun q : ℕ => rounded 2 (q-1)
    have hcnt := covered_sum E ((row N 1).map (fun t : Hit => t.1)) w
      (fun q hq => coverage q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    have hsumNat : (∑ q ∈ E, w q) ≤ ((row N 1).map (fun r => rounded 2 (r.1-1))).sum := by
      simpa [w, List.map_map, Function.comp_def] using hcnt
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hlo : ∑ q ∈ E, mass q ≤
        (((row N 1).map (fun r => rounded 2 (r.1-1))).sum : ℚ)/scale := calc
      _ ≤ ∑ q ∈ E, (w q : ℚ)/scale :=
        Finset.sum_le_sum (fun q hq => atom_bound (hE q hq) le_rfl)
      _ = ((∑ q ∈ E, w q : ℕ) : ℚ)/scale := by
        simp only [Nat.cast_sum, Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hsumNat) hscale.le
    have htp : 2 < tailPower N := by
      change 2 < 2^(j+1)
      have : (2:ℕ)^2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have htail : 4 / ((2:ℚ)^(j+1)-2) ≤ (rounded 4 (tailPower N-2) : ℚ)/scale := by
      have h := rounded_upper (k:=4) (d:=tailPower N-2) (by omega)
      rw [Nat.cast_sub (by omega : 2 ≤ tailPower N)] at h
      simpa only [tailPower, j, Nat.cast_pow, Nat.cast_ofNat] using h
    calc
      _ ≤ (∑ q ∈ E, mass q) + 4 / ((2:ℚ)^(j+1)-2) := hs
      _ ≤ _ := add_le_add hlo htail
      _ = (mersenneCost N : ℚ)/scale := by simp only [mersenneCost, Nat.cast_add, add_div]
  have node_mass {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q) :
      (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := by
    classical
    let P := (roots R).filter (fun q => oddPart q = 1)
    let M := (roots R).filter (fun q => ¬oddPart q = 1)
    let v := hits N L
    let donor := fun q => label L (oddPart q)
    let w := fun p => rounded 2 (lower N L v p-1)
    have hpL : ∀ p ∈ L, Nat.Prime p := fun p hp => (hL p hp).1
    have hD := ledger_pos hpL
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hqm (q : ℕ) (hq : q ∈ roots R) :
        q ∈ R ∧ ∀ r ∈ R, ¬r ∣ q+1 := Finset.mem_filter.mp hq
    have hform (q : ℕ) (hq : q ∈ roots R) :=
      root_form hcap hR (hqm q hq).1 (hqm q hq).2
    have hPow (q : ℕ) (hq : q ∈ P) : q+1 = 2^(q+1).factorization 2 := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have h : q+1 = 2^(q+1).factorization 2 * oddPart q := (hform q hr).2.2
      simpa only [ho,mul_one] using h
    have pure : ∑ q ∈ P, mass q ≤ (mersenneCost N : ℚ)/scale := by
      apply pure_cost P hN (fun q hq => hfloor q (hqm q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => ⟨_,hPow q hq⟩)
      intro q hq hH
      have hr := (Finset.mem_filter.mp hq).1
      have hm := (hqm q hr).1
      apply List.mem_map.mpr
      refine ⟨⟨q,1,(q+1).factorization 2⟩,?_,rfl⟩
      exact mem_row_of_form (by decide) (hform q hr).1 (by simpa using hPow q hq)
        (hfloor q hm) hH (screen_prime (hR q hm).1 (helig q hm))
    have hlabel (q : ℕ) (hq : q ∈ M) : donor q ∈ L ∧ donor q ∣ oddPart q := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      exact label_dvd_mem ho (hform q hr).2.1 hpL
    have hMsub : M ⊆ R := fun q hq => (hqm q (Finset.mem_filter.mp hq).1).1
    have count (p : ℕ) (hp : p ∈ L.toFinset) :
        (M.filter (fun q => donor q = p)).card ≤ L.count p := by
      let T := M.filter (fun q => donor q = p)
      have ht : T ⊆ R := fun q hq => hMsub (Finset.mem_filter.mp hq).1
      have hroots : ∀ q ∈ T, ∀ r ∈ R, ¬r ∣ q+1 :=
        fun q hq => (hqm q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
      have hch : ∀ q ∈ T, p ∣ oddPart q := by
        intro q hq
        obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
        simpa only [←hd] using (hlabel q hm).2
      have hk := charge_card hcap hD.ne' (hpL p (List.mem_toFinset.mp hp))
        (fun r hr => (hR r hr).1) ht hroots hch
      simpa only [ledger_count L hpL] using hk
    have hv : ∀ r ∈ v, N ≤ r.1 := fun r hr =>
      (hits_spec (fun p hp => (hpL p hp).pos) hr).1
    have hmixed (q : ℕ) (hq : q ∈ M) : mass q ≤ (w (donor q) : ℚ)/scale := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have hm := hqm q hr
      have hle : lower N L v (donor q) ≤ q := by
        by_cases h : q ≤ 64*N
        · have hit := root_mem_hits hcap hR hpL hm.1 hm.2 (helig q hm.1) (hfloor q hm.1) h
          exact lower_le_hit hit ho
        · exact (lower_le_cap N L v (donor q)).trans (by omega)
      exact atom_bound (hN.trans (lower_range (donor q) hv)) hle
    have hm := charge_bound M L.toFinset donor (fun p => L.count p)
      (fun p => (w p : ℚ)/scale) (fun q hq => List.mem_toFinset.mpr (hlabel q hq).1)
      count (fun _ _ => div_nonneg (by positivity) hscale.le) hmixed
    have heq : (∑ p ∈ L.toFinset, (L.count p : ℚ) * ((w p : ℚ)/scale)) =
        ((L.map w).sum : ℚ)/scale := by
      rw [← ledger_sum L.toFinset w L (fun p hp => List.mem_toFinset.mpr hp)]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div, mul_div_assoc]
    rw [heq] at hm
    have hs := Finset.sum_filter_add_sum_filter_not (roots R) (fun q => oddPart q = 1) mass
    change (∑ q ∈ P, mass q) + (∑ q ∈ M, mass q) = _ at hs
    rw [←hs]
    calc
      _ ≤ (mersenneCost N : ℚ)/scale + ((L.map w).sum : ℚ)/scale := add_le_add pure hm
      _ = _ := by
        change _ = ((mersenneCost N + (L.map w).sum : ℕ) : ℚ)/scale
        have hs : ((mersenneCost N + (L.map w).sum : ℕ) : ℚ) =
            (mersenneCost N : ℚ) + ((L.map w).sum : ℚ) := Nat.cast_add _ _
        exact (add_div (mersenneCost N : ℚ) ((L.map w).sum : ℚ) (scale : ℚ)).symm.trans
          (congrArg (fun x : ℚ => x/(scale : ℚ)) hs.symm)
  have list_prod_pos {L : List ℕ} (hp : ∀ p ∈ L, 0 < p) : 0 < L.prod := by
    induction L with
    | nil => decide
    | cons r L ih =>
      exact Nat.mul_pos (hp r (by simp)) (ih (fun p h => hp p (List.mem_cons_of_mem _ h)))
  have pick_sources {x : Option Hit} {h r : Hit}
      (he : pick x h = some r) : r = h ∨ x = some r := by
    cases x with
    | none => exact Or.inl (Option.some.inj he).symm
    | some s =>
      by_cases hs : h.1 < s.1
      · exact Or.inl (Option.some.inj (by simpa only [pick,if_pos hs] using he)).symm
      · exact Or.inr (by simpa only [pick,if_neg hs] using he)
  have foldPick_sources {v : List Hit} {x : Option Hit} {r : Hit}
      (he : v.foldl pick x = some r) : r ∈ v ∨ x = some r := by
    induction v generalizing x with
    | nil => exact Or.inr he
    | cons h v ih =>
      rcases ih (x := pick x h) he with hr | hr
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · rcases pick_sources hr with hr | hx
        · exact Or.inl (List.mem_cons.mpr (Or.inl hr))
        · exact Or.inr hx
  have pick_keep {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b) :
      AtMost (pick x h) b := by
    obtain ⟨s,rfl,hs⟩ := hx
    by_cases e : h.1 < s.1
    · exact ⟨h,by simp [pick,e],e.le.trans hs⟩
    · exact ⟨s,by simp [pick,e],hs⟩
  have pick_new {x : Option Hit} (h : Hit) : AtMost (pick x h) h.1 := by
    cases x with
    | none => exact ⟨h,rfl,le_rfl⟩
    | some s =>
      by_cases e : h.1 < s.1
      · exact ⟨h,by simp [pick,e],le_rfl⟩
      · exact ⟨s,by simp [pick,e],le_of_not_gt e⟩
  have foldPick_keep (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b) :
      AtMost (v.foldl pick x) b := by
    induction v generalizing x with
    | nil => exact hx
    | cons h v ih => exact ih (pick_keep h hx)
  have foldPick_new {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v) :
      AtMost (v.foldl pick x) h.1 := by
    induction v generalizing x with
    | nil => simp at hh
    | cons r v ih =>
      rcases List.mem_cons.mp hh with hr | hr
      · subst r
        exact foldPick_keep v (pick_new h)
      · exact ih (pick x r) hr
  have firstHit_mem {v : List Hit} {r : Hit} (h : firstHit v = some r) : r ∈ v := by
    rcases foldPick_sources (v := v) (x := none) h with hr | hr
    · exact hr
    · cases hr
  have firstHit_min {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v) : r.1 ≤ h.1 := by
    obtain ⟨s,es,hs⟩ := foldPick_new none hh
    have he : some r = some s := hr.symm.trans es
    rw [Option.some.inj he]
    exact hs
  have firstHit_none {v : List Hit} (h : firstHit v = none) : ∀ r, r ∉ v := by
    intro r hr
    obtain ⟨s,es,_⟩ := foldPick_new none hr
    have : (none : Option Hit) = some s := h.symm.trans es
    cases this
  have accZero (s : St) : accepted 0 s = false := rfl
  have accSucc (k : ℕ) (s : St) : accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := rfl
  have accepted_sound (P : St → Prop)
      (move : ∀ s, P s → match step s with
        | .inl _ => False
        | .inr (.inl v) => P v
        | .inr (.inr (_,v,w)) => P v ∨ P w) :
      ∀ fuel s, accepted fuel s = true → ¬P s := by
    intro fuel
    induction fuel with
    | zero => intro s h; simp only [accZero, Bool.false_eq_true] at h
    | succ n ih =>
      intro s h hs
      have hm := move s hs
      rw [accSucc] at h
      cases he : step s with
      | inl flag => simpa only [he] using hm
      | inr rest =>
        cases rest with
        | inl v =>
          exact ih v (by simpa only [he] using h) (by simpa only [he] using hm)
        | inr c =>
          rcases c with ⟨r,v,w⟩
          have both : accepted n v = true ∧ accepted n w = true := by
            simpa only [he,Bool.and_eq_true] using h
          rcases (show P v ∨ P w by simpa only [he] using hm) with hv | hw
          · exact ih v both.1 hv
          · exact ih w both.2 hw
  have donor_pos {s : St} {R : Finset ℕ} (M : Model s R) :
      0 < s.2.1.prod := list_prod_pos (fun p hp => (M.2.2.2.1 p hp).1.pos)
  have state_cutoff_le {s : St} {R : Finset ℕ}
      (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p) :
      ∀ p ∈ R, cutoff s ≤ p := fun p hp => max_le (hN p hp) (cutoff_floor E hp)
  have cutoff_six {s : St} {R : Finset ℕ} (M : Model s R) :
      3 ≤ cutoff s := M.2.2.2.2.2.2.2.1.trans (le_max_left _ _)
  have covered {s : St} {R : Finset ℕ} (M : Model s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s) :
      (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
    obtain ⟨hp,hroot⟩ := Finset.mem_filter.mp hr
    exact root_mem_hits M.2.1 M.2.2.1 (fun t ht => (M.2.2.2.1 t ht).1)
      hp hroot (M.2.2.2.2.2.1 p hp) (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1 p hp) hhi
  have first_le_residual {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      ∀ p ∈ R, v.1 ≤ p := by
    have hbound := (hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) (firstHit_mem hf)).2.1
    apply root_floor M.2.2.1
    intro p hp
    by_cases hi : p ≤ 64*cutoff s
    · exact firstHit_min hf (covered M hp hi)
    · omega
  have empty_window {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
    apply root_floor M.2.2.1
    intro p hp
    by_contra! hl
    exact firstHit_none hf _ (covered M hp (by omega))
  have skip_model {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 3 ≤ k+1) : Model (skip s k) R := ⟨M.1,M.2.1,M.2.2.1,M.2.2.2.1,M.2.2.2.2.1,M.2.2.2.2.2.1,hf,hk,M.2.2.2.2.2.2.2.2⟩
  have jump_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      Model (skip s (64*cutoff s)) R := by
    have hc := cutoff_six M
    exact skip_model M (empty_window M hf) (by omega)
  have first_is_root {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : ∀ r ∈ R, ¬r ∣ v.1+1 := by
    have hfloor := first_le_residual M hf
    have hodd := (M.2.2.1 v.1 hq).1.eq_two_or_odd.resolve_left (M.2.2.1 v.1 hq).2
    have heven : 2 ∣ v.1+1 := by omega
    intro r hr hd
    have hrp := M.2.2.1 r hr
    have hc : Nat.Coprime 2 r :=
      (Nat.coprime_primes Nat.prime_two hrp.1).mpr hrp.2.symm
    have hdbl := Nat.le_of_dvd (by omega : 0 < v.1+1) (hc.mul_dvd_of_dvd_of_dvd heven hd)
    have H := hfloor r hr
    have hp := hrp.1.two_le
    omega
  have present_model {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : Model (take s v) (R.erase v.1) := by
    have hhit := firstHit_mem hf
    have hfloor := first_le_residual M hf
    have hcan := hits_canonical M.2.2.2.1 hhit
    obtain ⟨hlo,_,_,_,hform⟩ := hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) hhit
    have ht : 0 < v.2.1 := by
      rw [hcan.1]
      exact Nat.ordCompl_pos 2 (by omega : v.1+1 ≠ 0)
    have hdiv : v.2.1 ∣ s.2.1.prod := by
      rw [hcan.1]
      exact root_dvd M.2.1 (fun p hp => (M.2.2.1 p hp).1) hq (first_is_root M hf hq)
    have hsplit := debit_prod s.2.1 v.2.1 (fun p hp => (M.2.2.2.1 p hp).1) hdiv
    have E := take_interval M.1 hq ht hform hsplit
    have C := take_root M.2.1 hq (D' := (debit s.2.1 v.2.1).prod)
      (hsplit.trans (congrArg (fun t => t * (debit s.2.1 v.2.1).prod) hcan.1))
    have old {p : ℕ} (hp : p ∈ R.erase v.1) : p ∈ R := Finset.mem_of_mem_erase hp
    have hcredit {p : ℕ} (hp : p ∈ (take s v).2.1) :
        p ∈ s.2.1 ∨ p = v.1 := by
      rcases List.mem_append.mp hp with hd | hq'
      · exact Or.inl (mem_of_mem_debit hd)
      · exact Or.inr (List.mem_singleton.mp hq')
    refine ⟨?_,?_,(fun p hp => M.2.2.1 p (old hp)),?_,?_,
      (fun p hp => M.2.2.2.2.2.1 p (old hp)),?_,?_,
      (fun r hr p hp q hq' => M.2.2.2.2.2.2.2.2 r (old hr) p (old hp) q (old hq'))⟩
    · simpa [take,List.prod_append] using E
    · simpa [take,List.prod_append] using C
    · intro p hp
      rcases hcredit hp with hold | rfl
      · exact M.2.2.2.1 p hold
      · exact M.2.2.1 _ hq
    · intro p hp hrem
      rcases hcredit hp with hold | heq
      · exact M.2.2.2.2.1 p hold (old hrem)
      · exact (Finset.ne_of_mem_erase hrem) heq
    · intro p hp
      have hn := hfloor p (old hp)
      have hne := Finset.ne_of_mem_erase hp
      change v.1+1 ≤ p
      omega
    · have hc := cutoff_six M
      change 3 ≤ v.1+1
      omega
  have fork_model {s : St} {R : Finset ℕ} {v : Hit} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      Model (skip s v.1) R ∨ Model (take s v) (R.erase v.1) := by
    by_cases hq : v.1 ∈ R
    · exact Or.inr (present_model M hf hq)
    · left
      apply skip_model M
      · intro p hp
        have hle := first_le_residual M hf p hp
        have hne : p ≠ v.1 := by rintro rfl; exact hq hp
        omega
      · have hc := cutoff_six M
        have hlo := (hits_spec (fun p hp => (M.2.2.2.1 p hp).1.pos) (firstHit_mem hf)).1
        omega
  have step_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => Model v R
      | .inr (.inr (h,v,w)) => Model v R ∨ Model w (R.erase h.1) := by
    have habove : ¬high (den s) ≤ lin s.2.2 := not_le_of_gt (state_head M.1)
    by_cases hd : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true
    · have hs : step s = .inl false := by simp only [step,if_neg habove,if_pos hd]
      simpa only [hs] using hdef hd
    · cases hf : firstHit (hits (cutoff s) s.2.1) with
      | none =>
        have hs : step s = .inr (.inl (skip s (64*cutoff s))) := by simp only [step,if_neg habove,if_neg hd,hf]
        simpa only [hs] using jump_model M hf
      | some v =>
        have hs : step s = .inr (.inr (v,skip s v.1,take s v)) := by
          simp only [step,if_neg habove,if_neg hd,hf]
        simpa only [hs] using fork_model M hf
  have move (s : St)
      (hs : ∃ R : Finset ℕ, Model s R) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => ∃ R : Finset ℕ, Model v R
      | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model v R) ∨ (∃ R : Finset ℕ, Model w R) := by
    obtain ⟨R,M⟩ := hs
    have sem := step_model M (by
      intro hdv
      have hN : 2 ≤ cutoff s := (show 2 ≤ s.1 by have := M.2.2.2.2.2.2.2.1; omega).trans (le_max_left _ _)
      have hmass := node_mass hN M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2.2.1
        (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1)
      have hn : lin s.2.2*scale < low s.2.1.prod*(scale-totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) := of_decide_eq_true hdv
      have hspos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
      obtain ⟨hscale,hchk⟩ := checked_below (by decide : 0 < scale) hn
      exact Core19181Reflection.reject_node M.2.2.1 M.2.2.2.2.2.2.2.2 (by positivity)
        (lower_gain M.1 (donor_pos M) (fun p hp => (M.2.2.1 p hp).1.pos)) hmass
        ((div_lt_one hspos).mpr (by exact_mod_cast hscale)) hchk)
    cases he : step s with
    | inl _ => simpa only [he] using sem
    | inr right =>
      cases right with
      | inl v => exact ⟨R, by simpa only [he] using sem⟩
      | inr branch =>
        obtain ⟨h,v,w⟩ := branch
        have alt : Model v R ∨ Model w (R.erase h.1) := by simpa only [he] using sem
        exact alt.elim (fun hv => Or.inl ⟨R,hv⟩) (fun hw => Or.inr ⟨R.erase h.1,hw⟩)
  have accepted_impossible {fuel : ℕ} {s : St} {R : Finset ℕ}
      (checked : accepted fuel s = true) (M : Model s R) : False := accepted_sound (fun s => ∃ R : Finset ℕ, Model s R) move
      fuel s checked ⟨R,M⟩
  have unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
      (capacity : Capacity R D) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
    intro r hR p hp q hq hd he
    by_contra hne
    have hprime := (hr r hR).1
    have h2 : ¬2 ∣ r := fun h =>
      (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
    have hsub : ({p,q} : Finset ℕ) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rwa [Finset.mem_singleton.mp hx]
    have hpair : oddPart p*oddPart q ∣ ∏ v ∈ R,oddPart v := by
      have h := Finset.prod_dvd_prod_of_subset _ _ oddPart hsub
      simpa only [Finset.prod_pair hne] using h
    have rr : r*r ∣ D*∏ v ∈ R,v :=
      ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
        (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
    rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
    have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
    rcases hprime.dvd_mul.mp leftover with h | h
    · exact (hr r hR).2.2 h
    · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
      exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
  have root_interval {R : Finset ℕ} (hp : ∀ p ∈ R,0<p) {D : ℕ}
      (l : (low D:ℚ) ≤ (lin 0:ℚ)*gain R)
      (u : (lin 0:ℚ)*gain R < (high D:ℚ)) : invariant 0 D R := by
    have pos : (0:ℚ) < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
    have l' := mul_le_mul_of_nonneg_right l pos.le
    have u' := mul_lt_mul_of_pos_right u pos
    rw [mul_assoc,gain_cross hp] at l' u'
    constructor
    · apply (Nat.cast_le (α := ℚ)).mp
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using l'
    · apply (Nat.cast_lt (α := ℚ)).mp
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using u'
  have calculation : ∃ fuel, accepted fuel (3,initialL,0) = true := by
    refine ⟨15,?_⟩ <;> decide +kernel
  have from_root {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/16777216) ≤ gain R)
      (hhi : gain R < target*(1+1/16777216)) : False := by
    obtain ⟨fuel,verified⟩ := calculation
    apply accepted_impossible verified (R := R)
    have supplies : ∀ q ∈ initialL, q.Prime ∧ q≠2 := by
      simp [initialL] <;> norm_num
    have external : ∀ p ∈ initialL,p ∉ R := by
      intro p hP hR
      have ex := he p hR
      apply ex
      simp only [initialL, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hP <;>
        simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto
    have un : ∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ ¬p ∣ initialL.prod := by
      intro p hR
      refine ⟨(hp p hR).1,(hp p hR).2,?_⟩
      intro dvd
      exact external p (prime_mem_of_dvd_list (hp p hR).1 (fun q h => (supplies q h).1) dvd) hR
    have lower : (low initialL.prod : ℚ) ≤ (lin 0:ℚ)*gain R := by
      norm_num [low,lin,coefficient,initialL,target] at hlo ⊢ <;> linarith
    have upper : (lin 0:ℚ)*gain R < (high initialL.prod : ℚ) := by
      norm_num [high,lin,coefficient,initialL,target] at hhi ⊢ <;> linarith
    refine ⟨root_interval (fun q h => (hp q h).1.pos) lower upper,hc,hp,supplies,external,he,?_,(show 3 ≤ 3 from le_rfl),unique_consumers un hc⟩
    intro p h
    have x := (hp p h).1.two_le
    have y := (hp p h).2
    change 3 ≤ p
    omega
  exact @from_root


end Core3ThirteenMass


namespace Core1594323Groups

private theorem seed_windows {r t B : ℕ} (ht : 24≤t) (hr : 1≤r)
    (hb : 2^(r*t)+1=(2^t+1)*B) :
    0 < (B:ℚ) ∧ (1-1/16777216)*(B:ℚ)<(2:ℚ)^((r-1)*t) ∧
      (2:ℚ)^((r-1)*t)<(1+1/16777216)*(B:ℚ) ∧
      (1-1/16777216)*((2:ℚ)^t+1)<(2:ℚ)^t ∧ (2:ℚ)^t<(1+1/16777216)*((2:ℚ)^t+1) := by
  let x := (2:ℚ)^t
  let y := (2:ℚ)^((r-1)*t)
  have hx : (16777216:ℚ) ≤ x := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ht
    norm_num at h
    exact h
  have hy : 1≤y := by dsimp only [y]; exact one_le_pow₀ (by norm_num)
  have hexp : r*t = t+(r-1)*t := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    simp [Nat.succ_mul,Nat.add_comm]
  have hc : (2:ℚ)^(r*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast hb
  rw [hexp,pow_add] at hc
  change x*y+1=(x+1)*B at hc
  have hBnat : B≠0 := by rintro rfl; simp at hb
  have hB : (0:ℚ)<B := by exact_mod_cast (Nat.pos_of_ne_zero hBnat)
  have hbl : (B:ℚ)≤y := by
    apply le_of_mul_le_mul_left (a := x+1) _ (by linarith : 0 < x+1)
    linarith
  change 0<(B:ℚ) ∧ (1-1/16777216)*(B:ℚ)<y ∧ y<(1+1/16777216)*(B:ℚ) ∧
    (1-1/16777216)*(x+1)<x ∧ x<(1+1/16777216)*(x+1)
  refine ⟨hB,by linarith,?_,by linarith,by linarith⟩
  nlinarith [mul_nonneg (show 0≤x-16777216 by linarith) (sub_nonneg.mpr hbl)]

private theorem mem_prime {S : Finset ℕ} (hp : ∀q∈S, q.Prime ∧ q≠2) {p : ℕ}
    (h : p.Prime) (hd : p∣∏q∈S,q) : p∈S := by
  obtain ⟨q,hq,hdiv⟩ := (h.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  simpa only [((hp q hq).1.dvd_iff_eq h.ne_one).mp hdiv] using hq

private theorem charge_three {S : Finset ℕ} {A d : ℕ} (hp : ∀q∈S, q.Prime ∧ q≠2)
    (h3 : 3∉S) (hb : A*(∏q∈S,ordCompl[2](q+1))=d*∏q∈S,q)
    (hn : 3∣ A*(∏q∈S,ordCompl[2](q+1))) : 3∣d := by
  rw [hb] at hn
  exact ((by decide : Nat.Prime 3).dvd_mul.mp hn).resolve_right (fun h => h3 (mem_prime hp (by decide) h))

private theorem exact_round {E l : ℕ} {A C z : ℚ}
    (hA : 0<A) (hC : 1≤C) (hcap : C<(2:ℚ)/(32768/19683))
    (hlo : (1-1/16777216)*A < (2:ℚ)^l) (hhi : (2:ℚ)^l < (1+1/16777216)*A)
    (hz : 0<z) (hs : z*(1+1/16777216)<2) (ht : (2:ℚ)/(32768/19683) < 2*z*(1-1/16777216))
    (rep : A*C=(2:ℚ)^E*z) :
    A*C=(2:ℚ)^l*z := by
  have lead : E=l := by
    rcases lt_trichotomy E l with h|h|h
    · have hh : (2:ℚ)^(E+1) ≤ 2^l := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hz.le
      have h1 := mul_lt_mul_of_pos_right hhi hz
      have h2 := mul_lt_mul_of_pos_left hs hA
      have h3 := mul_le_mul_of_nonneg_left hC hA.le
      nlinarith only [rep,h0,h1,h2,h3]
    · exact h
    · have hh : (2:ℚ)^(l+1) ≤ 2^E := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hz.le
      have h1 := mul_lt_mul_of_pos_right hlo (mul_pos (by norm_num : (0:ℚ)<2) hz)
      have h2 := mul_lt_mul_of_pos_left ht hA
      have h3 := mul_lt_mul_of_pos_left hcap hA
      nlinarith only [rep,h0,h1,h2,h3]
  simpa only [lead] using rep

private theorem round {E l : ℕ} {A C z : ℚ}
    (hA : 0<A) (hC : 1≤C) (hcap : C<(2:ℚ)/(32768/19683))
    (hlo : (1-1/16777216)*A < (2:ℚ)^l) (hhi : (2:ℚ)^l < (1+1/16777216)*A)
    (hz : 0<z) (hs : z*(1+1/16777216)<2) (ht : (2:ℚ)/(32768/19683) < 2*z*(1-1/16777216))
    (rep : A*C=(2:ℚ)^E*z) :
    z*(1-1/16777216)<C ∧ C<z*(1+1/16777216) := by
  have lead : E=l := by
    rcases lt_trichotomy E l with h|h|h
    · have hh : (2:ℚ)^(E+1) ≤ 2^l := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hz.le
      have h1 := mul_lt_mul_of_pos_right hhi hz
      have h2 := mul_lt_mul_of_pos_left hs hA
      have h3 := mul_le_mul_of_nonneg_left hC hA.le
      nlinarith only [rep,h0,h1,h2,h3]
    · exact h
    · have hh : (2:ℚ)^(l+1) ≤ 2^E := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hz.le
      have h1 := mul_lt_mul_of_pos_right hlo (mul_pos (by norm_num : (0:ℚ)<2) hz)
      have h2 := mul_lt_mul_of_pos_left ht hA
      have h3 := mul_lt_mul_of_pos_left hcap hA
      nlinarith only [rep,h0,h1,h2,h3]
  rw [lead] at rep
  constructor
  · apply lt_of_mul_lt_mul_left (a:=A) _ hA.le
    calc A*(z*(1-1/16777216)) = ((1-1/16777216)*A)*z := by ring
      _ < (2:ℚ)^l*z := mul_lt_mul_of_pos_right hlo hz
      _ = A*C := rep.symm
  · apply lt_of_mul_lt_mul_left (a:=A) _ hA.le
    calc A*C = (2:ℚ)^l*z := rep
      _ < ((1+1/16777216)*A)*z := mul_lt_mul_of_pos_right hhi hz
      _ = A*(z*(1+1/16777216)) := by ring

private theorem divisors {v : ℕ} (hd : v∣6561) :
    v=1 ∨ v=3 ∨ v=9 ∨ v=27 ∨ v=81 ∨ v=243 ∨ v=729 ∨ v=2187 ∨ v=6561 := by
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
    (show v∣3^8 from hd)
  interval_cases i <;> norm_num

/-- Split the binary seed and bound each group, including the full undebited
denominator on the second side. The neutral side has dyadic exponent exactly
(m−1)t and is handled by the Mersenne path estimate. -/
theorem incompatible {m t : ℕ} {P : Finset ℕ}
    (hm : 3≤ m) (oddm : Odd m) (ht : 24≤t)
    (hp : ∀q∈P,q.Prime∧q≠2) (he : ∀q∈P,q∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (hb : (2^(m*t)+1)*(∏q∈P,ordCompl[2](q+1))=19683*(∏q∈P,q))
    (hmass : (∏q∈P,(1+1/(q:ℚ)))<(2:ℚ)/(32768/19683))
    (first : ∀ (T : Finset ℕ) (d : ℕ), T⊆P → d∣19683 →
      (2^t+1)*(∏q∈T,ordCompl[2](q+1))=d*(∏q∈T,q) → 3∣d)
    (neutral : ∀ (U : Finset ℕ) (B : ℕ), (∀q∈U,q.Prime∧q≠2) →
      2^(m*t)+1=(2^t+1)*B → B*(∏q∈U,ordCompl[2](q+1))=(∏q∈U,q) →
      (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t) → False) : False := by
  have hmult := oddm.nat_add_dvd_pow_add_pow (2^t : ℕ) 1
  rw [one_pow,←pow_mul,Nat.mul_comm t m] at hmult
  obtain ⟨B,hseed⟩ := hmult
  have split := NinthRouting.split_support P hp (A:=2^t+1) (B:=B) (D:=19683)
  simp only [Nat.add_comm 1] at split
  rw [hseed] at hb
  obtain ⟨T,U,d,e,dis,un,de,dt,eu⟩ := split hb
  have subT : T⊆P := un ▸ Finset.subset_union_left
  have subU : U⊆P := un ▸ Finset.subset_union_right
  have pT (q : ℕ) (h : q∈T) := hp q (subT h)
  have pU (q : ℕ) (h : q∈U) := hp q (subU h)
  have eT (q : ℕ) (h : q∈T) := he q (subT h)
  have eU (q : ℕ) (h : q∈U) := he q (subU h)
  have d3 := first T d subT (by rw [←de];exact dvd_mul_right _ _) dt
  obtain ⟨v,rfl⟩ := d3
  have dve : v*e=6561 := by nlinarith only [de]
  have dv : v∣6561 := ⟨e,dve.symm⟩
  obtain ⟨bpos,blo,bhi,alo,ahi⟩ := seed_windows ht (by omega : 1≤ m) hseed
  have up {S : Finset ℕ} (s : S⊆P) := (Finset.prod_le_prod_of_subset_of_one_le s
    (fun q _ => zero_le_one.trans (NinthRouting.gain_one_le q)) (fun q _ _ => NinthRouting.gain_one_le q)).trans_lt hmass
  have capA := up subT
  have capB := up subU
  have unityA := Finset.one_le_prod fun q (_ : q∈T) => NinthRouting.gain_one_le q
  have unityB := Finset.one_le_prod fun q (_ : q∈U) => NinthRouting.gain_one_le q
  have capT : (∏q∈T,ordCompl[2](q+1)) ∣ (3*v)*(∏q∈T,q) := dt ▸ dvd_mul_left _ _
  have capU : (∏q∈U,ordCompl[2](q+1)) ∣ e*(∏q∈U,q) := eu ▸ dvd_mul_left _ _
  have ratioA := NinthRouting.group_ratio pT (A:=2^t+1) (d:=3*v)
  have ratioB := NinthRouting.group_ratio pU (A:=B) (d:=e)
  simp only [Nat.add_comm 1] at ratioA ratioB
  specialize ratioA dt
  specialize ratioB eu
  push_cast at ratioA ratioB
  have nearA {z:ℚ} {j:ℕ} (hj : z*2^j=3*v) (hz : 0<z) (hs : z*(1+1/16777216)<2)
      (hw : (2:ℚ)/(32768/19683)<2*z*(1-1/16777216)) :=
    round (by positivity) unityA capA alo ahi hz hs hw
      (show _ = (2:ℚ)^((∑q∈T,(q+1).factorization 2)+j)*z by rw [ratioA,←hj,pow_add];ring)
  have nearB {z:ℚ} {j:ℕ} (hj : z*2^j=e) (hz : 0<z) (hs : z*(1+1/16777216)<2)
      (hw : (2:ℚ)/(32768/19683)<2*z*(1-1/16777216)) :=
    round bpos unityB capB blo bhi hz hs hw
      (show _ = (2:ℚ)^((∑q∈U,(q+1).factorization 2)+j)*z by rw [ratioB,←hj,pow_add];ring)
  rcases divisors dv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have na := nearA (z:=(3/2:ℚ)) (j:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have na := nearA (z:=(9/8:ℚ)) (j:=3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Core3ThirteenMass.d9_excluded pT eT capT na.1.le na.2
  · have na := nearA (z:=(27/16:ℚ)) (j:=4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have na := nearA (z:=(81/64:ℚ)) (j:=6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have na := nearA (z:=(243/128:ℚ)) (j:=7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have na := nearA (z:=(729/512:ℚ)) (j:=9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have eqe : e=9 := by omega
    subst e
    have nb := nearB (z:=(9/8:ℚ)) (j:=3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Core3ThirteenMass.d9_excluded pU eU capU nb.1.le nb.2
  · have na := nearA (z:=(6561/4096:ℚ)) (j:=12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (not_lt_of_ge na.1.le) (capA.trans (by norm_num))
  · have eqe : e=1 := by omega
    subst e
    have ne : (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)*1 := exact_round bpos unityB capB blo bhi (z:=1) (by norm_num) (by norm_num) (by norm_num) (by simpa using ratioB)
    exact neutral U B pU hseed (by simpa only [one_mul] using eu) (by simpa using ne)
private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

private theorem residue_two_outside {q : ℕ} (hq : q.Prime) (h3 : q%3=2) : ¬q ∣ 19683 := by
  intro h
  have hd := hq.dvd_of_dvd_pow (show q∣3^9 from h)
  have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd
  omega

private theorem member_of_prod {T : Finset ℕ} {q : ℕ} (hp : ∀ p ∈ T,p.Prime)
    (hq : q.Prime) (h : q ∣ ∏ p ∈ T,p) : q∈T := by
  obtain ⟨p,hpT,hd⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hp p hpT)).mp hd]

/-- The left group at an even height necessarily uses a factor of three. -/
theorem left_spends_three {t d : ℕ} {T : Finset ℕ} (ht : Even t)
    (hp : ∀ p ∈ T,p.Prime) (no3 : 3∉T) (hd : d∣19683)
    (hb : (2^t+1)*(∏ p ∈ T,ordCompl[2](p+1))=d*(∏ p ∈ T,p)) : 3∣d := by
  obtain ⟨k,hk⟩ := ht
  have hres : (2:ℕ)^t%3=1 := by
    rw [show t=2*k by omega,pow_mul]
    simpa only [Nat.ModEq,one_pow,Nat.one_mod] using
      (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
  obtain ⟨q,hq,hseed,hq3⟩ := exists_prime_mod3 (2^t+1) (by rw [Nat.add_mod,hres])
  have rhs : q∣d*(∏ p ∈ T,p) := hb ▸ hseed.mul_right _
  have hmem : q∈T := member_of_prod hp hq ((hq.dvd_mul.mp rhs).resolve_left
    (fun h => residue_two_outside hq hq3 (h.trans hd)))
  have pay : 3∣∏ p ∈ T,ordCompl[2](p+1) :=
    (Nat.dvd_ordCompl_of_dvd_not_dvd (by omega : 3∣q+1) (by decide : ¬2∣3)).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => ordCompl[2](p+1)) hmem)
  exact (Nat.prime_three.dvd_mul.mp (hb ▸ pay.mul_left _)).resolve_right
    (fun h => no3 (member_of_prod hp Nat.prime_three h))


/-- The first group spends a copy of 3 for either parity of the smaller exponent. -/
theorem first_spends {t d : ℕ} {T : Finset ℕ} (hp : ∀q∈T,q.Prime∧q≠2) (no3 : 3∉T)
    (hd : d∣19683) (hb : (2^t+1)*(∏q∈T,ordCompl[2](q+1))=d*(∏q∈T,q)) : 3∣d := by
  rcases Nat.even_or_odd t with ev|od
  · exact left_spends_three ev (fun q H => (hp q H).1) no3 hd hb
  · have a3 : 3∣2^t+1 := by simpa using od.nat_add_dvd_pow_add_pow 2 1
    exact charge_three hp no3 hb (dvd_mul_of_dvd_left a3 _)

end Core1594323Groups


namespace Core1594323Shape

/-- The odd part of the unitary divisor-sum balance at the exact core 3¹³ excludes
all odd composite exponents and all high mixed even exponents. -/
theorem residual {a : ℕ} {P : Finset ℕ} (low : 14≤a)
    (good : ∀p∈P,p.Prime ∧ p≠2 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^a+1)*(∏p∈P,ordCompl[2](p+1))=19683*(∏p∈P,p))
    (mass : (∏p∈P,(1+1/(p:ℚ))) < 19683/16384) :
    (Odd a → a.Prime) ∧ (5≤a.factorization 2 → a=2^(a.factorization 2)) := by
  have hp (p : ℕ) (h : p∈P) : p.Prime ∧ p≠2 := ⟨(good p h).1,(good p h).2.1⟩
  have ex (p : ℕ) (h : p∈P) := (good p h).2.2
  have cap : (∏p∈P,(1+1/(p:ℚ))) < (2:ℚ)/(32768/19683) := mass.trans_le (by norm_num)
  have charge {t : ℕ} (T : Finset ℕ) (d : ℕ) (sub : T⊆P) (hd : d∣19683)
      (hb : (2^t+1)*(∏q∈T,ordCompl[2](q+1))=d*(∏q∈T,q)) : 3∣d :=
    Core1594323Groups.first_spends (fun q h => hp q (sub h))
      (fun h => ex 3 (sub h) (by decide)) hd hb
  constructor
  · intro odda
    by_contra composite
    obtain ⟨m,t,amt,_,om,ot,hm,ht⟩ := Core1594323Small.of_residual odda composite
      (by omega) (fun p h => (hp p h).1) (fun h => ex 5 h (by decide))
      (fun h => ex 7 h (by decide)) (fun h => ex 19 h (by decide)) bal
    rw [amt] at bal
    apply Core1594323Groups.incompatible hm om ht hp ex bal cap charge
    exact fun _ _ pu seed hb gain => CompositeNeutral.excluded (by omega) ot hm pu seed hb gain
  · intro high
    by_contra mixed
    obtain ⟨m,om,hm,amt⟩ := EvenCoreLeft.odd_factor (by omega : 0<a) mixed
    have ht : 24≤2^(a.factorization 2) := by
      have hh := Nat.pow_le_pow_right (by decide : 0<2) high
      omega
    rw [amt] at bal
    apply Core1594323Groups.incompatible hm om ht hp ex bal cap charge
    exact fun _ _ pu seed hb gain => EvenNeutral.excluded (by omega) rfl hm pu seed hb gain

/-- At the exact odd powerful core 3¹³, an odd binary exponent must be prime.
If 32 divides the binary exponent, it must be a pure power of two. -/
theorem unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (3^13 : ℕ)) :
    let a := n.factorization 2
    (Odd a → a.Prime) ∧ (5≤a.factorization 2 → a=2^(a.factorization 2)) := by
  obtain ⟨_,low,hp,_,bal,mass⟩ := Core1594323Seed.of_unitary_perfect hn hc
  exact residual low hp bal mass

end Core1594323Shape


/- The finite sieve and Fermat input are due to @adammcarter, with the
exponent-13 branch certificates of @Dugongue. This specializes PR 9734 and
its merged parents to the surviving shapes. Each seed now needs just one
shift path to a member of the already consumed fixed block. -/
namespace Core1594323Sieve

private theorem pow_binary {M : Type*} [Monoid M] (z : M) (n : ℕ) :
    z^n = npowBinRec n z := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ p ∈ L, Nat.Prime p) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p L ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp p List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hp r (List.mem_cons_of_mem p hr)) h))

private theorem lucas_factors (n : ℕ) (b : ZMod n) (L : List ℕ)
    (hs : L.prod = n-1)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hfull : npowBinRec (n-1) b = 1)
    (hshort : L.all (fun p => decide (npowBinRec ((n-1)/p) b ≠ 1)) = true) :
    n.Prime := by
  apply lucas_primality n b
  · rwa [pow_binary]
  · intro q hq hd
    rw [← hs] at hd
    have hmem := prime_mem_factors hq L hp hd
    rw [pow_binary]
    exact of_decide_eq_true (List.all_eq_true.mp hshort q hmem)

private theorem primes_nil : ∀ p ∈ ([] : List ℕ), p.Prime := by simp
private theorem primes_cons {p : ℕ} {L : List ℕ} (pp : p.Prime)
    (pl : ∀ q ∈ L, q.Prime) : ∀ q ∈ p::L, q.Prime := by
  intro q h
  rcases List.mem_cons.mp h with rfl | r
  · exact pp
  · exact pl _ r

private theorem pr11131 : Nat.Prime 11131 :=
  lucas_factors _ 2 [2,3,5,7,53] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr11621 : Nat.Prime 11621 :=
  lucas_factors _ 2 [2,2,5,7,83] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr11903 : Nat.Prime 11903 :=
  lucas_factors _ 5 [2,11,541] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr12239 : Nat.Prime 12239 :=
  lucas_factors _ 13 [2,29,211] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr12391 : Nat.Prime 12391 :=
  lucas_factors _ 26 [2,3,5,7,59] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr12497 : Nat.Prime 12497 :=
  lucas_factors _ 3 [2,2,2,2,11,71] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr13903 : Nat.Prime 13903 :=
  lucas_factors _ 3 [2,3,7,331] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr14713 : Nat.Prime 14713 :=
  lucas_factors _ 5 [2,2,2,3,613] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr14867 : Nat.Prime 14867 :=
  lucas_factors _ 2 [2,7433] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)) (by decide +kernel) (by decide +kernel)

private theorem pr15073 : Nat.Prime 15073 :=
  lucas_factors _ 5 [2,2,2,2,2,3,157] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr15271 : Nat.Prime 15271 :=
  lucas_factors _ 11 [2,3,5,509] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr15619 : Nat.Prime 15619 :=
  lucas_factors _ 7 [2,3,19,137] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr16747 : Nat.Prime 16747 :=
  lucas_factors _ 2 [2,3,2791] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr17449 : Nat.Prime 17449 :=
  lucas_factors _ 14 [2,2,2,3,727] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr17657 : Nat.Prime 17657 :=
  lucas_factors _ 3 [2,2,2,2207] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr18773 : Nat.Prime 18773 :=
  lucas_factors _ 2 [2,2,13,19,19] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr20399 : Nat.Prime 20399 :=
  lucas_factors _ 7 [2,7,31,47] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr20857 : Nat.Prime 20857 :=
  lucas_factors _ 10 [2,2,2,3,11,79] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr21821 : Nat.Prime 21821 :=
  lucas_factors _ 2 [2,2,5,1091] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr23327 : Nat.Prime 23327 :=
  lucas_factors _ 5 [2,107,109] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr24781 : Nat.Prime 24781 :=
  lucas_factors _ 2 [2,2,3,5,7,59] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr29527 : Nat.Prime 29527 :=
  lucas_factors _ 3 [2,3,7,19,37] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr32381 : Nat.Prime 32381 :=
  lucas_factors _ 2 [2,2,5,1619] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr33629 : Nat.Prime 33629 :=
  lucas_factors _ 2 [2,2,7,1201] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr36709 : Nat.Prime 36709 :=
  lucas_factors _ 2 [2,2,3,7,19,23] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr40949 : Nat.Prime 40949 :=
  lucas_factors _ 2 [2,2,29,353] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr43691 : Nat.Prime 43691 :=
  lucas_factors _ 6 [2,5,17,257] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr50153 : Nat.Prime 50153 :=
  lucas_factors _ 3 [2,2,2,6269] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr55457 : Nat.Prime 55457 :=
  lucas_factors _ 3 [2,2,2,2,2,1733] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr59957 : Nat.Prime 59957 :=
  lucas_factors _ 2 [2,2,13,1153] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr65537 : Nat.Prime 65537 :=
  lucas_factors _ 3 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr71419 : Nat.Prime 71419 :=
  lucas_factors _ 2 [2,3,11903] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr11903 primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr75403 : Nat.Prime 75403 :=
  lucas_factors _ 3 [2,3,3,59,71] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr81197 : Nat.Prime 81197 :=
  lucas_factors _ 2 [2,2,53,383] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr92737 : Nat.Prime 92737 :=
  lucas_factors _ 5 [2,2,2,2,2,2,3,3,7,23] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr114689 : Nat.Prime 114689 :=
  lucas_factors _ 3 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,7] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr121369 : Nat.Prime 121369 :=
  lucas_factors _ 7 [2,2,2,3,13,389] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr137089 : Nat.Prime 137089 :=
  lucas_factors _ 11 [2,2,2,2,2,2,2,3,3,7,17] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr153649 : Nat.Prime 153649 :=
  lucas_factors _ 7 [2,2,2,2,3,3,11,97] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr155377 : Nat.Prime 155377 :=
  lucas_factors _ 5 [2,2,2,2,3,3,13,83] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr174763 : Nat.Prime 174763 :=
  lucas_factors _ 17 [2,3,3,7,19,73] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr177679 : Nat.Prime 177679 :=
  lucas_factors _ 6 [2,3,3,9871] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr188107 : Nat.Prime 188107 :=
  lucas_factors _ 3 [2,3,107,293] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr220553 : Nat.Prime 220553 :=
  lucas_factors _ 3 [2,2,2,19,1451] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr268501 : Nat.Prime 268501 :=
  lucas_factors _ 6 [2,2,3,5,5,5,179] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr274177 : Nat.Prime 274177 :=
  lucas_factors _ 5 [2,2,2,2,2,2,2,2,3,3,7,17] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr297371 : Nat.Prime 297371 :=
  lucas_factors _ 6 [2,5,131,227] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr319489 : Nat.Prime 319489 :=
  lucas_factors _ 23 [2,2,2,2,2,2,2,2,2,2,2,2,2,3,13] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr335567 : Nat.Prime 335567 :=
  lucas_factors _ 5 [2,7,11,2179] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr340337 : Nat.Prime 340337 :=
  lucas_factors _ 3 [2,2,2,2,89,239] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr414991 : Nat.Prime 414991 :=
  lucas_factors _ 6 [2,3,3,3,5,29,53] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr518411 : Nat.Prime 518411 :=
  lucas_factors _ 2 [2,5,47,1103] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr524287 : Nat.Prime 524287 :=
  lucas_factors _ 3 [2,3,3,3,7,19,73] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr553309 : Nat.Prime 553309 :=
  lucas_factors _ 6 [2,2,3,7,7,941] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr599479 : Nat.Prime 599479 :=
  lucas_factors _ 6 [2,3,11,31,293] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr606503 : Nat.Prime 606503 :=
  lucas_factors _ 5 [2,13,23327] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr23327 primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr623531 : Nat.Prime 623531 :=
  lucas_factors _ 2 [2,5,23,2711] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr649657 : Nat.Prime 649657 :=
  lucas_factors _ 5 [2,2,2,3,3,7,1289] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr699053 : Nat.Prime 699053 :=
  lucas_factors _ 2 [2,2,174763] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr174763 primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr845309 : Nat.Prime 845309 :=
  lucas_factors _ 2 [2,2,17,31,401] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr857029 : Nat.Prime 857029 :=
  lucas_factors _ 6 [2,2,3,71419] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr71419 primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr1001017 : Nat.Prime 1001017 :=
  lucas_factors _ 7 [2,2,2,3,3,13903] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr13903 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr1247063 : Nat.Prime 1247063 :=
  lucas_factors _ 5 [2,623531] (by decide)
    (primes_cons (by norm_num1) (primes_cons pr623531 primes_nil)) (by decide +kernel) (by decide +kernel)

private theorem pr1441883 : Nat.Prime 1441883 :=
  lucas_factors _ 2 [2,13,55457] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr55457 primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr1562887 : Nat.Prime 1562887 :=
  lucas_factors _ 3 [2,3,3,13,6679] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr1715533 : Nat.Prime 1715533 :=
  lucas_factors _ 11 [2,2,3,7,13,1571] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr2216897 : Nat.Prime 2216897 :=
  lucas_factors _ 3 [2,2,2,2,2,2,11,47,67] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr2424833 : Nat.Prime 2424833 :=
  lucas_factors _ 3 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,37] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr2489947 : Nat.Prime 2489947 :=
  lucas_factors _ 3 [2,3,414991] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr414991 primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr2749447 : Nat.Prime 2749447 :=
  lucas_factors _ 3 [2,3,3,7,21821] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr21821 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr2796203 : Nat.Prime 2796203 :=
  lucas_factors _ 5 [2,23,89,683] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr2821517 : Nat.Prime 2821517 :=
  lucas_factors _ 2 [2,2,449,1571] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr3350209 : Nat.Prime 3350209 :=
  lucas_factors _ 13 [2,2,2,2,2,2,3,17449] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr17449 primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr4506937 : Nat.Prime 4506937 :=
  lucas_factors _ 11 [2,2,2,3,7,139,193] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr4835539 : Nat.Prime 4835539 :=
  lucas_factors _ 2 [2,3,3,3,3,19,1571] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr5613799 : Nat.Prime 5613799 :=
  lucas_factors _ 15 [2,3,179,5227] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr6349531 : Nat.Prime 6349531 :=
  lucas_factors _ 3 [2,3,5,11,71,271] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr6700417 : Nat.Prime 6700417 :=
  lucas_factors _ 5 [2,2,2,2,2,2,2,3,17449] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr17449 primes_nil))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr6939437 : Nat.Prime 6939437 :=
  lucas_factors _ 2 [2,2,7,139,1783] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr7327657 : Nat.Prime 7327657 :=
  lucas_factors _ 19 [2,2,2,3,3,7,7,31,67] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr9959563 : Nat.Prime 9959563 :=
  lucas_factors _ 2 [2,3,3,553309] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr553309 primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr13631489 : Nat.Prime 13631489 :=
  lucas_factors _ 15 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,13] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr14102411 : Nat.Prime 14102411 :=
  lucas_factors _ 2 [2,5,7,29,6947] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr17735177 : Nat.Prime 17735177 :=
  lucas_factors _ 3 [2,2,2,2216897] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr2216897 primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr18754643 : Nat.Prime 18754643 :=
  lucas_factors _ 5 [2,229,40949] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr40949 primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr19628971 : Nat.Prime 19628971 :=
  lucas_factors _ 2 [2,3,5,73,8963] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr21321481 : Nat.Prime 21321481 :=
  lucas_factors _ 7 [2,2,2,3,5,177679] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr177679 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr22366891 : Nat.Prime 22366891 :=
  lucas_factors _ 3 [2,3,3,5,7,13,2731] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr35679139 : Nat.Prime 35679139 :=
  lucas_factors _ 10 [2,3,11,193,2801] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr45592577 : Nat.Prime 45592577 :=
  lucas_factors _ 3 [2,2,2,2,2,2,2,2,2,2,2,2,11131] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr11131 primes_nil))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr55515497 : Nat.Prime 55515497 :=
  lucas_factors _ 3 [2,2,2,6939437] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr6939437 primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr56409643 : Nat.Prime 56409643 :=
  lucas_factors _ 3 [2,3,3,3,71,14713] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr14713 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr67254877 : Nat.Prime 67254877 :=
  lucas_factors _ 2 [2,2,3,3,13,131,1097] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr101592497 : Nat.Prime 101592497 :=
  lucas_factors _ 3 [2,2,2,2,6349531] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr6349531 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr104124649 : Nat.Prime 104124649 :=
  lucas_factors _ 7 [2,2,2,3,53,109,751] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr247446349 : Nat.Prime 247446349 :=
  lucas_factors _ 2 [2,2,3,19,73,14867] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr14867 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr420778751 : Nat.Prime 420778751 :=
  lucas_factors _ 7 [2,5,5,5,5,7,19,2531] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr603867617 : Nat.Prime 603867617 :=
  lucas_factors _ 3 [2,2,2,2,2,11,1715533] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr1715533 primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr611065913 : Nat.Prime 611065913 :=
  lucas_factors _ 3 [2,2,2,1013,75403] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr75403 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr715827883 : Nat.Prime 715827883 :=
  lucas_factors _ 5 [2,3,7,11,31,151,331] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr825753601 : Nat.Prime 825753601 :=
  lucas_factors _ 23 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,5,7] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))))))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr1214251009 : Nat.Prime 1214251009 :=
  lucas_factors _ 7 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,193] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))))))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr1440990623 : Nat.Prime 1440990623 :=
  lucas_factors _ 5 [2,149,4835539] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr4835539 primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr2030149279 : Nat.Prime 2030149279 :=
  lucas_factors _ 3 [2,3,3,3,19,97,20399] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr20399 primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr2937316727 : Nat.Prime 2937316727 :=
  lucas_factors _ 5 [2,2833,518411] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr518411 primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr3853149761 : Nat.Prime 3853149761 :=
  lucas_factors _ 6 [2,2,2,2,2,2,5,719,16747] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr16747 primes_nil))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr5344743097 : Nat.Prime 5344743097 :=
  lucas_factors _ 15 [2,2,2,3,3,3,7,11,211,1523] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr9661881871 : Nat.Prime 9661881871 :=
  lucas_factors _ 11 [2,3,3,5,127,845309] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr845309 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr11281292593 : Nat.Prime 11281292593 :=
  lucas_factors _ 5 [2,2,2,2,3,163,1441883] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr1441883 primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr13455809771 : Nat.Prime 13455809771 :=
  lucas_factors _ 6 [2,5,13,83,1247063] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr1247063 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr30327152671 : Nat.Prime 30327152671 :=
  lucas_factors _ 3 [2,3,3,5,19,17735177] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr17735177 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr33057806959 : Nat.Prime 33057806959 :=
  lucas_factors _ 3 [2,3,3,11,757,220553] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr220553 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr56688613327 : Nat.Prime 56688613327 :=
  lucas_factors _ 3 [2,3,3,31,101592497] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr101592497 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr58745093521 : Nat.Prime 58745093521 :=
  lucas_factors _ 19 [2,2,2,2,3,5,29,61,179,773] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr70525124609 : Nat.Prime 70525124609 :=
  lucas_factors _ 3 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,33629] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr33629 primes_nil)))))))))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr71925114571 : Nat.Prime 71925114571 :=
  lucas_factors _ 2 [2,3,5,29527,81197] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr29527 (primes_cons pr81197 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr77158673929 : Nat.Prime 77158673929 :=
  lucas_factors _ 11 [2,2,2,3,3,3,7,73,699053] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr699053 primes_nil))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr88114244437 : Nat.Prime 88114244437 :=
  lucas_factors _ 2 [2,2,3,3,983,2489947] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr2489947 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr165768537521 : Nat.Prime 165768537521 :=
  lucas_factors _ 3 [2,2,2,2,5,47,2887,15271] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr15271 primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr197002597249 : Nat.Prime 197002597249 :=
  lucas_factors _ 7 [2,2,2,2,2,2,2,3,3,59,197,14713] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr14713 primes_nil)))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr219256122131 : Nat.Prime 219256122131 :=
  lucas_factors _ 6 [2,5,223,293,335567] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr335567 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr609216967367 : Nat.Prime 609216967367 :=
  lucas_factors _ 5 [2,7,7,7,17,19,2749447] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr2749447 primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr733803839347 : Nat.Prime 733803839347 :=
  lucas_factors _ 2 [2,3,2203,55515497] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr55515497 primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr1069660739759 : Nat.Prime 1069660739759 :=
  lucas_factors _ 17 [2,13,73,563,1001017] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr1001017 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr1275445943747 : Nat.Prime 1275445943747 :=
  lucas_factors _ 2 [2,13,227,12239,17657] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr12239 (primes_cons pr17657 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr2812085643403 : Nat.Prime 2812085643403 :=
  lucas_factors _ 3 [2,3,3,3,7,379,19628971] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr19628971 primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr2932031007403 : Nat.Prime 2932031007403 :=
  lucas_factors _ 3 [2,3,7,7,43,127,337,5419] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr11248342573613 : Nat.Prime 11248342573613 :=
  lucas_factors _ 2 [2,2,2812085643403] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr2812085643403 primes_nil))) (by decide +kernel) (by decide +kernel)

private theorem pr18717738334417 : Nat.Prime 18717738334417 :=
  lucas_factors _ 5 [2,2,2,2,3,3,11,19,23,131,151,1367] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil)))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr19616871237013 : Nat.Prime 19616871237013 :=
  lucas_factors _ 2 [2,2,3,3,3,7,1217,21321481] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr21321481 primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr28059810762433 : Nat.Prime 28059810762433 :=
  lucas_factors _ 5 [2,2,2,2,2,2,3,41,53,67254877] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr67254877 primes_nil)))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr31065037602817 : Nat.Prime 31065037602817 :=
  lucas_factors _ 5 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,2821517] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr2821517 primes_nil)))))))))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr37239639534523 : Nat.Prime 37239639534523 :=
  lucas_factors _ 3 [2,3,3,3,31,101,257,857029] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr857029 primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr206487726925483 : Nat.Prime 206487726925483 :=
  lucas_factors _ 2 [2,3,3,18773,611065913] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr18773 (primes_cons pr611065913 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr242099935645987 : Nat.Prime 242099935645987 :=
  lucas_factors _ 3 [2,3,3,11,17,71925114571] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr71925114571 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr436199348634773 : Nat.Prime 436199348634773 :=
  lucas_factors _ 2 [2,2,179,609216967367] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr609216967367 primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr643620696810643 : Nat.Prime 643620696810643 :=
  lucas_factors _ 2 [2,3,3,127,50153,5613799] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr50153 (primes_cons pr5613799 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr1238926361552897 : Nat.Prime 1238926361552897 :=
  lucas_factors _ 3 [2,2,2,2,2,2,2,2,2,2,2,157,3853149761] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr3853149761 primes_nil))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr761145015334071629 : Nat.Prime 761145015334071629 :=
  lucas_factors _ 2 [2,2,13,1439,3463,2937316727] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr2937316727 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr768614336404564651 : Nat.Prime 768614336404564651 :=
  lucas_factors _ 3 [2,3,5,5,7,11,13,31,41,61,151,331,1321] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) primes_nil))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr2663848877152141313 : Nat.Prime 2663848877152141313 :=
  lucas_factors _ 3 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,19,1069660739759] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr1069660739759 primes_nil))))))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr3011347479614249131 : Nat.Prime 3011347479614249131 :=
  lucas_factors _ 11 [2,3,5,19,59957,88114244437] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr59957 (primes_cons pr88114244437 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr8142767081771726171 : Nat.Prime 8142767081771726171 :=
  lucas_factors _ 6 [2,5,13,31,103,19616871237013] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr19616871237013 primes_nil)))))) (by decide +kernel) (by decide +kernel)

private theorem pr5704689200685129054721 : Nat.Prime 5704689200685129054721 :=
  lucas_factors _ 21 [2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,12497,733803839347] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr12497 (primes_cons pr733803839347 primes_nil))))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr8717008205877092841673 : Nat.Prime 8717008205877092841673 :=
  lucas_factors _ 10 [2,2,2,3,3,188107,643620696810643] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr188107 (primes_cons pr643620696810643 primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr57912614113275649087721 : Nat.Prime 57912614113275649087721 :=
  lucas_factors _ 6 [2,2,2,5,83,383,4049,11248342573613] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr11248342573613 primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  lucas_factors _ 3 [2,3,7,79,2731,8191,121369,22366891] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr121369 (primes_cons pr22366891 primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr1511103107581937986112879 : Nat.Prime 1511103107581937986112879 :=
  lucas_factors _ 11 [2,7,247446349,436199348634773] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr247446349 (primes_cons pr436199348634773 primes_nil)))) (by decide +kernel) (by decide +kernel)

private theorem pr5143794978208916904728240117 : Nat.Prime 5143794978208916904728240117 :=
  lucas_factors _ 3 [2,2,23,37,1511103107581937986112879] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr1511103107581937986112879 primes_nil))))) (by decide +kernel) (by decide +kernel)

private theorem pr845100400152152934331135470251 : Nat.Prime 845100400152152934331135470251 :=
  lucas_factors _ 6 [2,5,5,5,11,31,41,101,251,601,1801,4051,8101,268501] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr268501 primes_nil)))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 :=
  lucas_factors _ 3 [2,3,3,7,7,19,43,73,127,337,5419,92737,649657,77158673929] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr92737 (primes_cons pr649657 (primes_cons pr77158673929 primes_nil)))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr146015998229939627978883160681418486308944251 : Nat.Prime 146015998229939627978883160681418486308944251 :=
  lucas_factors _ 2 [2,5,5,5,2003,56688613327,5143794978208916904728240117] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr56688613327 (primes_cons pr5143794978208916904728240117 primes_nil))))))) (by decide +kernel) (by decide +kernel)

private theorem pr62357403192785191176690552862561408838653121833643 : Nat.Prime 62357403192785191176690552862561408838653121833643 :=
  lucas_factors _ 5 [2,167,499,1163,2657,155377,13455809771,57912614113275649087721] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr155377 (primes_cons pr13455809771 (primes_cons pr57912614113275649087721 primes_nil)))))))) (by decide +kernel) (by decide +kernel)

private theorem pr116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 :=
  lucas_factors _ 5 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,9959563,761145015334071629,8717008205877092841673] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr9959563 (primes_cons pr761145015334071629 (primes_cons pr8717008205877092841673 primes_nil)))))))))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr1046183622564446793972631570534611069350392574077339085483 : Nat.Prime 1046183622564446793972631570534611069350392574077339085483 :=
  lucas_factors _ 5 [2,11,31,191,2281,174763,524287,420778751,30327152671,3011347479614249131] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr174763 (primes_cons pr524287 (primes_cons pr420778751 (primes_cons pr30327152671 (primes_cons pr3011347479614249131 primes_nil)))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr267823007376498379256993682056860433753700498963798805883563 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 :=
  lucas_factors _ 3 [2,3,3,7,19,23,67,73,89,199,683,5347,20857,153649,599479,33057806959,242099935645987] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr20857 (primes_cons pr153649 (primes_cons pr599479 (primes_cons pr33057806959 (primes_cons pr242099935645987 primes_nil))))))))))))))))) (by decide +kernel) (by decide +kernel)

private theorem pr5058345723951854688505665428846313806490903121677364358901199128608233 : Nat.Prime 5058345723951854688505665428846313806490903121677364358901199128608233 :=
  lucas_factors _ 15 [2,2,2,3,3,23,47,251,2029,606503,1440990623,146015998229939627978883160681418486308944251] (by decide)
    (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons (by norm_num1) (primes_cons pr606503 (primes_cons pr1440990623 (primes_cons pr146015998229939627978883160681418486308944251 primes_nil)))))))))))) (by decide +kernel) (by decide +kernel)

private theorem odd_lift {d a : ℕ} (h : a % (2*d) = d) :
    2^d+1 ∣ 2^a+1 := by
  have he : a = d*(2*(a/(2*d))+1) := by
    have eu := Nat.mod_add_div a (2*d)
    rw [h] at eu
    calc
      a = d+(2*d)*(a/(2*d)) := eu.symm
      _ = d*(2*(a/(2*d))+1) := by ring
  conv_rhs => rw [he, pow_mul]
  simpa only [one_pow] using (show Odd (2*(a/(2*d))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^d) 1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem refined {a : ℕ} {P : Finset ℕ} (low : 14≤a)
    (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (E : (2^a+1)*(∏p∈P,ordCompl[2](p+1))=19683*(∏p∈P,p))
    (shape : (Odd a → a.Prime) ∧ (5≤a.factorization 2 → a=2^(a.factorization 2))) :
    (a.Prime ∧ 269≤a) ∨ a%16=8 ∨ (a=2^(a.factorization 2) ∧ 20≤a.factorization 2) := by
  let L : List ℕ := [2,4,16,17,19,23,29,31,32,37,41,43,47,53,59,61,64,67,71,73,79,83,89,97,101,103,107,109,113,127,128,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,256,257,263,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288]
  have mem {p : ℕ} (pp : p.Prime) (pd : ¬p∣19683)
      (dd : p∣(2^a+1)*(∏q∈P,ordCompl[2](q+1))) : p∈P := by
    rw [E] at dd
    obtain ⟨r,hr,dv⟩ := (pp.prime.dvd_finsetProd_iff (fun p:ℕ => p)).mp ((pp.dvd_mul.mp dd).resolve_left pd)
    rwa [(Nat.prime_dvd_prime_iff_eq pp (hp r hr).1).mp dv]
  have seed {p : ℕ} (pp : p.Prime) (pd : ¬p∣19683) (dv : p∣2^a+1) : p∈P :=
    mem pp pd (dvd_mul_of_dvd_left dv _)
  have shift {p q : ℕ} (pp : p.Prime) (pd : ¬p∣19683) (oddp : ¬2∣p)
      (hq : q∈P) (dv : p∣q+1) : p∈P :=
    mem pp pd (dvd_mul_of_dvd_right ((Nat.dvd_ordCompl_of_dvd_not_dvd dv oddp).trans
      (Finset.dvd_prod_of_mem (fun r:ℕ => ordCompl[2](r+1)) hq)) _)
  have banned (p : ℕ) (h : p ∈ ({3,5,7,13,17,19,103,617,398581}:Finset ℕ)) : p∉P := fun hm => (hp p hm).2.2 h
  have k5 := banned 5 (by decide)
  have k7 := banned 7 (by decide)
  have k13 := banned 13 (by decide)
  have k17 := banned 17 (by decide)
  have k19 := banned 19 (by decide)
  have k29 (h:29∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k37 (h:37∈P) := k19 (shift (p:=19) (by norm_num1) (by decide) (by decide) h (by decide))
  have k59 (h:59∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k67 (h:67∈P) := k17 (shift (p:=17) (by norm_num1) (by decide) (by decide) h (by decide))
  have k83 (h:83∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k113 (h:113∈P) := k19 (shift (p:=19) (by norm_num1) (by decide) (by decide) h (by decide))
  have k151 (h:151∈P) := k19 (shift (p:=19) (by norm_num1) (by decide) (by decide) h (by decide))
  have k179 (h:179∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k199 (h:199∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k227 (h:227∈P) := k19 (shift (p:=19) (by norm_num1) (by decide) (by decide) h (by decide))
  have k251 (h:251∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k331 (h:331∈P) := k83 (shift (p:=83) (by norm_num1) (by decide) (by decide) h (by decide))
  have k347 (h:347∈P) := k29 (shift (p:=29) (by norm_num1) (by decide) (by decide) h (by decide))
  have k359 (h:359∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k433 (h:433∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k439 (h:439∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k467 (h:467∈P) := k13 (shift (p:=13) (by norm_num1) (by decide) (by decide) h (by decide))
  have k499 (h:499∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k617 := banned 617 (by decide)
  have k643 (h:643∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k877 (h:877∈P) := k439 (shift (p:=439) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1049 (h:1049∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1193 (h:1193∈P) := k199 (shift (p:=199) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1259 (h:1259∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1549 (h:1549∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1553 (h:1553∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1579 (h:1579∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1753 (h:1753∈P) := k877 (shift (p:=877) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1777 (h:1777∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1811 (h:1811∈P) := k151 (shift (p:=151) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2243 (h:2243∈P) := k17 (shift (p:=17) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2351 (h:2351∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2411 (h:2411∈P) := k67 (shift (p:=67) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2551 (h:2551∈P) := k29 (shift (p:=29) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2729 (h:2729∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2833 (h:2833∈P) := k13 (shift (p:=13) (by norm_num1) (by decide) (by decide) h (by decide))
  have k3769 (h:3769∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k5419 (h:5419∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k7537 (h:7537∈P) := k3769 (shift (p:=3769) (by norm_num1) (by decide) (by decide) h (by decide))
  have k8971 (h:8971∈P) := k2243 (shift (p:=2243) (by norm_num1) (by decide) (by decide) h (by decide))
  have k11621 (h:11621∈P) := k13 (shift (p:=13) (by norm_num1) (by decide) (by decide) h (by decide))
  have k12391 (h:12391∈P) := k1549 (shift (p:=1549) (by norm_num1) (by decide) (by decide) h (by decide))
  have k15073 (h:15073∈P) := k7537 (shift (p:=7537) (by norm_num1) (by decide) (by decide) h (by decide))
  have k15619 (h:15619∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k24781 (h:24781∈P) := k12391 (shift (p:=12391) pr12391 (by decide) (by decide) h (by decide))
  have k32381 (h:32381∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k36709 (h:36709∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k43691 (h:43691∈P) := k331 (shift (p:=331) (by norm_num1) (by decide) (by decide) h (by decide))
  have k65537 (h:65537∈P) := k331 (shift (p:=331) (by norm_num1) (by decide) (by decide) h (by decide))
  have k114689 (h:114689∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k137089 (h:137089∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k174763 (h:174763∈P) := k43691 (shift (p:=43691) pr43691 (by decide) (by decide) h (by decide))
  have k274177 (h:274177∈P) := k137089 (shift (p:=137089) pr137089 (by decide) (by decide) h (by decide))
  have k297371 (h:297371∈P) := k24781 (shift (p:=24781) pr24781 (by decide) (by decide) h (by decide))
  have k319489 (h:319489∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k340337 (h:340337∈P) := k433 (shift (p:=433) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1562887 (h:1562887∈P) := k347 (shift (p:=347) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2424833 (h:2424833∈P) := k1259 (shift (p:=1259) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2796203 (h:2796203∈P) := k5419 (shift (p:=5419) (by norm_num1) (by decide) (by decide) h (by decide))
  have k3350209 (h:3350209∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k4506937 (h:4506937∈P) := k17 (shift (p:=17) (by norm_num1) (by decide) (by decide) h (by decide))
  have k6700417 (h:6700417∈P) := k3350209 (shift (p:=3350209) pr3350209 (by decide) (by decide) h (by decide))
  have k7327657 (h:7327657∈P) := k13 (shift (p:=13) (by norm_num1) (by decide) (by decide) h (by decide))
  have k13631489 (h:13631489∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k14102411 (h:14102411∈P) := k8971 (shift (p:=8971) (by norm_num1) (by decide) (by decide) h (by decide))
  have k18754643 (h:18754643∈P) := k1562887 (shift (p:=1562887) pr1562887 (by decide) (by decide) h (by decide))
  have k35679139 (h:35679139∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k45592577 (h:45592577∈P) := k36709 (shift (p:=36709) pr36709 (by decide) (by decide) h (by decide))
  have k56409643 (h:56409643∈P) := k14102411 (shift (p:=14102411) pr14102411 (by decide) (by decide) h (by decide))
  have k104124649 (h:104124649∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k603867617 (h:603867617∈P) := k2551 (shift (p:=2551) (by norm_num1) (by decide) (by decide) h (by decide))
  have k715827883 (h:715827883∈P) := k59 (shift (p:=59) (by norm_num1) (by decide) (by decide) h (by decide))
  have k825753601 (h:825753601∈P) := k113 (shift (p:=113) (by norm_num1) (by decide) (by decide) h (by decide))
  have k1214251009 (h:1214251009∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2030149279 (h:2030149279∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k5344743097 (h:5344743097∈P) := k32381 (shift (p:=32381) pr32381 (by decide) (by decide) h (by decide))
  have k9661881871 (h:9661881871∈P) := k603867617 (shift (p:=603867617) pr603867617 (by decide) (by decide) h (by decide))
  have k11281292593 (h:11281292593∈P) := k13 (shift (p:=13) (by norm_num1) (by decide) (by decide) h (by decide))
  have k58745093521 (h:58745093521∈P) := k359 (shift (p:=359) (by norm_num1) (by decide) (by decide) h (by decide))
  have k70525124609 (h:70525124609∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k165768537521 (h:165768537521∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k197002597249 (h:197002597249∈P) := k5 (shift (p:=5) (by norm_num1) (by decide) (by decide) h (by decide))
  have k219256122131 (h:219256122131∈P) := k2030149279 (shift (p:=2030149279) pr2030149279 (by decide) (by decide) h (by decide))
  have k1275445943747 (h:1275445943747∈P) := k29 (shift (p:=29) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2932031007403 (h:2932031007403∈P) := k83 (shift (p:=83) (by norm_num1) (by decide) (by decide) h (by decide))
  have k18717738334417 (h:18717738334417∈P) := k2351 (shift (p:=2351) (by norm_num1) (by decide) (by decide) h (by decide))
  have k28059810762433 (h:28059810762433∈P) := k1275445943747 (shift (p:=1275445943747) pr1275445943747 (by decide) (by decide) h (by decide))
  have k31065037602817 (h:31065037602817∈P) := k67 (shift (p:=67) (by norm_num1) (by decide) (by decide) h (by decide))
  have k37239639534523 (h:37239639534523∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k206487726925483 (h:206487726925483∈P) := k11621 (shift (p:=11621) pr11621 (by decide) (by decide) h (by decide))
  have k1238926361552897 (h:1238926361552897∈P) := k206487726925483 (shift (p:=206487726925483) pr206487726925483 (by decide) (by decide) h (by decide))
  have k768614336404564651 (h:768614336404564651∈P) := k2833 (shift (p:=2833) (by norm_num1) (by decide) (by decide) h (by decide))
  have k2663848877152141313 (h:2663848877152141313∈P) := k37 (shift (p:=37) (by norm_num1) (by decide) (by decide) h (by decide))
  have k8142767081771726171 (h:8142767081771726171∈P) := k2729 (shift (p:=2729) (by norm_num1) (by decide) (by decide) h (by decide))
  have k5704689200685129054721 (h:5704689200685129054721∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have k201487636602438195784363 (h:201487636602438195784363∈P) := k617 (shift (p:=617) (by norm_num1) (by decide) (by decide) h (by decide))
  have k845100400152152934331135470251 (h:845100400152152934331135470251∈P) := k19 (shift (p:=19) (by norm_num1) (by decide) (by decide) h (by decide))
  have k56713727820156410577229101238628035243 (h:56713727820156410577229101238628035243∈P) := k251 (shift (p:=251) (by norm_num1) (by decide) (by decide) h (by decide))
  have k62357403192785191176690552862561408838653121833643 (h:62357403192785191176690552862561408838653121833643∈P) := k67 (shift (p:=67) (by norm_num1) (by decide) (by decide) h (by decide))
  have k116928085873074369829035993834596371340386703423373313 (h:116928085873074369829035993834596371340386703423373313∈P) := k9661881871 (shift (p:=9661881871) pr9661881871 (by decide) (by decide) h (by decide))
  have k1046183622564446793972631570534611069350392574077339085483 (h:1046183622564446793972631570534611069350392574077339085483∈P) := k19 (shift (p:=19) (by norm_num1) (by decide) (by decide) h (by decide))
  have k267823007376498379256993682056860433753700498963798805883563 (h:267823007376498379256993682056860433753700498963798805883563∈P) := k197002597249 (shift (p:=197002597249) pr197002597249 (by decide) (by decide) h (by decide))
  have k5058345723951854688505665428846313806490903121677364358901199128608233 (h:5058345723951854688505665428846313806490903121677364358901199128608233∈P) := k7 (shift (p:=7) (by norm_num1) (by decide) (by decide) h (by decide))
  have killed (d : ℕ) (h : d∈L) (hd : 2^d+1 ∣ 2^a+1) : False := by
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k5 (seed (by norm_num1) (by decide) ((by decide +kernel : 5∣2^2+1).trans hd))
    · exact k17 (seed (by norm_num1) (by decide) ((by decide +kernel : 17∣2^4+1).trans hd))
    · exact k65537 (seed pr65537 (by decide) ((by decide +kernel : 65537∣2^16+1).trans hd))
    · exact k43691 (seed pr43691 (by decide) ((by decide +kernel : 43691∣2^17+1).trans hd))
    · exact k174763 (seed pr174763 (by decide) ((by decide +kernel : 174763∣2^19+1).trans hd))
    · exact k2796203 (seed pr2796203 (by decide) ((by decide +kernel : 2796203∣2^23+1).trans hd))
    · exact k59 (seed (by norm_num1) (by decide) ((by decide +kernel : 59∣2^29+1).trans hd))
    · exact k715827883 (seed pr715827883 (by decide) ((by decide +kernel : 715827883∣2^31+1).trans hd))
    · exact k6700417 (seed pr6700417 (by decide) ((by decide +kernel : 6700417∣2^32+1).trans hd))
    · exact k1777 (seed (by norm_num1) (by decide) ((by decide +kernel : 1777∣2^37+1).trans hd))
    · exact k83 (seed (by norm_num1) (by decide) ((by decide +kernel : 83∣2^41+1).trans hd))
    · exact k2932031007403 (seed pr2932031007403 (by decide) ((by decide +kernel : 2932031007403∣2^43+1).trans hd))
    · exact k165768537521 (seed pr165768537521 (by decide) ((by decide +kernel : 165768537521∣2^47+1).trans hd))
    · exact k28059810762433 (seed pr28059810762433 (by decide) ((by decide +kernel : 28059810762433∣2^53+1).trans hd))
    · exact k2833 (seed (by norm_num1) (by decide) ((by decide +kernel : 2833∣2^59+1).trans hd))
    · exact k768614336404564651 (seed pr768614336404564651 (by decide) ((by decide +kernel : 768614336404564651∣2^61+1).trans hd))
    · exact k274177 (seed pr274177 (by decide) ((by decide +kernel : 274177∣2^64+1).trans hd))
    · exact k7327657 (seed pr7327657 (by decide) ((by decide +kernel : 7327657∣2^67+1).trans hd))
    · exact k56409643 (seed pr56409643 (by decide) ((by decide +kernel : 56409643∣2^71+1).trans hd))
    · exact k1753 (seed (by norm_num1) (by decide) ((by decide +kernel : 1753∣2^73+1).trans hd))
    · exact k201487636602438195784363 (seed pr201487636602438195784363 (by decide) ((by decide +kernel : 201487636602438195784363∣2^79+1).trans hd))
    · exact k499 (seed (by norm_num1) (by decide) ((by decide +kernel : 499∣2^83+1).trans hd))
    · exact k179 (seed (by norm_num1) (by decide) ((by decide +kernel : 179∣2^89+1).trans hd))
    · exact k1553 (seed (by norm_num1) (by decide) ((by decide +kernel : 1553∣2^97+1).trans hd))
    · exact k845100400152152934331135470251 (seed pr845100400152152934331135470251 (by decide) ((by decide +kernel : 845100400152152934331135470251∣2^101+1).trans hd))
    · exact k8142767081771726171 (seed pr8142767081771726171 (by decide) ((by decide +kernel : 8142767081771726171∣2^103+1).trans hd))
    · exact k643 (seed (by norm_num1) (by decide) ((by decide +kernel : 643∣2^107+1).trans hd))
    · exact k104124649 (seed pr104124649 (by decide) ((by decide +kernel : 104124649∣2^109+1).trans hd))
    · exact k227 (seed (by norm_num1) (by decide) ((by decide +kernel : 227∣2^113+1).trans hd))
    · exact k56713727820156410577229101238628035243 (seed pr56713727820156410577229101238628035243 (by decide) ((by decide +kernel : 56713727820156410577229101238628035243∣2^127+1).trans hd))
    · exact k5704689200685129054721 (seed pr5704689200685129054721 (by decide) ((by decide +kernel : 5704689200685129054721∣2^128+1).trans hd))
    · exact k1049 (seed (by norm_num1) (by decide) ((by decide +kernel : 1049∣2^131+1).trans hd))
    · exact k15619 (seed pr15619 (by decide) ((by decide +kernel : 15619∣2^137+1).trans hd))
    · exact k4506937 (seed pr4506937 (by decide) ((by decide +kernel : 4506937∣2^139+1).trans hd))
    · exact k1193 (seed (by norm_num1) (by decide) ((by decide +kernel : 1193∣2^149+1).trans hd))
    · exact k18717738334417 (seed pr18717738334417 (by decide) ((by decide +kernel : 18717738334417∣2^151+1).trans hd))
    · exact k15073 (seed pr15073 (by decide) ((by decide +kernel : 15073∣2^157+1).trans hd))
    · exact k11281292593 (seed pr11281292593 (by decide) ((by decide +kernel : 11281292593∣2^163+1).trans hd))
    · exact k62357403192785191176690552862561408838653121833643 (seed pr62357403192785191176690552862561408838653121833643 (by decide) ((by decide +kernel : 62357403192785191176690552862561408838653121833643∣2^167+1).trans hd))
    · exact k347 (seed (by norm_num1) (by decide) ((by decide +kernel : 347∣2^173+1).trans hd))
    · exact k58745093521 (seed pr58745093521 (by decide) ((by decide +kernel : 58745093521∣2^179+1).trans hd))
    · exact k1811 (seed (by norm_num1) (by decide) ((by decide +kernel : 1811∣2^181+1).trans hd))
    · exact k1046183622564446793972631570534611069350392574077339085483 (seed pr1046183622564446793972631570534611069350392574077339085483 (by decide) ((by decide +kernel : 1046183622564446793972631570534611069350392574077339085483∣2^191+1).trans hd))
    · exact k35679139 (seed pr35679139 (by decide) ((by decide +kernel : 35679139∣2^193+1).trans hd))
    · exact k197002597249 (seed pr197002597249 (by decide) ((by decide +kernel : 197002597249∣2^197+1).trans hd))
    · exact k267823007376498379256993682056860433753700498963798805883563 (seed pr267823007376498379256993682056860433753700498963798805883563 (by decide) ((by decide +kernel : 267823007376498379256993682056860433753700498963798805883563∣2^199+1).trans hd))
    · exact k5344743097 (seed pr5344743097 (by decide) ((by decide +kernel : 5344743097∣2^211+1).trans hd))
    · exact k219256122131 (seed pr219256122131 (by decide) ((by decide +kernel : 219256122131∣2^223+1).trans hd))
    · exact k297371 (seed pr297371 (by decide) ((by decide +kernel : 297371∣2^227+1).trans hd))
    · exact k18754643 (seed pr18754643 (by decide) ((by decide +kernel : 18754643∣2^229+1).trans hd))
    · exact k467 (seed (by norm_num1) (by decide) ((by decide +kernel : 467∣2^233+1).trans hd))
    · exact k340337 (seed pr340337 (by decide) ((by decide +kernel : 340337∣2^239+1).trans hd))
    · exact k2411 (seed (by norm_num1) (by decide) ((by decide +kernel : 2411∣2^241+1).trans hd))
    · exact k5058345723951854688505665428846313806490903121677364358901199128608233 (seed pr5058345723951854688505665428846313806490903121677364358901199128608233 (by decide) ((by decide +kernel : 5058345723951854688505665428846313806490903121677364358901199128608233∣2^251+1).trans hd))
    · exact k1238926361552897 (seed pr1238926361552897 (by decide) ((by decide +kernel : 1238926361552897∣2^256+1).trans hd))
    · exact k37239639534523 (seed pr37239639534523 (by decide) ((by decide +kernel : 37239639534523∣2^257+1).trans hd))
    · exact k1579 (seed (by norm_num1) (by decide) ((by decide +kernel : 1579∣2^263+1).trans hd))
    · exact k2424833 (seed pr2424833 (by decide) ((by decide +kernel : 2424833∣2^512+1).trans hd))
    · exact k45592577 (seed pr45592577 (by decide) ((by decide +kernel : 45592577∣2^1024+1).trans hd))
    · exact k319489 (seed pr319489 (by decide) ((by decide +kernel : 319489∣2^2048+1).trans hd))
    · exact k114689 (seed pr114689 (by decide) ((by decide +kernel : 114689∣2^4096+1).trans hd))
    · exact k2663848877152141313 (seed pr2663848877152141313 (by decide) ((by decide +kernel : 2663848877152141313∣2^8192+1).trans hd))
    · exact k116928085873074369829035993834596371340386703423373313 (seed pr116928085873074369829035993834596371340386703423373313 (by decide) ((by decide +kernel : 116928085873074369829035993834596371340386703423373313∣2^16384+1).trans hd))
    · exact k1214251009 (seed pr1214251009 (by decide) ((by decide +kernel : 1214251009∣2^32768+1).trans hd))
    · exact k825753601 (seed pr825753601 (by decide) ((by decide +kernel : 825753601∣2^65536+1).trans hd))
    · exact k31065037602817 (seed pr31065037602817 (by decide) ((by decide +kernel : 31065037602817∣2^131072+1).trans hd))
    · exact k13631489 (seed pr13631489 (by decide) ((by decide +kernel : 13631489∣2^262144+1).trans hd))
    · exact k70525124609 (seed pr70525124609 (by decide) ((by decide +kernel : 70525124609∣2^524288+1).trans hd))
  by_cases oa : Odd a
  · left
    refine ⟨shape.1 oa,?_⟩
    by_contra! sm
    have tab : ∀ n : Fin 269, 14≤n.val → n.val.Prime → n.val∈L := by decide +kernel
    exact killed a (tab ⟨a,sm⟩ low (shape.1 oa)) (dvd_refl _)
  have f := Nat.ordProj_dvd a 2
  change 2^(a.factorization 2)∣a at f
  have u := Nat.pow_succ_factorization_not_dvd (by omega : a≠0) Nat.prime_two
  have hn : 2∣a := (Nat.even_or_odd a).resolve_right oa |>.two_dvd
  have hpos := Nat.prime_two.factorization_pos_of_dvd (by omega : a≠0) hn
  have h12 (d : ℕ) (h : d∈L) (moda : a%(2*d)=d) : False := killed d h (odd_lift moda)
  by_cases high : 5≤a.factorization 2
  · right; right
    refine ⟨shape.2 high,?_⟩
    by_contra! small
    have tab : ∀ h : Fin 20, 5≤h.val → 2^h.val ∈ L := by decide +kernel
    have e := shape.2 high
    exact killed _ (tab ⟨_,small⟩ high) (by rw [← e])
  right; left
  have casesH : a.factorization 2=1 ∨ a.factorization 2=2 ∨ a.factorization 2=3 ∨ a.factorization 2=4 := by omega
  rcases casesH with h|h|h|h <;> rw [h] at f u <;> norm_num at f u
  · exact (h12 2 (by decide) (by omega)).elim
  · exact (h12 4 (by decide) (by omega)).elim
  · omega
  · exact (h12 16 (by decide) (by omega)).elim

end Core1594323Sieve


namespace Core1594323Shape

/-- All remaining exponents at odd powerful core 3¹³ after the complete two-group
argument and the finite sieve based on @adammcarter's exponent-13 work. -/
theorem remaining_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),
      p^n.factorization p) = (3^13 : ℕ)) :
    let a := n.factorization 2
    (a.Prime ∧ 269≤a) ∨ a%16=8 ∨ (a=2^(a.factorization 2) ∧ 20≤a.factorization 2) := by
  obtain ⟨_,low,hp,_,bal,mass⟩ := Core1594323Seed.of_unitary_perfect hn hc
  exact Core1594323Sieve.refined low hp bal (residual low hp bal mass)

end Core1594323Shape


namespace Core1594323Support

namespace EvenNeutral

private theorem next_large_of_residue {t x Q r : ℕ} (tv : 2∣t) (cond : (t+1).Prime → t%10=6)
    (xval : x=2^t) (qval : Q+1=2*x) (hq : Q.Prime ∧ Q≠2)
    (hr : r.Prime ∧ r≠2) (_lr : 11<r) (hd : Q∣r+1) (no3 : ¬3∣r+1) : 8*Q≤r+1 := by
  have mq : mersenne (t+1)=Q := by unfold mersenne; rw [pow_succ,←xval]; omega
  have pt := Nat.Prime.of_mersenne (mq ▸ hq.1)
  have m10 := cond pt
  have m11 : x%11=9 := xval ▸ residue11 m10
  have m3 : x%3=1 := xval ▸ residue3 tv
  have he := Nat.odd_iff.mp (hr.1.odd_of_ne_two hr.2)
  have ec : Nat.Coprime 2 Q := (Nat.coprime_primes Nat.prime_two hq.1).mpr hq.2.symm
  obtain ⟨j,eq⟩ := ec.mul_dvd_of_dvd_of_dvd (show 2∣r+1 by omega) hd
  by_cases large : 4≤j
  · exact (show 8*Q=(2*Q)*4 by ring) ▸ (eq ▸ Nat.mul_le_mul_left (2*Q) large)
  · interval_cases j
    · simp at eq
    · simp at eq
      have k : 11∣r := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hr.1).mp k
      omega
    · have k : 3∣r := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr.1).mp k
      omega
    · exact False.elim (no3 (by omega))

private theorem roots_after_erase_of_residue {t x Q : ℕ} {T : Finset ℕ} (tv : 2∣t)
    (cond : (t+1).Prime → t%10=6) (xval : x=2^t) (qval : Q+1=2*x)
    (ht : 16≤t) (hx : 48≤x) (hp : ∀r∈T,r.Prime ∧ r≠2) (floor : ∀r∈T,x<r)
    (cap : (∏ q ∈ T,ordCompl[2](q+1))∣1*(∏q∈T,q))
    (uniq : ∀r∈T,∀p∈T,∀q∈T,r∣p+1 → r∣q+1 → p=q)
    (n3 : ∀r∈T,¬3∣r+1) :
    ∑ q ∈ (T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1), 2/((q:ℚ)+1) ≤
      1/(3*(x:ℚ))+1/(4*(Q:ℚ)) := by
  classical
  let L := (T.erase Q).filter (fun q => ∀r∈T.erase Q,¬r∣q+1)
  let original := fun (q : ℕ) => ∀r∈T, ¬r∣q+1
  let P := L.filter original
  let Z := L.filter fun q => ¬original q
  have actual {q} (hq : q∈L) : q∈T := Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
  have shape (q : ℕ) (hq : q∈P) :
      8*x≤q+1 ∧ ∃k:ℕ,Odd k ∧ q+1=2^k := by
    obtain ⟨l,orig⟩ := Finset.mem_filter.mp hq
    have ne := Finset.ne_of_mem_erase (Finset.mem_filter.mp l).1
    have qr := actual l
    obtain ⟨_,ho,form⟩ := Core19181Capacity.root_form cap hp qr orig
    exact root_shape tv ht xval qval (hp q qr).1
      (floor q qr) ne ⟨_,by simpa only [Nat.dvd_one.mp ho,mul_one] using form⟩
  have psmall := pure_tail P (8*x) (by omega) (fun q v => (shape q v).1) (fun q v => (shape q v).2)
  have ps : ∑q∈P,2/((q:ℚ)+1) ≤ 1/(3*(x:ℚ)) := by
    push_cast at psmall
    convert psmall using 1
    field_simp
  have donor (q : ℕ) (hq : q∈Z) : Q∈T ∧ Q∣q+1 := by
    obtain ⟨l,bad⟩ := Finset.mem_filter.mp hq
    change ¬∀r∈T,¬r∣q+1 at bad
    push Not at bad
    obtain ⟨r,hr,hd⟩ := bad
    by_cases eq : r=Q
    · exact eq ▸ ⟨hr,hd⟩
    · exact False.elim ((Finset.mem_filter.mp l).2 r (Finset.mem_erase.mpr ⟨eq,hr⟩) hd)
  have zsmall : ∑q∈Z,2/((q:ℚ)+1) ≤ 1/(4*(Q:ℚ)) := by
    by_cases ze : Z.Nonempty
    · obtain ⟨q,hq⟩ := ze
      have d := donor q hq
      have qt := actual (Finset.mem_filter.mp hq).1
      have eq : Z={q} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hq,fun r hr => ?_⟩
        exact uniq Q d.1 r (actual (Finset.mem_filter.mp hr).1) q qt (donor r hr).2 d.2
      rw [eq,Finset.sum_singleton]
      have bound := next_large_of_residue tv cond xval qval (hp Q d.1) (hp q qt)
        (by have := floor q qt; omega) d.2 (n3 q qt)
      have bq : 8*(Q:ℚ) ≤ q+1 := by exact_mod_cast bound
      have Qp : 0<(Q:ℚ) := by exact_mod_cast (hp Q d.1).1.pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp ze,Finset.sum_empty]
      positivity
  change ∑q∈L,2/((q:ℚ)+1) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not L original]
  exact add_le_add ps zsmall

theorem restrictions {m t B : ℕ} {T : Finset ℕ} (tv : 2∣t) (ht : 16≤t) (hm : 3 ≤ m)
    (hp : ∀q∈T,q.Prime ∧ q≠2)
    (seed : 2^(m*t)+1=(2^t+1)*B)
    (hb : B*(∏ q∈T,ordCompl[2](q+1))=∏q∈T,q)
    (gain : (B:ℚ)*(∏q∈T,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) :
    (∀q∈T,2^t<q) ∧ (t+1).Prime ∧ t%5≠1 := by
  let X : ℕ := 2^t
  let Q := 2*X-1
  let x : ℚ := 2^t
  let y : ℚ := 2^((m-1)*t)
  have hX : 48≤X := calc
    48 ≤ 2^6 := by decide
    _ ≤ X := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have castX : (X:ℚ)=x := by simp [X,x]
  have eq : Q+1=2*X := by dsimp only [Q]; omega
  have eqrat : (Q:ℚ)+1=2*x := by rw [←castX]; exact_mod_cast eq
  have hx : 48≤x := by rw [←castX]; exact_mod_cast hX
  have hy : x≤y := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.le_mul_of_pos_left t (by omega)
  have idx : m*t=t+(m-1)*t := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    simp [Nat.succ_mul,Nat.add_comm]
  have rel : (x+1)*(B:ℚ)=x*y+1 := by
    have s : (2:ℚ)^(m*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast seed
    rwa [idx,pow_add,eq_comm] at s
  obtain ⟨bpos,hi,checked⟩ := loss_window hx hy rel
  have g : (∏ q∈T,(1+1/(q:ℚ)))=y/B := (eq_div_iff bpos.ne').mpr (by linarith [gain])
  have cap : (∏ q∈T,ordCompl[2](q+1))∣1*(∏q∈T,q) := by
    rw [one_mul,← hb]
    exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  have floor (q : ℕ) (hq : q∈T) : X<q := by
    have rest : 1≤∏ r∈T.erase q,(1+1/(r:ℚ)) :=
      Finset.one_le_prod (fun r _ => NinthRouting.gain_one_le r)
    have lower : 1+1/(q:ℚ) ≤ ∏r∈T,(1+1/(r:ℚ)) := by
      rw [← Finset.mul_prod_erase T (fun r : ℕ => 1+1/(r:ℚ)) hq]
      exact le_mul_of_one_le_right ((NinthRouting.gain_one_le q).trans' zero_le_one) rest
    rw [g] at lower
    have recip : 1/(q:ℚ)<1/x := by linarith
    have qq : 0<(q:ℚ) := by exact_mod_cast (hp q hq).1.pos
    have bound := (div_lt_div_iff₀ qq (by linarith : 0<x)).mp recip
    have yy : (X:ℚ)<q := by rw [castX]; linarith
    exact_mod_cast yy
  refine ⟨floor,?_⟩
  by_contra bad
  have cond : (t+1).Prime → t%10=6 := by
    intro pt
    have m5 : t%5=1 := by
      by_contra ne
      exact bad ⟨pt,ne⟩
    omega
  have n3 : 3∉T := by intro e; have := floor 3 e; omega
  have cost := roots_after_erase_of_residue tv cond (show X=2^t from rfl) eq ht hX hp floor cap un
    (fun _ hq => no_three hp n3 hb hq)
  rw [castX] at cost
  have lower := erased_reciprocal hp un hx eqrat cost
  rw [g,one_div_div] at lower
  exact (not_lt_of_ge lower) checked

end EvenNeutral
namespace LowHeightDivisors

/-- A neutral group with all support above the cutoff has no small seed divisor. -/
theorem neutral_large {U : Finset ℕ} {B N : ℕ}
    (hp : ∀q∈U, q.Prime) (hf : ∀q∈U, N<q)
    (hb : B * (∏q∈U,ordCompl[2](q+1)) = ∏q∈U,q)
    {p : ℕ} (pp : p.Prime) (pd : p∣B) : N<p := by
  have dd := dvd_mul_of_dvd_left pd (∏q∈U,ordCompl[2](q+1))
  rw [hb] at dd
  obtain ⟨q,hq,hh⟩ := (pp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp dd
  exact ((Nat.prime_dvd_prime_iff_eq pp (hp q hq)).mp hh) ▸ hf q hq

private theorem divides_square_minus {u : ℕ} : 2^u+1 ∣ (2:ℕ)^(2*u)-1 := by
  have pos : 0 < (2:ℕ)^u := by positivity
  have h₁ : 2^u-1+1 = (2:ℕ)^u := by omega
  have h₂ : 0<(2:ℕ)^(2*u) := by positivity
  have h₃ : (2:ℕ)^(2*u)-1+1 = 2^(2*u) := by omega
  refine ⟨2^u-1,?_⟩
  rw [two_mul,pow_add] at h₃ ⊢
  nlinarith only [h₁, h₃, congrArg (fun x:ℕ => x*2^u) h₁]

/-- Divisibility of binary plus seeds entails divisibility of the exponents. -/
theorem exponent_dvd {u t : ℕ} (hu : 0<u) (h : 2^u+1 ∣ (2:ℕ)^t+1) : u∣t := by
  have hg := Nat.dvd_gcd (divides_square_minus (u:=u)) (h.trans (divides_square_minus (u:=t)))
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left] at hg
  by_contra bad
  have gu := Nat.gcd_dvd_left u t
  have ne : u.gcd t ≠ u := fun eq => bad (eq ▸ Nat.gcd_dvd_right u t)
  have less : u.gcd t < u := lt_of_le_of_ne (Nat.le_of_dvd hu gu) ne
  obtain ⟨k,hk⟩ := gu
  have k2 : 2 ≤ k := by
    by_contra! kn
    interval_cases k
    · simp only [Nat.mul_zero] at hk
      omega
    · simp only [Nat.mul_one] at hk
      omega
  have twice : 2*u.gcd t ≤ u := by
    calc
      2*u.gcd t ≤ k*u.gcd t := Nat.mul_le_mul_right _ k2
      _ = u := by simpa only [Nat.mul_comm k] using hk.symm
  have bound : (2:ℕ)^(2*u.gcd t) ≤ 2^u := Nat.pow_le_pow_right (by decide) twice
  have pos : 0 < (2:ℕ)^(2*u.gcd t)-1 := by
    have gg := Nat.gcd_pos_of_pos_left t hu
    have := Nat.one_lt_pow (by omega : 2*u.gcd t≠0) (by decide : 1<2)
    omega
  have := Nat.le_of_dvd pos hg
  omega

/-- If the quotient of the larger seed split has no small prime, every
smaller divisor of that form divides its left exponent. -/
theorem nested_exponents {a u t B : ℕ} (hu : 0<u) (hut : u<t)
    (hs : (2:ℕ)^a+1=(2^t+1)*B) (hd : 2^u+1 ∣ (2:ℕ)^a+1)
    (hb : ∀p:ℕ,p.Prime → p∣B → 2^t<p) : u∣t := by
  have cop : Nat.Coprime (2^u+1) B := by
    by_contra hf
    obtain ⟨p,pp,hp,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hf
    have := Nat.le_of_dvd (by positivity : 0 < (2:ℕ)^u+1) hp
    have := Nat.pow_lt_pow_right (by decide : 1<2) hut
    have := hb p pp pb
    omega
  rw [hs] at hd
  exact exponent_dvd hu (cop.dvd_of_dvd_mul_right hd)

private theorem sq_impossible {d p : ℕ} (dd : d=4 ∨ d=8) (hp : p.Prime)
    (h1 : 15≤d*p → (d*p+1).Prime)
    (h2 : (d*p^2+1).Prime ∧ d*p^2%5≠1) (pp : 3≤p) : False := by
  rcases dd with rfl|rfl
  · by_cases five : 5∣p
    · have ep := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp five
      subst p
      exact (by decide : ¬Nat.Prime 21) (h1 (by decide))
    · have pn : p%5≠0 := fun z => five (Nat.dvd_of_mod_eq_zero z)
      have hc : (4*p^2)%5=4 ∨ (4*p^2)%5=1 := by
        rw [pow_two, Nat.mul_mod, Nat.mul_mod p p]
        have pp' := Nat.mod_lt p (by decide : 0<5)
        interval_cases p%5 <;> simp_all
      rcases hc with hc|hc
      · have dv : 5∣4*p^2+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have ee := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) h2.1).mp dv
        nlinarith
      · exact h2.2 hc
  · by_cases three : 3∣p
    · have ep := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp three
      subst p
      exact (by decide : ¬Nat.Prime 25) (h1 (by decide))
    · have pn : p%3≠0 := fun z => three (Nat.dvd_of_mod_eq_zero z)
      have hc : (8*p^2)%3=2 := by
        rw [pow_two, Nat.mul_mod, Nat.mul_mod p p]
        have pp' := Nat.mod_lt p (by decide : 0<3)
        interval_cases p%3 <;> simp_all
      have dv : 3∣8*p^2+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have ee := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h2.1).mp dv
      nlinarith

/-- The nested-seed condition and the two neutral congruence conditions force
the odd part to be one, prime, or a prime square at the two low binary heights. -/
theorem prime_or_square {d b : ℕ} (dd : d=4 ∨ d=8) (bo : Odd b)
    (nested : ∀r s:ℕ,r.Prime → s.Prime → r∣b → s∣b → r<s → 15≤d*s → r∣s)
    (admit_layer : ∀j:ℕ,j∣b → j<b → 15≤d*j → (d*j+1).Prime ∧ d*j%5≠1) :
    b=1 ∨ b.Prime ∨ ∃p:ℕ,p.Prime ∧ b=p^2 := by
  by_cases unit : b=1
  · exact Or.inl unit
  right
  have bo' := Nat.odd_iff.mp bo
  have oddprime {p:ℕ} (hp:p.Prime) (hd:p∣b) : 3≤p := by
    have := hp.two_le
    by_contra! hn
    have pe : p=2 := by omega
    subst p
    exact (by omega : ¬ 2∣b) hd
  have unique {r s:ℕ} (pr:r.Prime) (ps:s.Prime) (rd:r∣b) (sd:s∣b) (rs:r<s) : False := by
    have := oddprime pr rd
    have hh : 15≤d*s := by rcases dd with rfl|rfl <;> omega
    exact (Nat.ne_of_lt rs) ((Nat.prime_dvd_prime_iff_eq pr ps).mp (nested r s pr ps rd sd rs hh))
  obtain ⟨r,pr,rd⟩ := Nat.exists_prime_and_dvd unit
  have ip : IsPrimePow b := by
    refine isPrimePow_iff_unique_prime_dvd.mpr ⟨r,⟨pr,rd⟩,?_⟩
    intro s hs
    rcases lt_trichotomy s r with lt|eq|gt
    · exact (unique hs.1 pr hs.2 rd lt).elim
    · exact eq
    · exact (unique pr hs.1 rd hs.2 gt).elim
  obtain ⟨p,k,hp,kn,rfl⟩ := (isPrimePow_nat_iff b).mp ip
  have pp := oddprime hp (dvd_pow_self p kn.ne')
  have k2 : k≤2 := by
    by_contra! hk
    have dv (i : ℕ) (hi:i≤2) : p^i∣p^k := pow_dvd_pow _ (by omega)
    have lt (i : ℕ) (hi:i≤2) : p^i<p^k := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 (hh : 15≤d*p) : (d*p+1).Prime :=
      (admit_layer p (by simpa using dv 1 (by decide)) (by simpa using lt 1 (by decide)) hh).1
    have hh : 15≤d*p^2 := by rcases dd with rfl|rfl <;> nlinarith
    exact sq_impossible dd hp h1 (admit_layer (p^2) (dv _ (by decide)) (lt _ (by decide)) hh) pp
  interval_cases k <;> simp_all

/-- A convenient interface for the core-specific neutral group theorem. Its
only outputs needed here are the roughness of B and the two congruence tests. -/
theorem of_neutral_layers {d b : ℕ} (dd : d=4 ∨ d=8) (bo : Odd b)
    (layers : ∀ n j : ℕ, 3≤n → Odd n → b=n*j → 15≤d*j →
      ∃B:ℕ, (2:ℕ)^(d*b)+1=(2^(d*j)+1)*B ∧
        (∀p:ℕ,p.Prime → p∣B → 2^(d*j)<p) ∧ (d*j+1).Prime ∧ d*j%5≠1) :
    b=1 ∨ b.Prime ∨ ∃p:ℕ,p.Prime ∧ b=p^2 := by
  have dp : 0<d := by rcases dd with rfl|rfl <;> decide
  have layer (j:ℕ) (jd:j∣b) (jt:j<b) (cut:15≤d*j) :
      ∃B:ℕ, (2:ℕ)^(d*b)+1=(2^(d*j)+1)*B ∧
        (∀p:ℕ,p.Prime → p∣B → 2^(d*j)<p) ∧ (d*j+1).Prime ∧ d*j%5≠1 := by
    obtain ⟨n,eq⟩ := jd
    have oddn := (Nat.odd_mul.mp (eq ▸ bo)).2
    have nn : 3≤n := by
      have oddn' := Nat.odd_iff.mp oddn
      by_contra! small
      have one : n=1 := by omega
      simp only [one,mul_one] at eq
      omega
    exact layers n j nn oddn (eq.trans (Nat.mul_comm _ _)) cut
  refine prime_or_square dd bo ?_ (fun j jd jt cut => (layer j jd jt cut).choose_spec.2.2)
  intro r s pr ps rd sd rs cut
  have sl : s<b := by
    have bp : 0<b := Odd.pos bo
    refine lt_of_le_of_ne (Nat.le_of_dvd bp sd) ?_
    rintro rfl
    exact rs.ne ((Nat.prime_dvd_prime_iff_eq pr ps).mp rd)
  obtain ⟨B,hseed,rough,_,_⟩ := layer s sd sl cut
  obtain ⟨i,ei⟩ := rd
  have oddi := (Nat.odd_mul.mp (ei ▸ bo)).2
  have dv := oddi.nat_add_dvd_pow_add_pow (2^(d*r):ℕ) 1
  rw [one_pow,←pow_mul,Nat.mul_assoc,←ei] at dv
  have dn := nested_exponents (Nat.mul_pos dp pr.pos) (Nat.mul_lt_mul_of_pos_left rs dp)
    hseed dv rough
  exact Nat.dvd_of_mul_dvd_mul_left dp dn

end LowHeightDivisors

end Core1594323Support

namespace Core1594323LowEight

/-- A completion of the stripped balance at a=8b has b prime or a prime square.
The support split is due to @ubuwaits. The neutral quotient estimates and
nested-exponent argument come from the checked low binary height proof. -/
theorem residual {b : ℕ} {P : Finset ℕ} (low : 14≤8*b) (bo : Odd b)
    (good : ∀q∈P,q.Prime ∧ q≠2 ∧ q∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^(8*b)+1)*(∏q∈P,ordCompl[2](q+1))=19683*(∏q∈P,q))
    (mass : (∏q∈P,(1+1/(q:ℚ))) < 19683/16384) :
    b.Prime ∨ ∃r:ℕ,r.Prime ∧ b=r^2 := by
  have hp (q : ℕ) (hq : q∈P) := And.intro (good q hq).1 (good q hq).2.1
  have he (q : ℕ) (hq : q∈P) := (good q hq).2.2
  have cap : (∏q∈P,(1+1/(q:ℚ))) < (2:ℚ)/(32768/19683) := mass.trans_le (by norm_num)
  have shape := LowHeightDivisors.of_neutral_layers (d:=8) (Or.inr rfl) bo
  apply Or.resolve_left (a:=b=1) _ (by omega)
  apply shape
  intro n j hn oddn bj cut
  have oj := (Nat.odd_mul.mp (bj ▸ bo)).2
  have cut24 : 24≤8*j := by have := Nat.odd_iff.mp oj; omega
  have meq : n*(8*j)=8*b := by rw [bj]; ring
  by_contra denied
  apply Core1594323Groups.incompatible (t:=8*j) hn oddn cut24 hp he (meq ▸ bal) cap
  · intro T d sub dv eq
    exact Core1594323Groups.first_spends (fun q h => hp q (sub h))
      (fun h => he 3 (sub h) (by decide)) dv eq
  · intro U B primeU split eq gain
    have tv : 2∣8*j := dvd_mul_of_dvd_left (by decide : 2∣8) _
    obtain ⟨floor,pr,cg⟩ := EvenNeutral.restrictions tv (by omega) hn primeU split eq gain
    exact denied ⟨B,meq ▸ split,(fun p pp pd => LowHeightDivisors.neutral_large
      (fun q v => (primeU q v).1) floor eq pp pd),pr,cg⟩

theorem unitary_perfect {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (3^13 : ℕ))
    (bo : Odd b) (ex : n.factorization 2=8*b) :
    b.Prime ∨ ∃r:ℕ,r.Prime ∧ b=r^2 := by
  obtain ⟨_,low,hp,_,bal,mass⟩ := Core1594323Seed.of_unitary_perfect hn hc
  exact residual (ex ▸ low) bo hp (ex ▸ bal) mass

end Core1594323LowEight


namespace Core1594323LowEight

/-- Combine the refined finite sieve with the low-height neutral-layer theorem. -/
theorem alternatives {a : ℕ} {P : Finset ℕ} (low : 14≤a)
    (good : ∀q∈P,q.Prime ∧ q≠2 ∧ q∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^a+1)*(∏q∈P,ordCompl[2](q+1))=19683*(∏q∈P,q))
    (mass : (∏q∈P,(1+1/(q:ℚ))) < 19683/16384) :
    (a.Prime ∧ 269≤a) ∨
      (a%16=8 ∧ ((a/8).Prime ∨ ∃r:ℕ,r.Prime ∧ a/8=r^2)) ∨
      (a=2^(a.factorization 2) ∧ 20≤a.factorization 2) := by
  rcases Core1594323Sieve.refined low good bal (Core1594323Shape.residual low good bal mass)
    with oddprime | eight | high
  · exact Or.inl oddprime
  · have e : a=8*(a/8) := by omega
    have bo : Odd (a/8) := Nat.odd_iff.mpr (by omega)
    exact Or.inr (Or.inl ⟨eight,residual (e ▸ low) bo good (e ▸ bal) mass⟩)
  · exact Or.inr (Or.inr high)

theorem necessary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = (3^13 : ℕ)) :
    let a := n.factorization 2
    (a.Prime ∧ 269≤a) ∨
      (a%16=8 ∧ ((a/8).Prime ∨ ∃r:ℕ,r.Prime ∧ a/8=r^2)) ∨
      (a=2^(a.factorization 2) ∧ 20≤a.factorization 2) := by
  obtain ⟨_,low,hp,_,bal,mass⟩ := Core1594323Seed.of_unitary_perfect hn hc
  exact alternatives low hp bal mass

end Core1594323LowEight


namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11

def H1 : Prop :=
  {a : ℕ |
    let b := 2^a*(3^13)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    ((a.Prime ∧ 269≤a) ∨ (a%16=8 ∧ ((a/8).Prime ∨ ∃r:ℕ,r.Prime ∧ a/8=r^2)) ∨ (a=2^(a.factorization 2) ∧ 20≤a.factorization 2)) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧ u*(∏ p ∈ S,(1+p))=(2*b)*∏ p ∈ S,p}.Finite

/-- Restrict the exponents at 3¹³ and retain the other odd powerful cores. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro fixedCore other c odd powerful
  by_cases hc : c=3^13
  · subst c
    apply fixedCore.subset
    intro a hw
    refine ⟨?_,hw⟩
    obtain ⟨low,S,_,_,hp,E⟩ := hw
    obtain ⟨_,bound,good,_,bal,mass⟩ := Core1594323Seed.of_test (by omega : 0<a) hp E
    exact Core1594323LowEight.alternatives bound good bal mass
  · exact other c odd powerful hc

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11
