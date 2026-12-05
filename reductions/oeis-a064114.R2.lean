import OMAStatements.S_oeis_a064114

/-!
Remove a whole prime power q from n, leaving a coprime cofactor m. The unitary
divisors come in two disjoint sets, U(m) and q U(m). If m is deficient with
deficit D and n is abundant, the excess of n is e = σ*(m) − qD.
When e < q only the first set can contribute to e. For e ≥ q the second
set contributes a multiple of q, so the two subset sums can be sought in U(m).
-/
namespace OMA.R_oeis_a064114_R2

open OMA.S_oeis_a064114

/-- Small excess. All selected divisors can be taken from the cofactor. -/
def H1 : Prop :=
  ∀ m p a q D e : ℕ, 0 < m → p.Prime → 0 < a → q = p ^ a → ¬ p ∣ m →
    ¬ 10 ∣ q * m → 0 < D → usigma m + D = 2 * m →
    0 < e → usigma m = q * D + e → e < q →
    ∃ s ⊆ unitaryDivisors m, ∑ d ∈ s, d = e

/-- Larger excess. Both sets consist of divisors of the smaller number m. -/
def H2 : Prop :=
  ∀ m p a q D e : ℕ, 0 < m → p.Prime → 0 < a → q = p ^ a → ¬ p ∣ m →
    ¬ 10 ∣ q * m → 0 < D → usigma m + D = 2 * m →
    usigma m = q * D + e → q ≤ e →
    ∃ s ⊆ unitaryDivisors m, ∃ t ⊆ unitaryDivisors m,
      (∑ d ∈ s, d) + q * (∑ d ∈ t, d) = e

lemma mem_unitary {d n : ℕ} (hn : 0 < n) :
    d ∈ unitaryDivisors n ↔ ∃ b, d * b = n ∧ d.Coprime b := by
  constructor
  · intro hd
    obtain ⟨hv, hc⟩ := Finset.mem_filter.mp hd
    exact ⟨n / d, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv), hc⟩
  · rintro ⟨b, rfl, hc⟩
    have hd : d ≠ 0 := by rintro rfl; simp at hn
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hn.ne'⟩,
      by simpa [hd] using hc⟩

lemma unitary_expand {p a m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : ¬ p ∣ m) :
    unitaryDivisors (p^a*m) =
      unitaryDivisors m ∪ (unitaryDivisors m).image (fun d => p^a*d) := by
  let q := p^a
  have hq : 0 < q := pow_pos hp.pos _
  have cop : m.Coprime q := hp.coprime_pow_of_not_dvd hpm
  have hn : 0 < q*m := Nat.mul_pos hq hm
  have strip : ∀ {x y : ℕ}, x*y = q*m → ¬ p ∣ x → ∃ k, x*k = m ∧ y = q*k := by
    intro x y hxy hpx
    have hx : x ∣ m := (hp.coprime_pow_of_not_dvd hpx).dvd_of_dvd_mul_left
      (hxy ▸ dvd_mul_right x y)
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, hk.symm, ?_⟩
    have hpos : 0 < x*y := hxy ▸ hn
    have hxpos : 0 < x := Nat.pos_of_mul_pos_right hpos
    apply Nat.eq_of_mul_eq_mul_left hxpos
    rw [hxy, hk]; ring
  ext d
  rw [mem_unitary hn, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨b, hdb, hc⟩
    by_cases hpd : p ∣ d
    · have hpb : ¬ p ∣ b := fun h => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      obtain ⟨k, hk, heq⟩ := strip (mul_comm b d ▸ hdb) hpb
      exact Or.inr ⟨k, (mem_unitary hm).mpr ⟨b, mul_comm k b ▸ hk,
        hc.of_dvd_left (heq ▸ dvd_mul_left k q)⟩, heq.symm⟩
    · obtain ⟨k, hk, heq⟩ := strip hdb hpd
      exact Or.inl ((mem_unitary hm).mpr ⟨k, hk, hc.of_dvd_right (heq ▸ dvd_mul_left k q)⟩)
  · rintro (hd | ⟨x, hx, rfl⟩)
    · obtain ⟨k, hk, hc⟩ := (mem_unitary hm).mp hd
      exact ⟨q*k, by rw [← hk]; ring,
        (cop.of_dvd_left (hk ▸ dvd_mul_right d k)).mul_right hc⟩
    · obtain ⟨k, hk, hc⟩ := (mem_unitary hm).mp hx
      exact ⟨k, by rw [← hk]; ring,
        (cop.symm.of_dvd_right (hk ▸ dvd_mul_left k x)).mul_left hc⟩

lemma disjoint_parts {m p a : ℕ} (ha : 0 < a) (hpm : ¬ p ∣ m)
    {s t : Finset ℕ} (hs : s ⊆ unitaryDivisors m) :
    Disjoint s (t.image (fun d => p^a*d)) := by
  apply Finset.disjoint_left.mpr
  intro d hd himg
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp himg
  exact hpm ((dvd_pow_self p ha.ne').trans ((dvd_mul_right _ _).trans
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (hs hd)).1)))

lemma sum_scaled {q : ℕ} (hq : 0 < q) (t : Finset ℕ) :
    (∑ d ∈ t.image (fun x => q*x), d) = q * ∑ d ∈ t, d := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left hq h

lemma sum_parts {m p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : 0 < m)
    (hpm : ¬ p ∣ m) : usigma (p^a*m) = usigma m + p^a * usigma m := by
  unfold usigma
  rw [unitary_expand hp hm hpm, Finset.sum_union (disjoint_parts ha hpm (fun _ h => h)),
    sum_scaled (pow_pos hp.pos _)]

lemma self_mem {m : ℕ} (hm : 0 < m) : m ∈ unitaryDivisors m :=
  (mem_unitary hm).mpr ⟨1, by simp, by simp⟩

lemma pseudo_of_excess {n e : ℕ} (hn : 0 < n) (he : e < n)
    (hab : usigma n = 2*n + e) {s : Finset ℕ}
    (hs : s ⊆ unitaryDivisors n) (hse : ∑ d ∈ s, d = e) :
    IsUnitaryPseudoperfect n := by
  let u := (unitaryDivisors n).erase n
  have hsu : s ⊆ u := by
    intro d hd
    have hle := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    change d ≤ ∑ x ∈ s, x at hle
    exact Finset.mem_erase.mpr ⟨by omega, hs hd⟩
  refine ⟨u \ s, ?_, ?_⟩
  · intro d hd
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hd).1
    have hle := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hmem).1)
    exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
  · have h1 := Finset.sum_erase_add (unitaryDivisors n) id (self_mem hn)
    have h2 := Finset.sum_sdiff hsu (f := id)
    change (∑ d ∈ u, d) + n = usigma n at h1
    change (∑ d ∈ u \ s, d) + (∑ d ∈ s, d) = ∑ d ∈ u, d at h2
    omega

lemma lift_pseudo {m p a : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : ¬ p ∣ m) (h : IsUnitaryPseudoperfect m) : IsUnitaryPseudoperfect (p^a*m) := by
  obtain ⟨s, hsub, hsum⟩ := h
  have hq := pow_pos hp.pos a
  refine ⟨s.image (fun d => p^a*d), ?_, (sum_scaled hq s).trans (by rw [hsum])⟩
  intro d hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp (hsub hx)
  refine Finset.mem_filter.mpr ⟨?_, Nat.mul_lt_mul_of_pos_left hlt hq⟩
  rw [unitary_expand hp hm hpm]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064114.main := by
  intro small large n
  induction n using Nat.recOnPrimePow with
  | zero => intro h; exact (Nat.lt_irrefl 0 h.1).elim
  | one =>
    rintro ⟨_, hab, _⟩
    exact (by decide : ¬ 2 * 1 < usigma 1) hab |>.elim
  | prime_pow_mul m p a hp hpm ha ih =>
    rintro ⟨hn, hab, hno⟩
    by_contra hten
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hq : 1 < p^a := one_lt_pow₀ hp.one_lt ha.ne'
    have hmd : ¬ 10 ∣ m := fun h => hten (h.trans (dvd_mul_left _ _))
    have hdef : usigma m < 2*m := by
      by_contra! h
      apply hno (lift_pseudo hp hm hpm ?_)
      rcases h.eq_or_lt with heq | hlt
      · exact pseudo_of_excess (e := 0) hm hm (by omega) (s := ∅) (by simp) (by simp)
      · by_contra hnot
        exact hmd (ih ⟨hm, hlt, hnot⟩)
    let D := 2*m - usigma m
    have hD : 0 < D := Nat.sub_pos_of_lt hdef
    have hadd : usigma m + D = 2*m := by dsimp [D]; omega
    have hsum := sum_parts hp ha hm hpm
    change 2*(p^a*m) < usigma (p^a*m) at hab
    have hmul := congrArg (fun k => p^a*k) hadd
    have hgreater : p^a*D < usigma m := by nlinarith only [hsum, hab, hmul]
    let e := usigma m - p^a*D
    have he : 0 < e := Nat.sub_pos_of_lt hgreater
    have heq : usigma m = p^a*D + e := by dsimp [e]; omega
    have hen : e < p^a*m := lt_of_lt_of_le (by omega : e < 2*m)
      (Nat.mul_le_mul_right m hq)
    have htotal : usigma (p^a*m) = 2*(p^a*m) + e := by nlinarith only [hsum, hmul, heq]
    apply hno
    by_cases hsmall : e < p^a
    · obtain ⟨s, hs, hse⟩ := small m p a _ D e hm hp ha rfl hpm hten hD hadd he heq hsmall
      apply pseudo_of_excess hn hen htotal (s := s) _ hse
      rw [unitary_expand hp hm hpm]
      exact fun _ h => Finset.mem_union_left _ (hs h)
    · obtain ⟨s, hs, t, ht, hst⟩ := large m p a _ D e hm hp ha rfl hpm hten hD hadd heq (by omega)
      apply pseudo_of_excess hn hen htotal (s := s ∪ t.image (fun d => p^a*d))
      · rw [unitary_expand hp hm hpm]
        exact Finset.union_subset_union hs (Finset.image_subset_image ht)
      · rw [Finset.sum_union (disjoint_parts ha hpm hs), sum_scaled (pow_pos hp.pos _), hst]

end OMA.R_oeis_a064114_R2
