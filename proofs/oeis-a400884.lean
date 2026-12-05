import OMAStatements.S_oeis_a400884

/-!
The normalized deficit cannot stay within a bounded distance of an increasing
function. Sampling at common multiples of finitely many triangle denominators
decreases its average relative to the preceding blocks. The weights of these
triangles can have arbitrarily large sum, whereas a summable square-weight
tail controls the increase of the remaining contributions over each block.
-/

open Finset Filter
open scoped BigOperators Topology
open OMA.S_oeis_a400884

namespace A400884

noncomputable section

private def w (s : Shape) : ℝ := 1 / (s.val.2 : ℝ) + 1 / (hyp s.val : ℝ)

private lemma legs (s : Shape) : 0 < s.val.2 ∧ s.val.2 ≤ hyp s.val := by
  have h := s.property
  rcases h with ⟨hx, hy, _, he⟩
  constructor
  · omega
  · by_contra! hh
    nlinarith

private def euclid (p j : ℕ) : ℕ × ℕ :=
  (min (p^2 - (2*j)^2) (2*p*(2*j)), max (p^2 - (2*j)^2) (2*p*(2*j)))

private lemma euclid_hyp {p j : ℕ} (h : 2*j < p) :
    hyp (euclid p j) = p^2 + (2*j)^2 := by
  have hh : (2*j)^2 ≤ p^2 := by nlinarith
  have hs : ((p^2 - (2*j)^2 : ℕ) : ℤ) = (p : ℤ)^2 - (2*(j : ℤ))^2 := by
    rw [Nat.cast_sub hh]
    push_cast
    ring
  have he : (p^2 - (2*j)^2)^2 + (2*p*(2*j))^2 = (p^2 + (2*j)^2)^2 := by
    zify
    rw [hs]
    ring
  unfold hyp euclid
  rcases le_total (p^2 - (2*j)^2) (2*p*(2*j)) with hl | hl
  · rw [min_eq_left hl, max_eq_right hl, he, Nat.sqrt_eq']
  · rw [min_eq_right hl, max_eq_left hl, add_comm, he, Nat.sqrt_eq']

private def packet := {x : Nat.Primes × ℕ // x.1.val ≠ 2 ∧ 0 < x.2 ∧ 2*x.2 < x.1.val}

private lemma diff_odd {p j : ℕ} (hp : Odd p) (h : 2*j < p) :
    (p^2 - (2*j)^2) % 2 = 1 := by
  have hh : (2*j)^2 ≤ p^2 := by nlinarith
  have e : p^2 - (2*j)^2 + (2*j)^2 = p^2 := Nat.sub_add_cancel hh
  have ep := congrArg (· % 2) e
  rw [Nat.add_mod, pow_two, Nat.mul_mod p p 2, Nat.odd_iff.mp hp] at ep
  simp [pow_two, Nat.mul_mod] at ep
  simpa only [pow_two] using ep

private def shapeOf (x : packet) : Shape := by
  rcases x with ⟨⟨⟨p, hp⟩, j⟩, hp2, hj, hjp⟩
  have ho := hp.odd_of_ne_two hp2
  have hcop : p.Coprime (2*j) := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hjp) (Nat.le_of_dvd (by omega) h))
  have hh : (2*j)^2 ≤ p^2 := by nlinarith
  have hs : ((p^2 - (2*j)^2 : ℕ) : ℤ) = (p : ℤ)^2 - (2*(j : ℤ))^2 := by
    rw [Nat.cast_sub hh]
    push_cast
    ring
  have hco : (p^2 - (2*j)^2).Coprime (2*p*(2*j)) := by
    have h := (PythagoreanTriple.coprime_classification (x := ((p^2 - (2*j)^2 : ℕ) : ℤ))
      (y := ((2*p*(2*j) : ℕ) : ℤ)) (z := ((p^2 + (2*j)^2 : ℕ) : ℤ))).mpr
      ⟨p, (2*j : ℕ), Or.inl ⟨by push_cast; exact hs, by push_cast; ring⟩,
       Or.inl (by push_cast; ring), by exact_mod_cast hcop,
       Or.inr ⟨by exact_mod_cast Nat.odd_iff.mp ho, by simp⟩⟩
    exact_mod_cast h.2
  have hne : p^2 - (2*j)^2 ≠ 2*p*(2*j) := by
    intro he
    have h := diff_odd ho hjp
    rw [he] at h
    simp [Nat.mul_mod] at h
  have e := euclid_hyp hjp
  refine ⟨euclid p j, ?_⟩
  unfold primitive
  rw [e]
  have he : (p^2 - (2*j)^2)^2 + (2*p*(2*j))^2 = (p^2 + (2*j)^2)^2 := by
    zify
    rw [hs]
    ring
  change 0 < min (p^2 - (2*j)^2) (2*p*(2*j)) ∧
    min (p^2 - (2*j)^2) (2*p*(2*j)) < max (p^2 - (2*j)^2) (2*p*(2*j)) ∧
    (min (p^2 - (2*j)^2) (2*p*(2*j))).Coprime (max (p^2 - (2*j)^2) (2*p*(2*j))) ∧ _
  have hd : 0 < p^2 - (2*j)^2 := Nat.sub_pos_of_lt (by nlinarith)
  have hm : 0 < 2*p*(2*j) := by
    have hp0 : 0 < p := hp.pos
    positivity
  rcases lt_or_gt_of_ne hne with h | h
  · exact by simpa [euclid, min_eq_left h.le, max_eq_right h.le] using And.intro hd ⟨h, hco, he⟩
  · exact by simpa [euclid, min_eq_right h.le, max_eq_left h.le, add_comm] using And.intro hm ⟨h, hco.symm, by simpa only [add_comm] using he⟩

private def oddLeg (s : ℕ × ℕ) : ℕ := if s.1 % 2 = 1 then s.1 else s.2

private lemma oddLeg_euclid {p j : ℕ} (hp : Odd p) (h : 2*j < p) :
    oddLeg (euclid p j) = p^2 - (2*j)^2 := by
  have ho := diff_odd hp h
  have he : 2*p*(2*j) % 2 = 0 := by simp [Nat.mul_mod]
  rcases le_total (p^2 - (2*j)^2) (2*p*(2*j)) with hl | hl
  · simp [oddLeg, euclid, min_eq_left hl, ho]
  · simp [oddLeg, euclid, min_eq_right hl, max_eq_left hl, he]

private lemma shapeOf_inj : Function.Injective shapeOf := by
  rintro ⟨⟨p,j⟩, hp2,hj,hjp⟩ ⟨⟨q,k⟩, hq2,hk,hkq⟩ h
  have hv : euclid p.val j = euclid q.val k := congrArg Subtype.val h
  have hz := congrArg hyp hv
  rw [euclid_hyp hjp, euclid_hyp hkq] at hz
  have ho := congrArg oddLeg hv
  rw [oddLeg_euclid (p.property.odd_of_ne_two hp2) hjp,
      oddLeg_euclid (q.property.odd_of_ne_two hq2) hkq] at ho
  have ep : (2*j)^2 ≤ p.val^2 := by nlinarith
  have eq : (2*k)^2 ≤ q.val^2 := by nlinarith
  dsimp at ho hz hjp hkq
  have hpp := Nat.sub_add_cancel ep
  have hqq := Nat.sub_add_cancel eq
  have hpq : p.val^2 = q.val^2 := by omega
  have hjk : (2*j)^2 = (2*k)^2 := by omega
  exact Subtype.ext (Prod.ext (Subtype.ext (by nlinarith)) (by nlinarith))

private def mkPacket (p : {p : Nat.Primes // p.val ≠ 2}) (j : Fin (p.val.val / 2)) : packet :=
  ⟨(p.val, j.val + 1), p.property, by omega, by
    have hp := Nat.odd_iff.mp (p.val.property.odd_of_ne_two p.property)
    have hj := j.isLt
    change 2 * (j.val + 1) < p.val.val
    omega⟩

private lemma weight_packet (p : {p : Nat.Primes // p.val ≠ 2}) (j : Fin (p.val.val / 2)) :
    1 / (2 * (p.val.val : ℝ)^2) ≤ w (shapeOf (mkPacket p j)) := by
  let x := mkPacket p j
  have h := x.property.2.2
  have hh : (2*x.val.2)^2 ≤ x.val.1.val^2 := by nlinarith
  have hz : hyp (shapeOf x).val = x.val.1.val^2 + (2*x.val.2)^2 := by
    rcases x with ⟨⟨⟨p,hp⟩, j⟩, hp2, hj, hjp⟩
    exact euclid_hyp hjp
  have hy := legs (shapeOf x)
  change 1 / (2 * (x.val.1.val : ℝ)^2) ≤ w (shapeOf x)
  have hb : (hyp (shapeOf x).val : ℝ) ≤ 2 * (x.val.1.val : ℝ)^2 := by
    rw [hz]
    have ht : x.val.1.val^2 + (2*x.val.2)^2 ≤ 2*x.val.1.val^2 := by omega
    exact_mod_cast ht
  unfold w
  have hl : (0:ℝ) < (hyp (shapeOf x).val : ℝ) := by exact_mod_cast (hy.1.trans_le hy.2)
  have hw := one_div_le_one_div_of_le hl hb
  linarith [show 0 ≤ 1 / ((shapeOf x).val.2 : ℝ) by positivity]

private lemma weight_pos (s : Shape) : 0 < w s := by
  have h := legs s
  have h₁ : (0:ℝ) < s.val.2 := by exact_mod_cast h.1
  have h₂ : (0:ℝ) < hyp s.val := by exact_mod_cast h.1.trans_le h.2
  unfold w
  positivity

/-- The triangles with an odd prime as their larger Euclid parameter suffice. -/
private lemma weight_diverges : ¬ Summable w := by
  intro hw
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := (∑' s, w s)*6+1) (fun _ => by positivity)
  intro u
  classical
  let U := {p : Nat.Primes // p.val ≠ 2}
  let v : Finset U := (u.filter (fun p => p.val ≠ 2)).subtype (fun p => p.val ≠ 2)
  let e : (Σ p : U, Fin (p.val.val / 2)) ↪ Shape :=
    ⟨fun z => shapeOf (mkPacket z.1 z.2), by
      rintro ⟨p,j⟩ ⟨q,k⟩ h
      have h := congrArg Subtype.val (shapeOf_inj h)
      have hp : p = q := Subtype.ext (congrArg Prod.fst h)
      subst q
      have hj : j = k := Fin.ext (by simpa [mkPacket] using congrArg Prod.snd h)
      subst k
      rfl⟩
  have hb := hw.sum_le_tsum ((v.sigma (fun p => Finset.univ)).map e) (fun s _ => (weight_pos s).le)
  rw [sum_map, sum_sigma] at hb
  have hp (p : U) : 1 / (p.val.val : ℝ) ≤ 6 * ∑ j : Fin (p.val.val / 2), w (shapeOf (mkPacket p j)) := by
    have hsum := sum_le_sum (s := (univ : Finset (Fin (p.val.val / 2))))
      (fun j _ => weight_packet p j)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hnum : p.val.val ≤ 3 * (p.val.val / 2) := by
      have ht := p.val.property.two_le
      have hn := p.property
      omega
    have hc : (0:ℝ) < p.val.val := by exact_mod_cast p.val.property.pos
    have hn : (p.val.val : ℝ) ≤ 3 * ((p.val.val / 2 : ℕ) : ℝ) := by exact_mod_cast hnum
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num))
    calc
      1 / (p.val.val : ℝ) = (p.val.val : ℝ) / (p.val.val : ℝ)^2 := by field_simp
      _ ≤ (3 * ((p.val.val / 2 : ℕ) : ℝ)) / (p.val.val : ℝ)^2 :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ = _ := by ring
  have hv := sum_le_sum (s := v) (fun p _ => hp p)
  rw [← mul_sum] at hv
  have hv' : ∑ p ∈ u.filter (fun p => p.val ≠ 2), (1 / (p.val : ℝ)) =
      ∑ p ∈ v, 1 / (p.val.val : ℝ) := by
        symm
        exact sum_subtype_of_mem (f := fun p : Nat.Primes => 1 / (p.val : ℝ))
          (fun p hp => (mem_filter.mp hp).2)
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  have he : ∑ p ∈ u.filter (fun p => ¬p.val ≠ 2), (1 / (p.val : ℝ)) ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ ({two} : Finset Nat.Primes), (1 / (p.val : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_singleton.mpr (Subtype.ext (not_not.mp (mem_filter.mp hp).2))
        · intros
          positivity
      _ ≤ 1 := by rw [sum_singleton]; norm_num [two]
  rw [← sum_filter_add_sum_filter_not u (fun p : Nat.Primes => p.val ≠ 2), hv']
  change (∑ p ∈ v, ∑ j : Fin (p.val.val / 2), w (shapeOf (mkPacket p j))) ≤ _ at hb
  linarith


private lemma sum_blocks (f : ℕ → ℝ) (d b : ℕ) (hp : ∀ k, f (d+k) = f k) :
    ∑ k ∈ range (d*b), f k = (b:ℝ) * ∑ k ∈ range d, f k := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, add_comm (d*b), sum_range_add, Nat.cast_succ]
    simp_rw [hp, ih]
    ring

private def rem (d k : ℕ) : ℝ := ((k % d : ℕ) : ℝ) / d

private lemma rem_period (d q k : ℕ) : rem d (q*(d+k)) = rem d (q*k) := by
  simp [rem, Nat.mul_add, Nat.add_mod, Nat.mul_mod]

private lemma rem_sum (d : ℕ) (hd : 0 < d) :
    ∑ k ∈ range d, rem d k = ((d:ℝ)-1)/2 := by
  unfold rem
  rw [← sum_div]
  have hs : ∑ k ∈ range d, ((k % d : ℕ) : ℝ) = ∑ k ∈ range d, (k : ℝ) :=
    sum_congr rfl (fun k hk => by rw [Nat.mod_eq_of_lt (mem_range.mp hk)])
  rw [hs]
  have h := sum_range_id_mul_two d
  have h' : (∑ k ∈ range d, (k:ℝ))*2 = d*((d:ℝ)-1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hd, ← Nat.cast_mul, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_sum, ← Nat.cast_mul, h]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (div_eq_iff (by positivity)).mpr
  linarith

/-- Reflection pairs the nonzero residues with their complements. -/
private lemma rem_sample_sum (d q : ℕ) (hd : 0 < d) :
    ∑ k ∈ range d, rem d (q*k) ≤ ∑ k ∈ range d, rem d k := by
  let f := fun k => rem d (q*k)
  have h0 : f 0 = 0 := by simp [f, rem]
  have hshift : ∑ k ∈ range (d-1), f (k+1) = ∑ k ∈ range d, f k := by
    conv_rhs => rw [show d = (d-1)+1 by omega, sum_range_succ', h0, add_zero]
  have href : ∑ k ∈ range (d-1), f (d-1-k) = ∑ k ∈ range (d-1), f (k+1) := by
    rw [← sum_range_reflect (fun k => f (k+1))]
    apply sum_congr rfl
    intro k hk
    congr 1
    have := mem_range.mp hk
    omega
  have hpair (k : ℕ) (hk : k ∈ range (d-1)) : f (k+1) + f (d-1-k) ≤ 1 := by
    have he : q*(k+1)+q*(d-1-k) = q*d := by
      rw [← Nat.mul_add, show k+1+(d-1-k)=d by have := mem_range.mp hk; omega]
    have hm := congrArg (· % d) he
    rw [Nat.add_mod, Nat.mul_mod_left] at hm
    have hle : (q*(k+1))%d + (q*(d-1-k))%d ≤ d := by
      have h₁ := Nat.mod_lt (q*(k+1)) hd
      have h₂ := Nat.mod_lt (q*(d-1-k)) hd
      have h₃ := Nat.dvd_of_mod_eq_zero hm
      rcases h₃ with ⟨t, ht⟩
      by_contra! hf
      have ht' : 2 ≤ t := by
        by_contra! h
        interval_cases t <;> omega
      have := Nat.mul_le_mul_left d ht'
      omega
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    dsimp [f, rem]
    rw [← add_div, div_le_iff₀ hd', one_mul]
    exact_mod_cast hle
  have hh := sum_le_sum hpair
  rw [sum_add_distrib, href, hshift, sum_const, card_range, nsmul_eq_mul, mul_one] at hh
  rw [rem_sum d hd]
  change (∑ k ∈ range d, f k) ≤ _
  have ht : ((d-1 : ℕ) : ℝ) = (d:ℝ)-1 := by simpa using (Nat.cast_sub (R := ℝ) hd)
  linarith

private lemma sum_shift (f : ℕ → ℝ) (p : ℕ) (hp : f p = f 0) :
    ∑ k ∈ range p, f (k+1) = ∑ k ∈ range p, f k := by
  rw [← add_right_cancel_iff (a := f 0), ← sum_range_succ' f p, sum_range_succ f p, hp]

private lemma rem_gap (d q p : ℕ) (hd : 0 < d) (hp : d ∣ p) :
    ∑ k ∈ range p, ∑ r ∈ range q, (rem d (q*k+q) - rem d (q*k+1+r)) ≤
      if d ∣ q then -((p:ℝ)*q*(1-1/(d:ℝ))/2) else 0 := by
  have hp1 : d ∣ p*q := hp.mul_right _
  have hu : (∑ i ∈ range (p*q), rem d (i+1)) =
      (p:ℝ)*q*(1-1/(d:ℝ))/2 := by
    obtain ⟨b, hb⟩ := hp1
    have hs := sum_shift (rem d) d (by simp [rem])
    have he : (p:ℝ)*q = d*b := by exact_mod_cast hb
    rw [hb, sum_blocks _ _ _ (fun k => by simpa [Nat.add_assoc] using rem_period d 1 (k+1)),
      hs, rem_sum d hd, he]
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    field_simp
  have hjoin (b : ℕ) : ∑ k ∈ range b, ∑ r ∈ range q, rem d (q*k+1+r) =
       ∑ i ∈ range (b*q), rem d (i+1) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]
      congr 1
      apply sum_congr rfl
      intro r _
      congr 1
      rw [Nat.mul_comm q b]
      omega
  have hshift : (∑ k ∈ range p, rem d (q*k+q)) = ∑ k ∈ range p, rem d (q*k) := by
    have hh : rem d (q*p) = 0 := by
      unfold rem
      rw [Nat.mod_eq_zero_of_dvd (hp.mul_left q)]
      simp
    simpa only [Nat.mul_succ] using sum_shift (fun k => rem d (q*k)) p
      (by simpa [rem] using hh)
  simp_rw [sum_sub_distrib]
  rw [hjoin, hu]
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, hshift]
  split_ifs with hdq
  · have hz : ∑ k ∈ range p, rem d (q*k) = 0 := by
      apply sum_eq_zero
      intro k _
      simp [rem, Nat.mod_eq_zero_of_dvd (hdq.mul_right k)]
    rw [hz]
    ring_nf
    exact le_rfl
  · obtain ⟨b, rfl⟩ := hp
    rw [sum_blocks _ _ _ (rem_period d q)]
    have hh := rem_sample_sum d q hd
    rw [rem_sum d hd] at hh
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg b))
      (Nat.cast_nonneg (α := ℝ) q)
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have he : (d:ℝ)*(1-1/(d:ℝ)) = d-1 := by field_simp
    push_cast
    rw [show (d:ℝ)*b*q*(1-1/(d:ℝ))/2 = q*(b*((d:ℝ)*(1-1/(d:ℝ))))/2 by ring, he]
    linarith

private def residue (s : Shape) (n : ℕ) : ℝ :=
    rem s.val.2 n + rem (hyp s.val) n

private def deficit (s : Shape) (n : ℕ) : ℝ :=
    n * w s ^ 2 - (count n s : ℝ) / n

private lemma count_root (s : Shape) (n : ℕ) :
    ((n / s.val.2 : ℕ) : ℝ) + ((n / hyp s.val : ℕ) : ℝ) =
    n*w s - residue s n := by
  have hy := legs s
  have hd (d : ℕ) (h : 0 < d) : ((n / d : ℕ) : ℝ) = n / (d : ℝ) - rem d n := by
    have e : ((n%d:ℕ):ℝ) + (d:ℝ)*((n/d:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n d
    have hd : (0:ℝ) < d := by exact_mod_cast h
    unfold rem
    field_simp
    linarith
  rw [hd _ hy.1, hd _ (hy.1.trans_le hy.2)]
  unfold w residue
  ring

private lemma deficit_eq (s : Shape) {n : ℕ} (hn : 0 < n) :
    deficit s n = 2*w s*residue s n - residue s n ^ 2/n := by
  unfold deficit count
  push_cast
  rw [count_root]
  have hh : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

private lemma residue_bounds (s : Shape) (n : ℕ) : 0 ≤ residue s n ∧ residue s n ≤ 2 := by
  have h (d : ℕ) (hd : 0 < d) : rem d n ≤ 1 := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    unfold rem
    apply (div_le_iff₀ hd').2
    rw [one_mul]
    exact_mod_cast (Nat.mod_lt n hd).le
  have hy := legs s
  unfold residue
  constructor
  · unfold rem
    positivity
  · linarith [h _ hy.1, h _ (hy.1.trans_le hy.2)]

private lemma deficit_growth (s : Shape) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    deficit s n - deficit s m ≤ 2*((n:ℝ)-m)*w s^2 := by
  have hc : (count m s : ℝ) ≤ count n s := by
    exact_mod_cast (pow_le_pow_left' (Nat.add_le_add (Nat.div_le_div_right hmn)
      (Nat.div_le_div_right hmn)) 2 : count m s ≤ count n s)
  have hb : (count m s : ℝ) ≤ (m*w s)^2 := by
    unfold count
    push_cast
    rw [count_root]
    have hx : 0 ≤ (m:ℝ)*w s-residue s m := by rw [← count_root]; positivity
    exact pow_le_pow_left₀ hx (by linarith [(residue_bounds s m).1]) _
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have ht : 0 ≤ (1/(m:ℝ) - 1/n) := sub_nonneg.mpr (one_div_le_one_div_of_le hm' hmn')
  have hx := mul_le_mul_of_nonneg_right hb ht
  have hy := div_le_div_of_nonneg_right hc hn'.le
  have hz : ((m:ℝ)*w s)^2 * (1/(m:ℝ)-1/n) ≤ ((n:ℝ)-m)*w s^2 := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (w s)) (sq_nonneg ((n:ℝ)-m))]
  unfold deficit
  rw [mul_sub, mul_one_div, mul_one_div] at hx
  linarith

private lemma finite_count (n : ℕ) : ∀ s ∉ shapes n, count n s = 0 := by
  classical
  intro s hs
  have h : n < s.val.2 := by
    by_contra! hn
    apply hs
    have hx := s.property.2.1
    simp [shapes, hn, hx.le.trans hn]
  simp [count, Nat.div_eq_of_lt h, Nat.div_eq_of_lt (h.trans_le (legs s).2)]

private def total (n : ℕ) : ℝ := K*n - (a n : ℝ)/n

private lemma sum_deficit (H : Summable (fun s : Shape => w s^2)) (n : ℕ) :
    Summable (fun s => deficit s n) ∧ ∑' s, deficit s n = total n := by
  have ht : (∑' s, (count n s : ℝ)) = a n := by
    rw [tsum_eq_sum (s := shapes n) (fun s hs => by simp [finite_count n s hs])]
    simp [a]
  have hc : Summable (fun s => (count n s : ℝ)) :=
    summable_of_ne_finset_zero (s := shapes n) (fun s hs => by simp [finite_count n s hs])
  constructor
  · exact (H.mul_left _).sub (hc.div_const _)
  · unfold deficit total
    change _ = (∑' s, w s^2)*n - (a n : ℝ)/n
    rw [(H.mul_left _).tsum_sub (hc.div_const _), tsum_mul_left, tsum_div_const, ht]
    rw [mul_comm (n:ℝ)]

private lemma total_gap (H : Summable (fun s : Shape => w s^2)) (t : Finset Shape)
    {m n q : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hq : n ≤ m+q) :
    total n - total m ≤ (∑ s ∈ t, (deficit s n - deficit s m)) +
      2*q*(K-∑ s ∈ t, w s^2) := by
  have hg := (sum_deficit H n).1.sub (sum_deficit H m).1
  have he := hg.sum_add_tsum_compl (s := t)
  rw [(sum_deficit H n).1.tsum_sub (sum_deficit H m).1, (sum_deficit H n).2,
    (sum_deficit H m).2] at he
  have ht := H.sum_add_tsum_compl (s := t)
  change _ + _ = K at ht
  have hh : ∑' s : {s : Shape // s ∉ t}, (deficit s n - deficit s m) ≤
      ∑' s : {s : Shape // s ∉ t}, 2*(q:ℝ)*w s^2 :=
    Summable.tsum_le_tsum (fun s => (deficit_growth s.val hm hmn).trans (by
      have hh : (n:ℝ) ≤ (m:ℝ)+q := by exact_mod_cast hq
      gcongr
      linarith)) (hg.subtype _) ((H.mul_left _).subtype _)
  rw [tsum_mul_left] at hh
  have ht' : (∑' s : {s : Shape // s ∉ t}, w s.val^2) = K - ∑ s ∈ t, w s^2 := by
    exact eq_sub_of_add_eq' ht
  rw [ht'] at hh
  exact he.symm ▸ add_le_add_right hh _

private lemma gap_upper (s : Shape) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    deficit s n - deficit s m ≤ 2*w s*(residue s n-residue s m) + 4/(m:ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ : 0 ≤ residue s n ^ 2/(n:ℝ) := by positivity
  have h₂ : residue s m ^ 2/(m:ℝ) ≤ 4/(m:ℝ) := by
    apply div_le_div_of_nonneg_right _ hm'.le
    nlinarith [(residue_bounds s m).1, (residue_bounds s m).2]
  rw [deficit_eq s hm, deficit_eq s (hm.trans_le hmn)]
  linarith

private def period (t : Finset Shape) : ℕ := ∏ s ∈ t, s.val.2 * hyp s.val

private lemma period_pos (t : Finset Shape) : 0 < period t :=
  prod_pos (fun s _ => Nat.mul_pos (legs s).1 ((legs s).1.trans_le (legs s).2))

private lemma dvd_period (t : Finset Shape) {s : Shape} (hs : s ∈ t) :
    s.val.2 ∣ period t ∧ hyp s.val ∣ period t :=
  ⟨(dvd_mul_right _ _).trans (dvd_prod_of_mem _ hs),
    (dvd_mul_left _ _).trans (dvd_prod_of_mem _ hs)⟩

private lemma rem_add_multiple {d b : ℕ} (h : d ∣ b) (k : ℕ) :
    rem d (b+k) = rem d k := by
  simp [rem, ← Nat.mod_add_mod b d k, Nat.mod_eq_zero_of_dvd h]

private lemma residue_gap (t u : Finset Shape) {b : ℕ}
    (hb : period t ∣ b) {s : Shape} (hs : s ∈ t) :
    (∑ k ∈ range (period t), ∑ r ∈ range (period u),
      (residue s (b+(period u*k+period u)) - residue s (b+(period u*k+1+r)))) ≤
      if s ∈ u then -((period t:ℝ)*period u/4) else 0 := by
  classical
  let p := period t
  let q := period u
  let y := s.val.2
  let z := hyp s.val
  have hy : 0 < y := (legs s).1
  have hz : 0 < z := hy.trans_le (legs s).2
  have hpd := dvd_period t hs
  have h₁ := rem_gap y q p hy hpd.1
  have h₂ := rem_gap z q p hz hpd.2
  change (∑ k ∈ range p, ∑ r ∈ range q,
    ((rem y (b+(q*k+q)) + rem z (b+(q*k+q))) -
      (rem y (b+(q*k+1+r)) + rem z (b+(q*k+1+r))))) ≤ _
  have hdy : y ∣ b := hpd.1.trans hb
  have hdz : z ∣ b := hpd.2.trans hb
  simp only [rem_add_multiple hdy, rem_add_multiple hdz]
  simp_rw [show ∀ a b c d : ℝ, (a+b)-(c+d) = (a-c)+(b-d) from
    fun a b c d => by ring, sum_add_distrib]
  have hy2 : 2 ≤ y := by
    have := s.property.1
    have := s.property.2.1
    dsimp [y]
    omega
  have hy2' : (2:ℝ) ≤ y := by exact_mod_cast hy2
  have hc : 0 ≤ (p:ℝ)*q := by positivity
  have hny : 1/(y:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hy2'
  have hnz : 1/(z:ℝ) ≤ 1 := by
    have h : (1:ℝ) ≤ z := by exact_mod_cast hz
    simpa using one_div_le_one_div_of_le zero_lt_one h
  have hn₁ := mul_le_mul_of_nonneg_left hny hc
  have hn₂ := mul_le_mul_of_nonneg_left hnz hc
  split_ifs with hu
  · have hq := dvd_period u hu
    have hyq : y ∣ q := hq.1
    have hzq : z ∣ q := hq.2
    rw [if_pos hyq] at h₁
    rw [if_pos hzq] at h₂
    change _ ≤ -((p:ℝ)*q/4)
    linarith
  · split_ifs at h₁ h₂ <;> linarith

private lemma L_pos : 0 < L := by
  unfold L
  have hh : 1 < 1 + Real.sqrt 2 := by
    have := Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)
    linarith
  have := Real.log_pos hh
  have := Real.pi_pos
  positivity

private lemma normalized {C : ℝ} {n : ℕ} (hn : 0 < n)
    (h : |(a n : ℝ) - (K*(n:ℝ)^2-L*(n:ℝ)*Real.log n)| ≤ C*n) :
    |total n-L*Real.log n| ≤ C := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : (a n : ℝ) - (K*(n:ℝ)^2-L*(n:ℝ)*Real.log n) =
      -(total n-L*Real.log n)*n := by
    unfold total
    field_simp
    ring
  rw [he, abs_mul, abs_neg, abs_of_pos hn'] at h
  exact le_of_mul_le_mul_right h hn'

private theorem refute : ¬ (type_of% @OMA.S_oeis_a400884.main) := by
  classical
  rintro ⟨C, hC, N, h⟩
  have hnorm (n : ℕ) (hn : 0 < n) (hN : N ≤ n) := normalized hn (h n hN)
  have hK : K ≠ 0 := by
    intro hzero
    have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_atTop.1 hlog) (C/L+1))
    let m := max (max N n) 1
    have hm : 0 < m := by dsimp [m]; omega
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have he := (abs_le.mp (hnorm m hm (by dsimp [m]; omega))).1
    have hh := hn m (by dsimp [m]; omega)
    have hl := L_pos
    have ht : C+L ≤ L * Real.log (m:ℝ) := by
      have hx := mul_le_mul_of_nonneg_left hh hl.le
      have he : L*(C/L+1) = C+L := by field_simp
      rwa [he] at hx
    unfold total at he
    rw [hzero, zero_mul, zero_sub] at he
    have ha : 0 ≤ (a m : ℝ)/(m:ℝ) := by positivity
    linarith
  have H : Summable (fun s : Shape => w s^2) := by
    by_contra hn
    exact hK (tsum_eq_zero_of_not_summable hn)
  have hlarge : ∃ u : Finset Shape, 4*C+6 < ∑ s ∈ u, w s := by
    by_contra! hu
    exact weight_diverges (summable_of_sum_le (fun s => (weight_pos s).le) hu)
  obtain ⟨u, hu⟩ := hlarge
  let q := period u
  have hq : 0 < q := period_pos u
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have htend : Tendsto (fun t : Finset Shape => ∑ s ∈ t, w s^2) atTop (𝓝 K) :=
    H.hasSum
  obtain ⟨v, hv⟩ := eventually_atTop.mp ((tendsto_order.1 htend).1
    (K-1/(2*(q:ℝ))) (sub_lt_self _ (by positivity)))
  let t := v ∪ u
  let p := period t
  have hp : 0 < p := period_pos t
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hut : u ⊆ t := subset_union_right
  have hv' := hv t (show v ⊆ t from subset_union_left)
  have htail : 2*(q:ℝ)*(K-∑ s ∈ t, w s^2) ≤ 1 := by
    have hh : 0 < 2*(q:ℝ) := by positivity
    apply le_of_lt
    calc
      _ < (2*(q:ℝ)) * (1/(2*(q:ℝ))) :=
        mul_lt_mul_of_pos_left (by linarith) hh
      _ = 1 := by field_simp
  let b := p*(N+4*t.card+1)
  have hb : period t ∣ b := dvd_mul_right _ _
  have hb' : N+4*t.card+1 ≤ b := by
    change N+4*t.card+1 ≤ p*(N+4*t.card+1)
    calc
      _ = 1*(N+4*t.card+1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  let n := fun k => b+(q*k+q)
  let m := fun k r => b+(q*k+1+r)
  have hm (k r : ℕ) : 0 < m k r := by dsimp [m]; omega
  have hmn (k r : ℕ) (hr : r ∈ range q) : m k r ≤ n k := by
    have := mem_range.mp hr
    dsimp [m,n]
    omega
  have hnm (k r : ℕ) : n k ≤ m k r + q := by dsimp [m,n]; omega
  have herr (k r : ℕ) : (∑ _s ∈ t, (4:ℝ)/m k r) ≤ 1 := by
    simp only [sum_const, nsmul_eq_mul]
    have hh : (0:ℝ) < m k r := by exact_mod_cast hm k r
    rw [← mul_div_assoc, div_le_iff₀ hh, one_mul]
    have hx : 4*t.card ≤ m k r := by dsimp [m]; omega
    exact_mod_cast (show t.card*4 ≤ m k r by simpa [Nat.mul_comm] using hx)
  have hpoint (k r : ℕ) (hr : r ∈ range q) :
      -2*C ≤ (∑ s ∈ t, 2*w s*(residue s (n k)-residue s (m k r)))+2 := by
    have hn := (hm k r).trans_le (hmn k r hr)
    have hmN : N ≤ m k r := by dsimp [m]; omega
    have hnN := hmN.trans (hmn k r hr)
    have hl := (abs_le.mp (hnorm (n k) hn hnN)).1
    have hr' := (abs_le.mp (hnorm (m k r) (hm k r) hmN)).2
    have hm' : (0:ℝ) < m k r := by exact_mod_cast hm k r
    have hle : (m k r:ℝ) ≤ n k := by exact_mod_cast hmn k r hr
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hm' hle) L_pos.le
    have hg := total_gap H t (hm k r) (hmn k r hr) (hnm k r)
    have hs := sum_le_sum (s := t) (fun s _ => gap_upper s (hm k r) (hmn k r hr))
    rw [sum_add_distrib] at hs
    linarith [herr k r]
  let F := fun (s : Shape) (k r : ℕ) => residue s (n k)-residue s (m k r)
  have hav : (p:ℝ)*q*(-2*C-2) ≤
      ∑ s ∈ t, 2*w s * (∑ k ∈ range p, ∑ r ∈ range q, F s k r) := by
    calc
      _ = ∑ k ∈ range p, ∑ r ∈ range q, (-2*C-2) := by simp [mul_assoc]; ring
      _ ≤ ∑ k ∈ range p, ∑ r ∈ range q, ∑ s ∈ t, 2*w s*F s k r := by
        apply sum_le_sum
        intro k _
        apply sum_le_sum
        intro r hr
        have := hpoint k r hr
        dsimp [F]
        linarith
      _ = _ := by
        simp_rw [sum_comm (s := range q) (t := t), sum_comm (s := range p) (t := t), mul_sum]
  have hav' : (∑ s ∈ t, 2*w s * (∑ k ∈ range p, ∑ r ∈ range q, F s k r)) ≤
      -((p:ℝ)*q/2) * (∑ s ∈ u, w s) := by
    calc
      _ ≤ ∑ s ∈ t, if s ∈ u then -((p:ℝ)*q/2)*w s else 0 := by
        apply sum_le_sum
        intro s hs
        have hg := residue_gap t u hb hs
        change (∑ k ∈ range p, ∑ r ∈ range q, F s k r) ≤ _ at hg
        have hw : 0 ≤ 2*w s := by have := weight_pos s; positivity
        have hm := mul_le_mul_of_nonneg_left hg hw
        split_ifs at hg hm ⊢ <;> linarith
      _ = _ := by
        rw [← sum_filter]
        rw [show t.filter (· ∈ u) = u by ext s; simp only [mem_filter]; exact and_iff_right_of_imp (hut ·)]
        rw [mul_sum]
  have hpos : 0 < (p:ℝ)*q/2 := by positivity
  have hbad := mul_lt_mul_of_neg_left hu (neg_neg_of_pos hpos)
  have hc := hav.trans hav'
  nlinarith [mul_pos hp' hq']

end
end A400884

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a400884.main) :=
  A400884.refute
