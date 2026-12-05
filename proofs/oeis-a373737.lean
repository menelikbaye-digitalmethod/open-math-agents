import OMAStatements.S_oeis_a373737

/-!
Write s = uP with P its largest prime factor. We count three disjoint
families of multipliers at the cutoff P^t: divisors of u²P, columns P^j d
with d dividing u, and two additional pure prime powers. Multiplying by s
embeds these multipliers into the actual radical row.
-/

namespace OMA.S_oeis_a373737

open Finset

private def smooth (s B : ℕ) : Finset ℕ :=
  (Icc 1 B).filter (fun d => d.primeFactors ⊆ s.primeFactors)

private theorem smooth_rank {s B : ℕ} (hs : 0 < s) :
    (smooth s B).card ≤ (rowThrough s (s*B)).card := by
  have h : (smooth s B).image (s*·) ⊆ rowThrough s (s*B) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hi, hp⟩ := mem_filter.mp hd
    obtain ⟨hd₁, hdB⟩ := mem_Icc.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hs hd₁, Nat.mul_le_mul_left _ hdB⟩, ?_⟩
    rw [Nat.primeFactors_mul hs.ne' (by omega)]
    exact union_eq_left.mpr hp
  have hi : Function.Injective (s*·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hs he
  simpa [Finset.card_image_of_injective _ hi] using card_le_card h

private theorem squarefree_divisors {u : ℕ} (hu : Squarefree u) {e : ℕ} (he : e≠0) :
    (u^e).divisors.card = (e+1)^u.primeFactors.card := by
  rw [Nat.card_divisors (pow_ne_zero _ hu.ne_zero), Nat.primeFactors_pow _ he]
  calc
    _ = ∏ _p ∈ u.primeFactors, (e+1) := by
      apply prod_congr rfl
      intro p hp
      have heq := Nat.factorization_eq_one_of_squarefree hu (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
      simp [Nat.factorization_pow, heq]
    _ = _ := by simp

private theorem prime_divisors {P : ℕ} (hP : P.Prime) (e : ℕ) :
    (P^e).divisors.card = e+1 := by
  rw [Nat.divisors_prime_pow hP]
  simp

private theorem numeric (m : ℕ) (hm : 0 < m) : 2^m*(m+3) ≤ 2*3^m+2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m=0
    · subst m; decide
    have hi := ih (by omega)
    have hp : 2^m < 3^m := Nat.pow_lt_pow_left (by decide) h
    rw [pow_succ, pow_succ]
    nlinarith

private theorem val_column {u P d : ℕ} (hP : P.Prime) (hc : u.Coprime P)
    (hd : d ∈ u.divisors) (j : ℕ) : (P^j*d).factorization P = j := by
  have hn : ¬ P ∣ d := fun h => hP.coprime_iff_not_dvd.mp hc.symm (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [Nat.factorization_mul (pow_ne_zero _ hP.ne_zero) (Nat.pos_of_mem_divisors hd).ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, hP.factorization_pow]
  simp

private def columns (u P m t : ℕ) : Finset ℕ :=
  ((range (t-(m+1))) ×ˢ u.divisors).image (fun z : ℕ × ℕ => P^(z.1+2)*z.2)

private theorem column_size {u P m t : ℕ} (hP : P.Prime) (hc : u.Coprime P) :
    (columns u P m t).card = (t-(m+1))*u.divisors.card := by
  unfold columns
  rw [card_image_of_injOn, card_product, card_range]
  rintro ⟨i,d⟩ hi ⟨j,e⟩ hj he
  obtain ⟨_, hd⟩ := mem_product.mp hi
  obtain ⟨_, he'⟩ := mem_product.mp hj
  change P^(i+2)*d = P^(j+2)*e at he
  have hv := congrArg (fun w : ℕ => w.factorization P) he
  change (P^(i+2)*d).factorization P = (P^(j+2)*e).factorization P at hv
  rw [val_column hP hc hd, val_column hP hc he'] at hv
  have hi' : i=j := by omega
  subst j
  have := Nat.eq_of_mul_eq_mul_left (pow_pos hP.pos _) he
  simp_all

private theorem column_val {u P m t d : ℕ} (hP : P.Prime) (hc : u.Coprime P)
    (h : d ∈ columns u P m t) : 2 ≤ d.factorization P ∧ d.factorization P + m ≤ t := by
  obtain ⟨⟨i,v⟩, hm, rfl⟩ := mem_image.mp h
  obtain ⟨hi, hv⟩ := mem_product.mp hm
  have hil := mem_range.mp hi
  change 2 ≤ (P^(i+2)*v).factorization P ∧ (P^(i+2)*v).factorization P + m ≤ t
  rw [val_column hP hc hv]
  omega

private theorem low_val {u P p : ℕ} (hu : Squarefree u) (hP : P.Prime)
    (pP : p ≠ P) (hp : p ∈ u.primeFactors) (hc : u.Coprime P)
    {d : ℕ} (hd : d ∈ (u^2*P).divisors) : d.factorization P ≤ 1 ∧ d.factorization p ≤ 2 := by
  have hn := (Nat.pos_of_mem_divisors hd).ne'
  have hmax : (u^2*P) ≠ 0 := mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP.ne_zero
  have hle := (Nat.factorization_le_iff_dvd hn hmax).2 (Nat.dvd_of_mem_divisors hd)
  have h₁ := hle P
  have h₂ := hle p
  have hpu := Nat.factorization_eq_one_of_squarefree hu (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)
  have hPu := Nat.factorization_eq_zero_of_not_dvd (hP.coprime_iff_not_dvd.mp hc.symm)
  simp [Nat.factorization_mul (pow_ne_zero _ hu.ne_zero) hP.ne_zero, Nat.factorization_pow,
    hPu, hpu, hP.factorization, pP.symm] at h₁ h₂
  omega

private theorem count_multipliers {u P p t : ℕ} (hu : Squarefree u) (hP : P.Prime)
    (hp : p ∈ u.primeFactors) (pP : p ≠ P) (hc : u.Coprime P) (ht : 2 ≤ t)
    (lowBound : u^2*P ≤ P^t) (colBound : u ≤ P^u.primeFactors.card)
    (cubeBound : p^3 ≤ P^t) :
    2^u.primeFactors.card*(t+2) ≤ (smooth (u*P) (P^t)).card := by
  let m := u.primeFactors.card
  let A := (u^2*P).divisors
  let B := columns u P m t
  let S := smooth (u*P) (P^t)
  have hm : 0 < m := card_pos.mpr ⟨p,hp⟩
  have H : p.Prime := Nat.prime_of_mem_primeFactors hp
  have huP := Nat.primeFactors_mul hu.ne_zero hP.ne_zero
  have us : u.primeFactors ⊆ (u*P).primeFactors := huP ▸ subset_union_left
  have Ps : P.primeFactors ⊆ (u*P).primeFactors := huP ▸ subset_union_right
  have ps : p.primeFactors ⊆ (u*P).primeFactors :=
    (Nat.primeFactors_mono (Nat.dvd_of_mem_primeFactors hp) hu.ne_zero).trans us
  have As : A ⊆ S := by
    intro d hd
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans lowBound⟩, ?_⟩
    have hf := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd)
      (mul_ne_zero (pow_ne_zero 2 hu.ne_zero) hP.ne_zero)
    rw [Nat.primeFactors_mul (pow_ne_zero 2 hu.ne_zero) hP.ne_zero,
      Nat.primeFactors_pow u (by decide : 2 ≠ 0), ← huP] at hf
    exact hf
  have Bs : B ⊆ S := by
    intro w hw
    obtain ⟨⟨j,d⟩, hz, rfl⟩ := mem_image.mp hw
    obtain ⟨hj,hd⟩ := mem_product.mp hz
    have hjt := mem_range.mp hj
    change P^(j+2)*d ∈ smooth (u*P) (P^t)
    apply mem_filter.mpr
    have hd₀ := Nat.pos_of_mem_divisors hd
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hP.pos _) hd₀, ?_⟩, ?_⟩
    · calc
        _ ≤ P^(j+2)*P^m := Nat.mul_le_mul_left _ ((Nat.divisor_le hd).trans colBound)
        _ = P^(j+2+m) := (pow_add ..).symm
        _ ≤ _ := Nat.pow_le_pow_right hP.pos (by omega)
    · rw [Nat.primeFactors_mul (pow_ne_zero _ hP.ne_zero) hd₀.ne',
        Nat.primeFactors_pow _ (by omega : j+2 ≠ 0)]
      exact union_subset Ps ((Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hu.ne_zero).trans us)
  have topS : P^t ∈ S := by
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨pow_pos hP.pos _, le_rfl⟩, Nat.primeFactors_pow P (by omega : t≠0) ▸ Ps⟩
  have cubeS : p^3 ∈ S := by
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨pow_pos H.pos _, cubeBound⟩, Nat.primeFactors_pow p (by decide : 3≠0) ▸ ps⟩
  have lo {d} (hd : d∈A) := low_val hu hP pP hp hc hd
  have col {d} (hd : d∈B) := column_val hP hc hd
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb => by
    have := (lo ha).1
    have := (col hb).1
    omega)
  have vt : (P^t).factorization P = t := by simp [hP.factorization_pow]
  have v₃ : (p^3).factorization p = 3 := by simp [H.factorization_pow]
  have v₀ : (p^3).factorization P = 0 := by simp [H.factorization_pow, pP]
  have topNew : P^t ∉ A ∪ B := by
    intro hw
    rcases mem_union.mp hw with h|h
    · have := (lo h).1; omega
    · have := (col h).2; omega
  have cubeNew : p^3 ∉ insert (P^t) (A ∪ B) := by
    intro hw
    rcases mem_insert.mp hw with h|h
    · rw [h] at v₀; omega
    · rcases mem_union.mp h with h|h
      · have := (lo h).2; omega
      · have := (col h).1; omega
  have allSub : insert (p^3) (insert (P^t) (A∪B)) ⊆ S :=
    insert_subset cubeS (insert_subset topS (union_subset As Bs))
  have total := card_le_card allSub
  rw [card_insert_of_notMem cubeNew, card_insert_of_notMem topNew, card_union_of_disjoint dis] at total
  have ca : A.card = 3^m*2 := by
    rw [show A=(u^2*P).divisors from rfl, (hc.pow_left 2).card_divisors_mul,
      squarefree_divisors hu (by decide : 2≠0)]
    have hp1 : P.divisors.card=2 := by simpa using prime_divisors hP 1
    rw [hp1]
  have cb : B.card = (t-(m+1))*2^m := by
    rw [show B=columns u P m t from rfl, column_size hP hc]
    have hu1 : u.divisors.card=2^m := by simpa using squarefree_divisors hu (by decide : 1≠0)
    rw [hu1]
  rw [ca, cb] at total
  have hn := numeric m hm
  change 2^m*(t+2) ≤ S.card
  by_cases h : t ≤ m+1
  · have := Nat.mul_le_mul_left (2^m) (show t+2 ≤ m+3 by omega)
    omega
  · have heq : t+2 = (m+3)+(t-(m+1)) := by omega
    rw [heq, Nat.mul_add, Nat.mul_comm (2^m) (t-(m+1))]
    omega

/-- The proposed upper bound itself already has divisor count at most its rank. -/
theorem qualifying_bound {s : ℕ} (hs : 1 < s) (sf : Squarefree s) (composite : ¬ s.Prime) :
    eligible s (s * largest s ^ Nat.log (largest s) (s^2)) := by
  let P := largest s
  let u := s/P
  let t := Nat.log P (s^2)
  have hS := Nat.nonempty_primeFactors.mpr hs
  have hmax : P = s.primeFactors.max' hS := by simp [P, largest, hS]
  have hPs : P∈s.primeFactors := hmax ▸ max'_mem _ _
  have hP := Nat.prime_of_mem_primeFactors hPs
  have hPd := Nat.dvd_of_mem_primeFactors hPs
  have hup : u*P = s := Nat.div_mul_cancel hPd
  have hmaximal {q} (hq : q∈s.primeFactors) : q ≤ P := hmax ▸ le_max' _ _ hq
  have hud : u ∣ s := hup ▸ dvd_mul_right _ _
  have hu := sf.squarefree_of_dvd hud
  have huP : Squarefree (u*P) := hup ▸ sf
  have hc := Nat.coprime_of_squarefree_mul huP
  have hu1 : 1<u := by
    have hn : u ≠ 0 := hu.ne_zero
    have hn₁ : u ≠ 1 := by
      intro h
      rw [h, one_mul] at hup
      exact composite (hup ▸ hP)
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hn, hn₁⟩
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hu1
  have up := Nat.primeFactors_mono hud sf.ne_zero
  have pP : p≠P := by
    rintro rfl
    exact hP.coprime_iff_not_dvd.mp hc.symm (Nat.dvd_of_mem_primeFactors hp)
  have p_le : p ≤ P := hmaximal (up hp)
  have powerBound : u ≤ P^u.primeFactors.card := calc
    u = ∏ q ∈ u.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hu).symm
    _ ≤ ∏ _q ∈ u.primeFactors, P := prod_le_prod' fun _ hq => hmaximal (up hq)
    _ = _ := by simp
  have ht : 2 ≤ t := (Nat.le_log_iff_pow_le hP.one_lt (pow_ne_zero _ sf.ne_zero)).mpr
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hPd) 2)
  have he := Nat.lt_pow_succ_log_self hP.one_lt (s^2)
  change s^2 < P^(t+1) at he
  rw [pow_succ] at he
  have huBound : u^2*P < P^t := by
    apply (Nat.mul_lt_mul_right hP.pos).mp
    calc
      u^2*P*P = s^2 := by rw [← hup]; ring
      _ < _ := he
  have pCube : p^3 ≤ P^t := by
    by_cases hsmall : t=2
    · rw [hsmall, pow_two P] at huBound ⊢
      have hu₂ := (Nat.mul_lt_mul_right hP.pos).mp huBound
      have pu := Nat.le_of_dvd (lt_trans (by decide) hu1) (Nat.dvd_of_mem_primeFactors hp)
      rw [show p^3=p^2*p by ring]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left pu 2).trans hu₂.le) p_le
    · exact (Nat.pow_le_pow_left p_le 3).trans (Nat.pow_le_pow_right hP.pos (by omega))
  have hcount := count_multipliers hu hP hp pP hc ht huBound.le powerBound pCube
  rw [hup] at hcount
  have hrow := smooth_rank (B:=P^t) (by omega : 0<s)
  have hdiv : (s*P^t).divisors.card = 2^u.primeFactors.card*(t+2) := by
    have heq : s*P^t = u*P^(t+1) := by rw [← hup, pow_succ']; ring
    rw [heq, (hc.pow_right (t+1)).card_divisors_mul, prime_divisors hP]
    have hu1' : u.divisors.card = 2^u.primeFactors.card := by
      simpa using squarefree_divisors hu (by decide : 1≠0)
    rw [hu1']
  change s*P^t ∈ rowThrough s (s*P^t) ∧ (s*P^t).divisors.card ≤ (rowThrough s (s*P^t)).card
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) (pow_pos hP.pos _), le_rfl⟩, ?_⟩,
    hdiv ▸ hcount.trans hrow⟩
  rw [Nat.primeFactors_mul sf.ne_zero (pow_ne_zero _ hP.ne_zero),
    Nat.primeFactors_pow P (by omega : t≠0), hP.primeFactors, union_eq_left]
  exact singleton_subset_iff.mpr hPs

end OMA.S_oeis_a373737

open OMA.S_oeis_a373737 in
theorem OMA.solution : type_of% @OMA.S_oeis_a373737.main := by
  classical
  intro s hs sf hc
  have hb := qualifying_bound hs sf hc
  have ex : ∃ k, eligible s k := ⟨_,hb⟩
  exact ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ hy => Nat.find_min' ex hy⟩, Nat.find_min' ex hb⟩
