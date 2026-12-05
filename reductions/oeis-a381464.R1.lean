import OMAStatements.S_oeis_a381464

/-!
The forward-fill process preserves positive assignments. A nonzero cell beyond the
processed prefix therefore comes from a previously computed product.
-/

namespace OMA.R_oeis_a381464_R1

open OMA.S_oeis_a381464


private lemma fill_other (v : ℕ → ℕ) {k x : ℕ} (hne : x ≠ k) :
    fill v k x = v x := by
  unfold fill
  split <;> simp [Function.update_of_ne hne]

private lemma fill_forced (v : ℕ → ℕ) {k : ℕ} (occupied : v k ≠ 0) :
    fill v k k = v k := by
  simp [fill, occupied]

private lemma fill_free (v : ℕ → ℕ) {k : ℕ}
    (tail : ∃ B, ∀ i ≥ B, v i = 0) (free : v k = 0) :
    ∃ t, 1 ≤ t ∧ v (k + t) = 0 ∧ fill v k k = k + t ∧
      ∀ s, 1 ≤ s → s < t → v (k + s) ≠ 0 := by
  obtain ⟨B, hB⟩ := tail
  let C : Set ℕ := {t | 1 ≤ t ∧ v (k + t) = 0}
  have ne : C.Nonempty := ⟨B + 1, by
    change 1 ≤ B + 1 ∧ v (k + (B + 1)) = 0
    exact ⟨by omega, hB _ (by omega)⟩⟩
  have inf_mem : 1 ≤ sInf C ∧ v (k + sInf C) = 0 := Nat.sInf_mem ne
  refine ⟨sInf C, inf_mem.1, inf_mem.2, by simp [fill, free, C], ?_⟩
  intro s pos small zero
  exact (not_le_of_gt small) (Nat.sInf_le (show s ∈ C from ⟨pos, zero⟩))

private lemma st_invariant (n : ℕ) :
    (∃ B, ∀ i ≥ B, st n i = 0) ∧
      ∀ i, 2 ≤ i → st n i ≠ 0 → i < st n i := by
  induction n with
  | zero =>
    refine ⟨⟨2, ?_⟩, ?_⟩
    · intro i hi
      simp [st, show i ≠ 1 by omega]
    · intro i hi hne
      exact (hne (by simp [st, show i ≠ 1 by omega])).elim
  | succ n ih =>
    have hk : n + 2 < fill (st n) (n + 2) (n + 2) := by
      by_cases free : st n (n + 2) = 0
      · obtain ⟨t, pos, _, value, _⟩ := fill_free (st n) ih.1 free
        rw [value]
        omega
      · rw [fill_forced (st n) free]
        exact ih.2 _ (by omega) free
    let y := fill (st n) (n + 2) (n + 2)
    change n + 2 < y at hk
    have hp : y < (n + 2) * y := by
      simpa only [one_mul] using
        (Nat.mul_lt_mul_of_pos_right (show 1 < n + 2 by omega) (show 0 < y by omega))
    obtain ⟨B, hB⟩ := ih.1
    refine ⟨⟨max B (y + 1), ?_⟩, ?_⟩
    · intro i hi
      have hib : B ≤ i := (le_max_left _ _).trans hi
      have hiy : y + 1 ≤ i := (le_max_right _ _).trans hi
      change Function.update (fill (st n) (n + 2)) y ((n + 2) * y) i = 0
      rw [Function.update_of_ne (show i ≠ y by omega), fill_other _ (show i ≠ n + 2 by omega)]
      exact hB i hib
    · intro i hi hne
      change Function.update (fill (st n) (n + 2)) y ((n + 2) * y) i ≠ 0 at hne
      change i < Function.update (fill (st n) (n + 2)) y ((n + 2) * y) i
      by_cases hiy : i = y
      · subst i
        simpa only [Function.update_self] using hp
      · rw [Function.update_of_ne hiy] at hne ⊢
        by_cases hik : i = n + 2
        · subst i
          exact hk
        · rw [fill_other _ hik] at hne ⊢
          exact ih.2 i hi hne

lemma choice_gt {k : ℕ} (hk : 2 ≤ k) : k < (fill (st (k - 2)) k k) := by
  by_cases free : st (k - 2) k = 0
  · obtain ⟨t, pos, _, value, _⟩ := fill_free _ (st_invariant _).1 free
    rw [value]
    omega
  · rw [fill_forced _ free]
    exact (st_invariant _).2 k hk free

lemma choice_free_spec {k : ℕ} (free : st (k - 2) k = 0) :
    ∃ t, 1 ≤ t ∧ st (k - 2) (k + t) = 0 ∧ (fill (st (k - 2)) k k) = k + t ∧
      ∀ s, 1 ≤ s → s < t → st (k - 2) (k + s) ≠ 0 :=
  fill_free _ (st_invariant _).1 free

private lemma choice_regular (n : ℕ) :
    (fill (st ((n + 2) - 2)) (n + 2) (n + 2)) = fill (st n) (n + 2) (n + 2) := by simp

lemma st_step (n x : ℕ) :
    st (n + 1) x =
      Function.update (fill (st n) (n + 2)) ((fill (st ((n + 2) - 2)) (n + 2) (n + 2))) ((n + 2) * (fill (st ((n + 2) - 2)) (n + 2) (n + 2))) x := by
  rw [choice_regular]
  rfl

lemma choice_eq_a {k : ℕ} (hk : 2 ≤ k) : (fill (st (k - 2)) k k) = a k := by
  unfold a
  rw [show k - 1 = (k - 2) + 1 by omega, st_step]
  simp only [show k - 2 + 2 = k by omega]
  rw [Function.update_of_ne (choice_gt hk).ne]

lemma occupied_next {n x : ℕ} (occupied : st n x ≠ 0) : st (n + 1) x ≠ 0 := by
  rw [st_step]
  by_cases target : x = (fill (st ((n + 2) - 2)) (n + 2) (n + 2))
  · subst x
    simpa only [Function.update_self] using
      (Nat.mul_pos (show 0 < n + 2 by omega)
        (lt_trans (show 0 < n + 2 by omega) (choice_gt (show 2 ≤ n + 2 by omega)))).ne'
  · rw [Function.update_of_ne target]
    by_cases here : x = n + 2
    · subst x
      rwa [fill_forced _ occupied]
    · rwa [fill_other _ here]

lemma occupied_later {m n x : ℕ} (hmn : m ≤ n) (occupied : st m x ≠ 0) :
    st n x ≠ 0 := by
  induction hmn with
  | refl => exact occupied
  | step _ ih => exact occupied_next ih

/-- An occupied, unprocessed position stores the product from an earlier step
whose chosen value is that position. This holds even after overwrites. -/
lemma future_history (n : ℕ) {x : ℕ} (future : n + 1 < x) (occupied : st n x ≠ 0) :
    ∃ j, 2 ≤ j ∧ j ≤ n + 1 ∧ (fill (st (j - 2)) j j) = x ∧ st n x = j * x := by
  induction n with
  | zero => exact (occupied (by simp [st, show x ≠ 1 by omega])).elim
  | succ n ih =>
    rw [st_step] at occupied ⊢
    by_cases written : x = (fill (st ((n + 2) - 2)) (n + 2) (n + 2))
    · exact ⟨n + 2, by omega, by omega, written.symm,
        by simp [written, Function.update_self]⟩
    · have same := Function.update_of_ne written ((n + 2) * (fill (st ((n + 2) - 2)) (n + 2) (n + 2)))
        (fill (st n) (n + 2))
      rw [same, fill_other _ (show x ≠ n + 2 by omega)] at occupied ⊢
      obtain ⟨j, low, high, hit, value⟩ := ih (by omega) occupied
      exact ⟨j, low, by omega, hit, value⟩

lemma pre_history {k x : ℕ} (hk : 2 ≤ k) (future : k ≤ x)
    (occupied : st (k - 2) x ≠ 0) :
    ∃ j, 2 ≤ j ∧ j < k ∧ a j = x ∧ st (k - 2) x = j * x := by
  obtain ⟨j, hj, hjk, hit, value⟩ := future_history (k - 2) (by omega) occupied
  exact ⟨j, hj, by omega, (choice_eq_a hj).symm.trans hit, value⟩

/-- At a free index the least available choice cannot collide. At a forced
collision the earlier producers of the index and its image are distinct. -/
lemma forced_collision_history {k : ℕ} (hk : 2 ≤ k)
    (collision : fill (st (k - 2)) k ((fill (st (k - 2)) k k)) ≠ 0) :
    ∃ j h, 2 ≤ j ∧ j < k ∧ 2 ≤ h ∧ h < k ∧ j ≠ h ∧
      a j = k ∧ a k = j * k ∧ a h = j * k ∧
      st (k - 2) k = j * k ∧ st (k - 2) (j * k) = h * (j * k) := by
  have ht := choice_gt hk
  rw [fill_other _ ht.ne'] at collision
  have forced : st (k - 2) k ≠ 0 := by
    intro free
    obtain ⟨t, _, zero, pick, _⟩ := choice_free_spec free
    exact collision (pick.symm ▸ zero)
  obtain ⟨j, hj, hjk, aj, vj⟩ := pre_history hk (le_refl k) forced
  obtain ⟨h, hh, hhk, ah, vh⟩ := pre_history hk ht.le collision
  have pick : (fill (st (k - 2)) k k) = j * k := (fill_forced _ forced).trans vj
  refine ⟨j, h, hj, hjk, hh, hhk, ?_, aj, (choice_eq_a hk).symm.trans pick,
    ah.trans pick, vj, ?_⟩
  · intro same
    exact ht.ne (aj.symm.trans ((congrArg a same).trans ah))
  · simpa only [pick] using vh

/-- If all earlier fresh choices used shifts at most two, then a collision
contains two crossing product edges with strictly ordered predecessors.
The first producer of the failing index is itself forced. -/
lemma ordered_collision {k : ℕ} (hk : 2 ≤ k)
    (earlier : ∀ i, 2 ≤ i → i < k → st (i - 2) i = 0 → a i < i + 3)
    (collision : fill (st (k - 2)) k ((fill (st (k - 2)) k k)) ≠ 0) :
    ∃ q r t s, 2 ≤ q ∧ q < r ∧ r < t ∧ t < s ∧ s < k ∧
      a q = r ∧ a r = k ∧ a t = s ∧
      a s = r * k ∧ a k = r * k ∧ k = q * r ∧ r * k = t * s := by
  obtain ⟨r, s, hr, hrk, hs, hsk, _, ar, ak, as, _, _⟩ :=
    forced_collision_history hk collision
  have forced_s : st (s - 2) s ≠ 0 := by
    intro free
    have bound := earlier s hs hsk free
    have twice : 2 * k ≤ r * k := Nat.mul_le_mul_right k hr
    omega
  obtain ⟨t, ht, hts, at_s, vst⟩ := pre_history hs (le_refl s) forced_s
  have atprod : a s = t * s :=
    (choice_eq_a hs).symm.trans ((fill_forced _ forced_s).trans vst)
  have products : r * k = t * s := as.symm.trans atprod
  have hrt : r < t := by
    by_contra! htr
    have smaller : t * s ≤ r * s := Nat.mul_le_mul_right s htr
    have larger : r * s < r * k := Nat.mul_lt_mul_of_pos_left hsk (by omega)
    omega
  have forced_r : st (r - 2) r ≠ 0 := by
    intro free
    have bound := earlier r hr hrk free
    omega
  obtain ⟨q, hq, hqr, aqr, vqr⟩ := pre_history hr (le_refl r) forced_r
  have aqprod : a r = q * r :=
    (choice_eq_a hr).symm.trans ((fill_forced _ forced_r).trans vqr)
  exact ⟨q, r, t, s, hq, hqr, hrt, hts, hsk, aqr, ar, at_s,
    as, ak, ar.symm.trans aqprod, products⟩

/-- In a ratio of squares, cancelling the gcd of the bases exhibits the
square factors of the two coefficients with one common multiplier. -/
lemma square_ratio {q v r t : ℕ} (hq : 0 < q) (hr : 0 < r) (ht : 0 < t)
    (cross : q * r ^ 2 = v * t ^ 2) :
    ∃ d > 0, q = d * (t / r.gcd t) ^ 2 ∧ v = d * (r / r.gcd t) ^ 2 := by
  let g := r.gcd t
  let R := r / g
  let T := t / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hr
  have hT : 0 < T := Nat.div_gcd_pos_of_pos_right r ht
  have rg : R * g = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r t)
  have tg : T * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right r t)
  have reduced : q * R ^ 2 = v * T ^ 2 := by
    apply Nat.mul_right_cancel (pow_pos hg 2)
    calc
      q * R ^ 2 * g ^ 2 = q * (R * g) ^ 2 := by ring
      _ = v * (T * g) ^ 2 := by simpa only [rg, tg] using cross
      _ = v * T ^ 2 * g ^ 2 := by ring
  have cop : Nat.Coprime (T ^ 2) (R ^ 2) :=
    (Nat.coprime_div_gcd_div_gcd hg).symm.pow 2 2
  have dq : T ^ 2 ∣ q := cop.dvd_of_dvd_mul_right (by
    rw [reduced]
    exact Nat.dvd_mul_left _ _)
  obtain ⟨d, qd⟩ := dq
  have hd : 0 < d := by
    by_contra! zero
    have dz : d = 0 := by omega
    simp [dz] at qd
    omega
  refine ⟨d, hd, qd.trans (Nat.mul_comm _ _), ?_⟩
  apply Nat.mul_right_cancel (pow_pos hT 2)
  calc
    v * T ^ 2 = q * R ^ 2 := reduced.symm
    _ = d * R ^ 2 * T ^ 2 := by rw [qd]; ring

/-- In the crossed product edges of a collision, the earlier edge is either
created by a fresh choice with shift one or two, or has another predecessor
and admits a common-coefficient square factorization. -/
lemma collision_arithmetic {k : ℕ} (hk : 2 ≤ k)
    (earlier : ∀ i, 2 ≤ i → i < k → st (i - 2) i = 0 → a i < i + 3)
    (collision : fill (st (k - 2)) k ((fill (st (k - 2)) k k)) ≠ 0) :
    ∃ q r t s, 2 ≤ q ∧ q < r ∧ r < t ∧ t < s ∧ s < k ∧
      a q = r ∧ a r = k ∧ a t = s ∧ a s = r * k ∧ a k = r * k ∧
      k = q * r ∧ q * r ^ 2 = t * s ∧
      ((st (t - 2) t = 0 ∧
          ((s = t + 1 ∧ (2 * t + 1) ^ 2 = q * (2 * r) ^ 2 + 1) ∨
           (s = t + 2 ∧ (t + 1) ^ 2 = q * r ^ 2 + 1))) ∨
        ∃ v d, 2 ≤ v ∧ v < t ∧ a v = t ∧ s = v * t ∧ 0 < d ∧
          q = d * (t / r.gcd t) ^ 2 ∧ v = d * (r / r.gcd t) ^ 2) := by
  obtain ⟨q, r, t, s, hq, hqr, hrt, hts, hsk, aq, ar, at_s, as, ak, kprod, cross⟩ :=
    ordered_collision hk earlier collision
  have squares : q * r ^ 2 = t * s := by
    calc
      q * r ^ 2 = r * (q * r) := by ring
      _ = r * k := by rw [← kprod]
      _ = t * s := cross
  refine ⟨q, r, t, s, hq, hqr, hrt, hts, hsk, aq, ar, at_s, as, ak, kprod, squares, ?_⟩
  have ht : 2 ≤ t := by omega
  by_cases free : st (t - 2) t = 0
  · have bound := earlier t ht (hts.trans hsk) free
    have shifts : s = t + 1 ∨ s = t + 2 := by omega
    refine Or.inl ⟨free, ?_⟩
    rcases shifts with shift | shift
    · refine Or.inl ⟨shift, ?_⟩
      rw [shift] at squares
      calc
        (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
        _ = q * (2 * r) ^ 2 + 1 := by rw [← squares]; ring
    · refine Or.inr ⟨shift, ?_⟩
      rw [shift] at squares
      calc
        (t + 1) ^ 2 = t * (t + 2) + 1 := by ring
        _ = q * r ^ 2 + 1 := by rw [← squares]
  · obtain ⟨v, hv, hvt, av, value⟩ := pre_history ht (le_refl t) free
    have sprod : s = v * t :=
      at_s.symm.trans ((choice_eq_a ht).symm.trans ((fill_forced _ free).trans value))
    have twoSquares : q * r ^ 2 = v * t ^ 2 :=
      squares.trans (by rw [sprod]; ring)
    obtain ⟨d, hd, dq, dv⟩ := square_ratio (by omega) (by omega) (by omega) twoSquares
    exact Or.inr ⟨v, d, hv, hvt, av, sprod, hd, dq, dv⟩



lemma forced_value {j : ℕ} (hj : 2 ≤ j) (forced : st (j-2) j ≠ 0) :
    ∃ i, 2 ≤ i ∧ i < j ∧ a i = j ∧ a j = i*j := by
  obtain ⟨i,hi,ltj,e,val⟩ := pre_history hj (le_refl j) forced
  exact ⟨i,hi,ltj,e,by
    rw [← choice_eq_a hj]
    simpa only [fill,if_neg forced] using val⟩

lemma distant_target_forced {k j z : ℕ} (hj : 2 ≤ j) (jk : j < k) (kz : k < z)
    (free : st (k-2) k = 0) (target : a j = z) : st (j-2) j ≠ 0 := by
  intro previousFree
  obtain ⟨u,hu,_,chosen,minimal⟩ := choice_free_spec previousFree
  rw [choice_eq_a hj, target] at chosen
  have gap : j+(k-j) = k := by omega
  have blocked := minimal (k-j) (by omega) (by omega)
  rw [gap] at blocked
  exact occupied_later (by omega : j-2 ≤ k-2) blocked free

lemma farGap {k : ℕ} (hk : 2 ≤ k) (free : st (k-2) k = 0)
    (oversize : k+3 ≤ (fill (st (k - 2)) k k)) :
    ∃ s t j l, 2 ≤ s ∧ s < j ∧ j < k ∧ 2 ≤ t ∧ t < l ∧ l < k ∧
      a s = j ∧ a t = l ∧ a j = k+1 ∧ a l = k+2 ∧
      s*j = k+1 ∧ t*l = k+2 ∧ (s*j).Coprime (t*l) := by
  obtain ⟨u,hu,_,choose,first⟩ := choice_free_spec free
  have h1 := first 1 (by decide) (by omega)
  have h2 := first 2 (by decide) (by omega)
  obtain ⟨j,hj,jk,aj,_⟩ := pre_history hk (by omega) h1
  obtain ⟨l,hl,lk,al,_⟩ := pre_history hk (by omega) h2
  obtain ⟨s,hs,sj,as,avj⟩ := forced_value hj (distant_target_forced hj jk (by omega) free aj)
  obtain ⟨t,ht,tl,at',avl⟩ := forced_value hl (distant_target_forced hl lk (by omega) free al)
  have left := avj.symm.trans aj
  have right := avl.symm.trans al
  refine ⟨s,t,j,l,hs,sj,jk,ht,tl,lk,as,at',aj,al,left,right,?_⟩
  rw [left,right]
  exact Nat.coprime_self_add_right.mpr (by simp : (k+1).Coprime 1)

lemma early_product_gap {u v c d : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hc : 1 ≤ c ∧ c ≤ 2) (hd : 1 ≤ d ∧ d ≤ 2) :
    u*(u+c)+1 ≠ v*(v+d) := by
  rintro eq
  rcases lt_trichotomy u v with h|h|h
  · have low := Nat.mul_le_mul (show u+1 ≤ v by omega) (show u+2 ≤ v+d by omega)
    have high := Nat.mul_le_mul_left u (show u+c ≤ u+2 by omega)
    nlinarith
  · subst v
    have hdiv : u ∣ 1 := by
      have dv : u ∣ u*(u+c)+1 := eq ▸ dvd_mul_right u _
      simpa using (Nat.dvd_add_iff_right (dvd_mul_right u (u+c))).mpr dv
    have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
    omega
  · have low := Nat.mul_le_mul (show v+1 ≤ u by omega) (show v+2 ≤ u+c by omega)
    have high := Nat.mul_le_mul_left v (show v+d ≤ v+2 by omega)
    nlinarith

lemma deepGap {k : ℕ} (hk : 2 ≤ k)
    (earlier : ∀ i, 2 ≤ i → i<k → st (i-2) i = 0 → a i < i+3)
    (free : st (k-2) k = 0) (large : k+3 ≤ (fill (st (k - 2)) k k)) :
    ∃ s t j l, 2 ≤ s ∧ s < j ∧ j < k ∧ 2 ≤ t ∧ t < l ∧ l < k ∧
      a s = j ∧ a t = l ∧ a j = k+1 ∧ a l = k+2 ∧
      s*j = k+1 ∧ t*l = k+2 ∧ (s*j).Coprime (t*l) ∧
      ((∃ z, 2 ≤ z ∧ z < s ∧ a z = s ∧ j=z*s) ∨
       (∃ z, 2 ≤ z ∧ z < t ∧ a z = t ∧ l=z*t)) := by
  obtain ⟨s,t,j,l,hs,sj,jk,ht,tl,lk,as,at',aj,al,left,right,cp⟩ := farGap hk free large
  refine ⟨s,t,j,l,hs,sj,jk,ht,tl,lk,as,at',aj,al,left,right,cp,?_⟩
  by_cases sf : st (s-2) s = 0
  · by_cases tf : st (t-2) t = 0
    · have sb := earlier s hs (by omega) sf
      have tb := earlier t ht (by omega) tf
      have sep := early_product_gap hs ht (c:=j-s) (d:=l-t)
        (by rw [as] at sb; omega) (by rw [at'] at tb; omega)
      rw [show s+(j-s)=j by omega, show t+(l-t)=l by omega, left,right] at sep
      omega
    · obtain ⟨z,hz,zt,az,eq⟩ := forced_value ht tf
      exact Or.inr ⟨z,hz,zt,az,at'.symm.trans eq⟩
  · obtain ⟨z,hz,zs,az,eq⟩ := forced_value hs sf
    exact Or.inl ⟨z,hz,zs,az,as.symm.trans eq⟩



/-- Consecutive vertices at arbitrary (possibly unequal) positive iterate depths
cannot both come from even seed products. Thus one seed has gap two and an odd root. -/
lemma iterate_consecutive_deep_odd_two
    {r u s v n j : ℕ} (firstShift : u = 1 ∨ u = 2)
    (secondShift : v = 1 ∨ v = 2) (hn : 1 ≤ n) (hj : 1 ≤ j)
    (near :
      (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[j]) (s, s + v)).2 =
        (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[n]) (r, r + u)).2 + 1) :
    (u = 2 ∧ Odd r) ∨ (v = 2 ∧ Odd s) := by
  have evenIterate (x w d : ℕ) (shift : w = 1 ∨ w = 2)
      (depth : 1 ≤ d) (notOddTwo : ¬ (w = 2 ∧ Odd x)) :
      (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[d]) (x, x + w)).2 % 2 = 0 := by
    have seedEven : (x * (x + w)) % 2 = 0 := by
      rcases shift with h | h
      · subst w
        rw [Nat.mul_mod]
        have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hx with hx | hx
        · simp [Nat.add_mod, hx]
        · simp [Nat.add_mod, hx]
      · subst w
        have hx : x % 2 = 0 := by
          by_contra hne
          have oddX : Odd x := Nat.odd_iff.mpr (by omega)
          exact notOddTwo ⟨rfl, oddX⟩
        rw [Nat.mul_mod]
        simp [hx]
    have allEven : ∀ d, 1 ≤ d →
        (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[d]) (x, x + w)).2 % 2 = 0 := by
      intro d
      induction d with
      | zero => intro hd; omega
      | succ d ih =>
          intro hd
          by_cases hd0 : d = 0
          · subst d
            rw [Function.iterate_succ_apply']
            change (x * (x + w)) % 2 = 0
            exact seedEven
          · have previous := ih (by omega)
            rw [Function.iterate_succ_apply']
            change ((((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[d]) (x, x + w)).1 *
              (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[d]) (x, x + w)).2) % 2 = 0
            rw [Nat.mul_mod]
            simp [previous]
    exact allEven d depth
  by_contra! both
  have notFirst : ¬ (u = 2 ∧ Odd r) := by
    intro h
    exact both.1 h.1 h.2
  have notSecond : ¬ (v = 2 ∧ Odd s) := by
    intro h
    exact both.2 h.1 h.2
  have firstEven := evenIterate r u n firstShift hn notFirst
  have secondEven := evenIterate s v j secondShift hj notSecond
  omega

/-- Distinct bounded free seeds have separated values at every common positive depth. -/
lemma iterate_same_depth_seed_gap {r s u v n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hu : 1 ≤ u) (hu2 : u ≤ 2) (hv : 1 ≤ v) (hv2 : v ≤ 2)
    (ordered : r < s ∨ (r = s ∧ u < v)) (hn : 1 ≤ n) :
    (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[n]) (r, r + u)).2 + 2 ≤
      (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[n]) (s, s + v)).2 := by
  let step : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1 * p.2)
  change (step^[n] (r, r + u)).2 + 2 ≤ (step^[n] (s, s + v)).2
  have pos (x w d : ℕ) (hx : 0 < x) :
      0 < (step^[d] (x, x + w)).1 ∧ 0 < (step^[d] (x, x + w)).2 := by
    induction d with
    | zero => simp [step]; omega
    | succ d ih =>
        rw [Function.iterate_succ_apply']
        change 0 < (step^[d] (x, x + w)).2 ∧
          0 < (step^[d] (x, x + w)).1 * (step^[d] (x, x + w)).2
        exact ⟨ih.2, Nat.mul_pos ih.1 ih.2⟩
  have mulGap (x y X Y : ℕ) (hxy : x ≤ X) (hy : y + 2 ≤ Y) (hx : 0 < x) :
      x * y + 2 ≤ X * Y := by
    have hX : 1 ≤ X := by omega
    have hmul : x * y ≤ X * y := Nat.mul_le_mul_right y hxy
    have htwo : 2 ≤ 2 * X := by nlinarith
    have hmid : x * y + 2 ≤ X * y + 2 * X := by omega
    have htail : X * y + 2 * X = X * (y + 2) := by ring
    have hend : X * (y + 2) ≤ X * Y := Nat.mul_le_mul_left X (by omega)
    omega
  have seedGap : r * (r + u) + 2 ≤ s * (s + v) := by
    rcases ordered with hrs | ⟨rfl, huv⟩
    · have hrs' : r + 1 ≤ s := by omega
      have hru : r + u ≤ r + 2 := by omega
      have hsv : r + 2 ≤ s + v := by omega
      have hlow : (r + 1) * (r + 2) ≤ s * (s + v) := Nat.mul_le_mul hrs' hsv
      have hhigh : r * (r + u) ≤ r * (r + 2) := Nat.mul_le_mul_left r hru
      have hgap : r * (r + 2) + 2 ≤ (r + 1) * (r + 2) := by nlinarith
      omega
    · have : u = 1 ∧ v = 2 := by omega
      rcases this with ⟨rfl, rfl⟩
      nlinarith
  have pairOrder : ∀ d, 1 ≤ d →
      (step^[d] (r, r + u)).1 ≤ (step^[d] (s, s + v)).1 ∧
      (step^[d] (r, r + u)).2 + 2 ≤ (step^[d] (s, s + v)).2 := by
    intro d
    induction d with
    | zero => intro hd; omega
    | succ d ih =>
        intro hd
        by_cases hd0 : d = 0
        · subst d
          constructor
          · change r + u ≤ s + v
            omega
          · change r * (r + u) + 2 ≤ s * (s + v)
            exact seedGap
        · have prev := ih (by omega)
          have firstLe : (step^[d] (r, r + u)).2 ≤ (step^[d] (s, s + v)).2 :=
            Nat.le_of_add_right_le prev.2
          have positive := pos r u d (by omega)
          have nextGap := mulGap (step^[d] (r, r + u)).1
            (step^[d] (r, r + u)).2 (step^[d] (s, s + v)).1
            (step^[d] (s, s + v)).2 prev.1 prev.2 positive.1
          constructor
          · simpa only [Function.iterate_succ_apply', step] using firstLe
          · simpa only [Function.iterate_succ_apply', step] using nextGap
  exact (pairOrder n hn).2

/-- Different free seeds cannot yield consecutive vertices at equal depths. -/
lemma iterate_same_depth_not_consecutive {r s u v n : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hu : u = 1 ∨ u = 2) (hv : v = 1 ∨ v = 2)
    (hn : 1 ≤ n)
    (near : (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[n]) (s, s + v)).2 =
      (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[n]) (r, r + u)).2 + 1) : False := by
  by_cases hrs : r < s
  · have gap := iterate_same_depth_seed_gap (r := r) (s := s) (u := u) (v := v) (n := n)
      hr hs (by omega) (by omega)
      (by omega) (by omega) (Or.inl hrs) hn
    omega
  · by_cases hsr : s < r
    · have gap := iterate_same_depth_seed_gap (r := s) (s := r) (u := v) (v := u) (n := n)
        hs hr (by omega) (by omega)
        (by omega) (by omega) (Or.inl hsr) hn
      omega
    · have roots : r = s := by omega
      subst s
      by_cases huv : u < v
      · have gap := iterate_same_depth_seed_gap (r := r) (s := r) (u := u) (v := v) (n := n)
          hr hr (by omega) (by omega)
          (by omega) (by omega) (Or.inr ⟨rfl, huv⟩) hn
        omega
      · by_cases hvu : v < u
        · have gap := iterate_same_depth_seed_gap (r := r) (s := r) (u := v) (v := u) (n := n)
            hr hr (by omega) (by omega)
            (by omega) (by omega) (Or.inr ⟨rfl, hvu⟩) hn
          omega
        · have shifts : u = v := by omega
          subst v
          simp at near

/-- The actual earlier edges descend to free seeds and their adjacent products
have unequal depths; equal-depth distinct seeds are separated by the lemma above. -/
lemma actual_product_iterates_have_unequal_depth {k : ℕ}
    (earlier : ∀ i, 2 ≤ i → i < k → st (i - 2) i = 0 → a i < i + 3)
    {s t j l : ℕ} (hs : 2 ≤ s) (sj : s < j) (jk : j < k)
    (ht : 2 ≤ t) (tl : t < l) (lk : l < k)
    (as : a s = j) (atEq : a t = l) (aj : a j = s * j) (al : a l = t * l)
    (near : t * l = s * j + 1) :
    ∃ r u n q v m, 2 ≤ r ∧ 2 ≤ q ∧ (u = 1 ∨ u = 2) ∧ (v = 1 ∨ v = 2) ∧
      1 ≤ n ∧ 1 ≤ m ∧
      (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[n]) (r, r + u)).2 = s * j ∧
      (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[m]) (q, q + v)).2 = t * l ∧ n ≠ m ∧
      st (r - 2) r = 0 ∧ a r = r + u ∧ st (q - 2) q = 0 ∧ a q = q + v ∧
      ((u = 2 ∧ Odd r) ∨ (v = 2 ∧ Odd q)) := by
  let step : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1 * p.2)
  have pairInIterate : ∀ i, 2 ≤ i → i < k →
      ∃ r u n, 2 ≤ r ∧ r ≤ i ∧ (u = 1 ∨ u = 2) ∧
        st (r - 2) r = 0 ∧ a r = r + u ∧ (step^[n] (r, r + u)) = (i, a i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hi hik
        by_cases free : st (i - 2) i = 0
        · obtain ⟨u, hu, _, pick, _⟩ := choice_free_spec free
          have hai : a i = i + u := (choice_eq_a hi).symm.trans pick
          have ub := earlier i hi (by omega) free
          have cases : u = 1 ∨ u = 2 := by omega
          refine ⟨i, u, 0, hi, le_rfl, cases, free, hai, ?_⟩
          simp [step, hai]
        · obtain ⟨p, hp, hpi, hpVal, stored⟩ := pre_history hi (le_refl i) free
          have hai : a i = p * i :=
            (choice_eq_a hi).symm.trans ((fill_forced _ free).trans stored)
          obtain ⟨r, u, n, hr, hri, hu, hfree, har, hpair⟩ :=
            ih p hpi hp (by omega)
          refine ⟨r, u, n + 1, hr, by omega, hu, hfree, har, ?_⟩
          rw [Function.iterate_succ_apply']
          rw [hpair, hpVal, hai]
  obtain ⟨r, u, n, hr, hrj, hu, hfreeR, har, hpairJ⟩ := pairInIterate j (by omega) jk
  obtain ⟨q, v, m, hq, hql, hv, hfreeQ, haq, hpairL⟩ := pairInIterate l (by omega) lk
  have hJ : (step^[n] (r, r + u)).2 = s * j := by simpa [step, aj] using congrArg Prod.snd hpairJ
  have hL : (step^[m] (q, q + v)).2 = t * l := by simpa [step, al] using congrArg Prod.snd hpairL
  have hn : 1 ≤ n := by
    by_contra h
    have hzero : n = 0 := by omega
    have : r + u = s * j := by
      simpa [hzero, step] using (congrArg Prod.snd hpairJ).trans (by rw [aj])
    have hmul : j + 3 ≤ s * j := by
      have hmul : 2 * j ≤ s * j := Nat.mul_le_mul_right j hs
      omega
    omega
  have hm : 1 ≤ m := by
    by_contra h
    have hzero : m = 0 := by omega
    have : q + v = t * l := by
      simpa [hzero, step] using (congrArg Prod.snd hpairL).trans (by rw [al])
    have hmul : l + 3 ≤ t * l := by
      have hmul : 2 * l ≤ t * l := Nat.mul_le_mul_right l ht
      omega
    omega
  have hneq : n ≠ m := by
    intro hnm
    subst m
    have contradiction := iterate_same_depth_not_consecutive hr hq hu hv hn (by rw [hJ, hL]; exact near)
    exact contradiction.elim
  have oddSeed := iterate_consecutive_deep_odd_two hu hv hn hm (by rw [hJ, hL]; exact near)
  exact ⟨r, u, n, q, v, m, hr, hq, hu, hv, hn, hm, hJ, hL, hneq,
    hfreeR, har, hfreeQ, haq, oddSeed⟩


/-- Rule out a fresh intermediate value in the Pell equations forced by a repeated product. -/
def H1 : Prop :=
  ∀ q r t : ℕ, 2 ≤ q → q < r → r < t → a q = r → a r = q*r →
    st (t-2) t = 0 →
    ¬ ((a t = t+1 ∧ t+1 < q*r ∧ (2*t+1)^2 = q*(2*r)^2+1) ∨
       (a t = t+2 ∧ t+2 < q*r ∧ (t+1)^2 = q*r^2+1))

/-- Rule out interlaced forced edges whose previous indices have the same squarefree part. -/
def H2 : Prop :=
  ∀ v q r t d : ℕ, 2 ≤ q → q < r → r < t → 2 ≤ v → v < t →
    a q = r → a r = q*r → a v = t → a t = v*t → v*t < q*r → 0 < d →
    q = d*(t/r.gcd t)^2 → v ≠ d*(r/r.gcd t)^2

/-- Consecutive coprime products of earlier edges require an occupied cell immediately before them.
At least one of the products comes from a chain with three preceding indices. -/
def H3 : Prop :=
  ∀ s t j l : ℕ, 2 ≤ s → s < j → 2 ≤ t → t < l →
    a s = j → a t = l → a j = s*j → a l = t*l →
    j < s*j-1 → l < s*j-1 → (s*j).Coprime (t*l) →
    t*l = s*j+1 →
    ((∃ z, 2 ≤ z ∧ z<s ∧ a z=s ∧ j=z*s) ∨ (∃ z, 2 ≤ z ∧ z<t ∧ a z=t ∧ l=z*t)) →
    (∃ r u n q v m, 2 ≤ r ∧ 2 ≤ q ∧ (u = 1 ∨ u = 2) ∧ (v = 1 ∨ v = 2) ∧
      1 ≤ n ∧ 1 ≤ m ∧
      (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[n]) (r, r + u)).2 = s * j ∧
      (((fun p : ℕ × ℕ => (p.2, p.1 * p.2))^[m]) (q, q + v)).2 = t * l ∧ n ≠ m ∧
      st (r - 2) r = 0 ∧ a r = r + u ∧ st (q - 2) q = 0 ∧ a q = q + v ∧
      ((u = 2 ∧ Odd r) ∨ (v = 2 ∧ Odd q))) →
    st (s*j-3) (s*j-1) ≠ 0


section

private lemma fill_preserves_occupied (v : ℕ → ℕ) {k x : ℕ} (h : v x ≠ 0) :
    fill v k x = v x := by
  by_cases hx : x = k
  · subst x
    exact fill_forced v h
  · exact fill_other v hx

/-- A fresh write never changes a cell that is already occupied. -/
lemma state_value_next (fresh : (∀ k, 2 ≤ k → fill (st (k - 2)) k ((fill (st (k - 2)) k k)) = 0)) {n x : ℕ} (occupied : st n x ≠ 0) :
    st (n + 1) x = st n x := by
  have hn : 2 ≤ n + 2 := by omega
  have zero := fresh (n + 2) hn
  have diff : x ≠ (fill (st ((n + 2) - 2)) (n + 2) (n + 2)) := by
    intro h
    subst x
    rw [fill_other _ (choice_gt hn).ne'] at zero
    rw [show n + 2 - 2 = n by omega] at zero occupied
    exact occupied zero
  rw [st_step, Function.update_of_ne diff]
  exact fill_preserves_occupied _ occupied

lemma state_value_later (fresh : (∀ k, 2 ≤ k → fill (st (k - 2)) k ((fill (st (k - 2)) k k)) = 0)) {m n x : ℕ} (hmn : m ≤ n)
    (occupied : st m x ≠ 0) : st n x = st m x := by
  induction hmn with
  | refl => rfl
  | step hmn ih =>
    rw [state_value_next fresh (occupied_later hmn occupied), ih]

/-- Each fresh forward write persists until its index is read. -/
lemma self_composition (fresh : (∀ k, 2 ≤ k → fill (st (k - 2)) k ((fill (st (k - 2)) k k)) = 0)) {j : ℕ} (hj : 2 ≤ j) :
    a (a j) = j * a j := by
  have gt : j < a j := by rw [← choice_eq_a hj]; exact choice_gt hj
  have stored : st (j - 1) (a j) = j * a j := by
    rw [show j - 1 = (j - 2) + 1 by omega, st_step]
    simp only [show j - 2 + 2 = j by omega, choice_eq_a hj, Function.update_self]
  have pos : st (j - 1) (a j) ≠ 0 := by
    rw [stored]
    exact (Nat.mul_pos (by omega) (by omega)).ne'
  change st (a j - 1) (a j) = j * a j
  rw [state_value_later fresh (show j - 1 ≤ a j - 1 by omega) pos, stored]

lemma a_injective_after_one (fresh : (∀ k, 2 ≤ k → fill (st (k - 2)) k ((fill (st (k - 2)) k k)) = 0)) {i j : ℕ}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (h : a i = a j) : i = j := by
  have hi' := self_composition fresh hi
  have hj' := self_composition fresh hj
  have eq : i * a i = j * a i := by rw [← hi', h, hj']
  have pos : 0 < a i := by
    have hgt := choice_gt hi
    rw [choice_eq_a hi] at hgt
    omega
  exact Nat.eq_of_mul_eq_mul_right pos eq

/-- Every image is occupied immediately after the step that writes it. -/
private lemma image_occupied {j : ℕ} (hj : 2 ≤ j) : st (j - 1) (a j) ≠ 0 := by
  rw [show j - 1 = (j - 2) + 1 by omega, st_step]
  simp only [show j - 2 + 2 = j by omega, choice_eq_a hj,
    Function.update_self]
  have hgt := choice_gt hj
  rw [choice_eq_a hj] at hgt
  exact (Nat.mul_pos (by omega) (by omega)).ne'

/-- The first arithmetic residual is necessary, by injectivity. -/
lemma H1_of_root (root : type_of% @OMA.S_oeis_a381464.main) : H1 := by
  intro q r t hq qr rt aq ar free bad
  have fresh : (∀ k, 2 ≤ k → fill (st (k - 2)) k ((fill (st (k - 2)) k k)) = 0) := (fun k hk => (root k hk).1)
  have hr : 2 ≤ r := by omega
  have ht : 2 ≤ t := by omega
  have hrprod : a (q*r) = q*r^2 := by
    have h := self_composition fresh hr
    rw [ar] at h
    nlinarith [h]
  have htprod : a (a t) = t*a t := self_composition fresh ht
  have hprod : q*r^2 = t*a t := by
    rcases bad with ⟨atval,lt,pell⟩|⟨atval,lt,pell⟩
    · rw [atval]; nlinarith
    · rw [atval]; nlinarith
  have heq : a (q*r) = a (a t) := hrprod.trans (hprod.trans htprod.symm)
  have eq : q*r = a t := a_injective_after_one fresh (by nlinarith) (by
    have gt := choice_gt ht
    rw [choice_eq_a ht] at gt
    omega) heq
  rcases bad with ⟨_,lt,_⟩|⟨_,lt,_⟩ <;> omega

/-- The second arithmetic residual is necessary, by the same injectivity argument. -/
lemma H2_of_root (root : type_of% @OMA.S_oeis_a381464.main) : H2 := by
  intro v q r t d hq qr rt hv vt aq ar av atval lt hd hqeq veq
  have fresh : (∀ k, 2 ≤ k → fill (st (k - 2)) k ((fill (st (k - 2)) k k)) = 0) := (fun k hk => (root k hk).1)
  have hr : 2 ≤ r := by omega
  have ht : 2 ≤ t := by omega
  have hrprod : a (q*r) = q*r^2 := by
    have h := self_composition fresh hr
    rw [ar] at h
    nlinarith [h]
  have htprod : a (v*t) = v*t^2 := by
    have h := self_composition fresh ht
    rw [atval] at h
    nlinarith [h]
  have cross : q*r^2 = v*t^2 := by
    let g := r.gcd t
    let R := r/g
    let T := t/g
    have rg : R*g=r := Nat.div_mul_cancel (Nat.gcd_dvd_left r t)
    have tg : T*g=t := Nat.div_mul_cancel (Nat.gcd_dvd_right r t)
    have r2 : r^2=R^2*g^2 := by rw [←rg]; ring
    have t2 : t^2=T^2*g^2 := by rw [←tg]; ring
    rw [hqeq,veq]
    change d*T^2*r^2=d*R^2*t^2
    rw [r2,t2]
    ring
  have heq : a (q*r) = a (v*t) := hrprod.trans (cross.trans htprod.symm)
  have eq : q*r = v*t := a_injective_after_one fresh (by nlinarith) (by nlinarith) heq
  omega

/-- The gap residual is necessary because both next cells are already occupied. -/
lemma H3_of_root (root : type_of% @OMA.S_oeis_a381464.main) : H3 := by
  intro s t j l hs sj ht tl as atval aj al jk lk cp eq deep witnesses
  let k := s*j-1
  have hk : 2 ≤ k := by dsimp [k]; nlinarith
  have hsj : s*j = k+1 := by
    dsimp [k]
    exact (Nat.sub_add_cancel (by nlinarith : 1 ≤ s*j)).symm
  have htl : t*l = k+2 := by omega
  have hj : 2 ≤ j := by omega
  have hl : 2 ≤ l := by omega
  have occ1 : st (k-2) (k+1) ≠ 0 := by
    have occ := image_occupied hj
    rw [aj,hsj] at occ
    exact occupied_later (by omega : j-1 ≤ k-2) occ
  have occ2 : st (k-2) (k+2) ≠ 0 := by
    have occ := image_occupied hl
    rw [al,htl] at occ
    exact occupied_later (by omega : l-1 ≤ k-2) occ
  intro free
  change st (k-2) k = 0 at free
  have bound := (root k hk).2 free
  obtain ⟨u,hu,_,choose,minimal⟩ := choice_free_spec free
  have choice_eq : (fill (st (k - 2)) k k) = k+u := choose
  change (fill (st (k - 2)) k k) < k+3 at bound
  rw [choice_eq] at bound
  have u1 : u=1 ∨ u=2 := by omega
  rcases u1 with h|h
  · have zz := (choice_free_spec free)
    obtain ⟨v,_,zero,pick,_⟩ := zz
    rw [choice_eq] at pick
    have : v=1 := by omega
    subst v
    exact occ1 (by simpa using zero)
  · obtain ⟨v,_,zero,pick,_⟩ := choice_free_spec free
    rw [choice_eq] at pick
    have : v=2 := by omega
    subst v
    exact occ2 (by simpa using zero)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a381464.main := by
  intro h1 h2 h3 k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have earlier (i : ℕ) (hi : 2 ≤ i) (hik : i < k) (free : st (i-2) i = 0) : a i < i+3 := by
      have old := (ih i hik hi).2 free
      exact (choice_eq_a hi) ▸ old
    constructor
    · by_contra collide
      obtain ⟨q,r,t,s,hq,qr,rt,ts,sk,aq,ar,at',_,_,kprod,_,fresh|forced⟩ :=
        collision_arithmetic hk earlier collide
      · obtain ⟨free,left|right⟩ := fresh
        · exact h1 q r t hq qr rt aq (ar.trans kprod) free (Or.inl
            ⟨at'.trans left.1,by omega,left.2⟩)
        · exact h1 q r t hq qr rt aq (ar.trans kprod) free (Or.inr
            ⟨at'.trans right.1,by omega,right.2⟩)
      · obtain ⟨v,d,hv,vt,av,sp,hd,qeq,veq⟩ := forced
        exact h2 v q r t d hq qr rt hv vt aq (ar.trans kprod) av (at'.trans sp)
          (by omega) hd qeq veq
    · intro free
      by_contra! large
      obtain ⟨s,t,j,l,hs,sj,jk,ht,tl,lk,as,at',aj,al,left,right,cp,deep⟩ :=
        deepGap hk earlier free large
      have obs := h3 s t j l hs sj ht tl as at' (aj.trans left.symm) (al.trans right.symm)
        (by omega) (by omega) cp (by omega) deep
        (actual_product_iterates_have_unequal_depth earlier hs sj jk ht tl lk as at'
          (aj.trans left.symm) (al.trans right.symm) (by omega))
      rw [left,show k+1-3=k-2 by omega,show k+1-1=k by omega] at obs
      exact obs free

end

end OMA.R_oeis_a381464_R1
