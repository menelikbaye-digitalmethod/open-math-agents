import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R2

open Finset
open scoped Classical

theorem res_card (p k : ℕ) (hp : 0 < p) (s : ℕ) :
    ((range (p^(s+1))).filter (fun r => r % p ≤ k ∧
      ∀ j, 2 ≤ j → j ≤ s+1 → 2*(r%p^j) < p^j)).card ≤ (k+1)*((p+1)/2)^s := by
  induction s with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, pow_one]
    calc _ ≤ (range (k+1)).card := by
          apply card_le_card
          intro r hr
          simp only [mem_filter, mem_range] at hr ⊢
          rw [Nat.mod_eq_of_lt hr.1] at hr
          omega
      _ = k+1 := card_range _
  | succ s ih =>
    set g := (p+1)/2
    set Q := p^(s+1) with hQ
    have Qpos : 0 < Q := by positivity
    calc _ ≤ (((range (p^(s+1))).filter (fun r => r % p ≤ k ∧
      ∀ j, 2 ≤ j → j ≤ s+1 → 2*(r%p^j) < p^j)) ×ˢ range g).card := by
          apply card_le_card_of_injOn (fun r => (r % Q, r / Q))
          · intro r hr
            simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hr
            obtain ⟨rlt, rk, rc⟩ := hr
            simp only [coe_product, coe_filter, mem_range, coe_range, Set.mem_prod,
              Set.mem_setOf_eq, Set.mem_Iio]
            have dv : ∀ j, j ≤ s+1 → p^j ∣ Q := fun j hj => pow_dvd_pow p hj
            refine ⟨⟨Nat.mod_lt _ Qpos, ?_, ?_⟩, ?_⟩
            · rw [Nat.mod_mod_of_dvd _ (by simpa using dv 1 (by omega))]; exact rk
            · intro j h2 hj
              rw [Nat.mod_mod_of_dvd _ (dv j hj)]
              exact rc j h2 (by omega)
            · have top := rc (s+2) (by omega) le_rfl
              rw [Nat.mod_eq_of_lt rlt] at top
              have e : p^(s+2) = p*Q := by rw [hQ]; ring
              rw [e] at top
              have q1 := Nat.div_mul_le_self r Q
              have : 2*(r/Q)*Q < p*Q := by nlinarith
              have := lt_of_mul_lt_mul_right this
              omega
          · intro x _ y _ hxy
            simp only [Prod.mk.injEq] at hxy
            rw [← Nat.mod_add_div x Q, ← Nat.mod_add_div y Q, hxy.1, hxy.2]
      _ = _ := card_product _ _
      _ ≤ (k+1)*g^s*g := by rw [card_range]; exact Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem orbit_card (M q T : ℕ) (hq : 0 < q) (hM : 1 ≤ M) (cop : Nat.Coprime M q)
    (R : Finset ℕ) :
    ((range T).filter (fun t => (M*(t+1)-1) % q ∈ R)).card ≤ (T/q+1)*R.card := by
  calc _ ≤ (range (T/q+1) ×ˢ R).card := by
        apply card_le_card_of_injOn (fun t => (t / q, (M*(t+1)-1) % q))
        · intro t ht
          simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ht
          simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, mem_coe]
          refine ⟨?_, ht.2⟩
          have := Nat.div_le_div_right (c := q) ht.1.le
          omega
        · intro x _ y _ hxy
          simp only [Prod.mk.injEq] at hxy
          have m1 : M*(x+1)-1 ≡ M*(y+1)-1 [MOD q] := hxy.2
          have m2 : M*(x+1) ≡ M*(y+1) [MOD q] := by
            have := Nat.ModEq.add_right 1 m1
            have a1 : 1 ≤ M*(x+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
            have a2 : 1 ≤ M*(y+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
            rwa [Nat.sub_add_cancel a1, Nat.sub_add_cancel a2] at this
          have m3 : x+1 ≡ y+1 [MOD q] := Nat.ModEq.cancel_left_of_coprime (by
            rw [Nat.gcd_comm]; exact cop) m2
          have m4 : x ≡ y [MOD q] := Nat.ModEq.add_right_cancel' 1 m3
          rw [← Nat.mod_add_div x q, ← Nat.mod_add_div y q, hxy.1]
          rw [m4]
    _ = _ := by rw [card_product, card_range]

theorem pow_half (p g w : ℕ) (hg : 2*g^2 ≤ p^2) (hgp : g ≤ p) : 2^(w/2)*g^w ≤ p^w := by
  obtain ⟨a, b, rfl, hb⟩ : ∃ a b, w = 2*a + b ∧ b < 2 := ⟨w/2, w%2, (Nat.div_add_mod w 2).symm, Nat.mod_lt _ (by norm_num)⟩
  have e : (2*a+b)/2 = a := by omega
  rw [e]
  calc 2^a*g^(2*a+b) = (2*g^2)^a*g^b := by rw [pow_add, pow_mul, mul_pow]; ring
    _ ≤ (p^2)^a*p^b := Nat.mul_le_mul (Nat.pow_le_pow_left hg _) (Nat.pow_le_pow_left hgp _)
    _ = p^(2*a+b) := by rw [pow_add, pow_mul]

theorem pfacts {B L p : ℕ} (hB : 2 ≤ B) (hp : p.Prime) (hBp : B < p) (hpL : p ≤ 2^L) :
    3 ≤ p ∧ 1 ≤ Nat.log 2 p ∧ Nat.log 2 p + 1 ≤ L ∧ 2^(Nat.log 2 p) ≤ p ∧
      p < 2^(Nat.log 2 p + 1) := by
  have p3 : 3 ≤ p := by omega
  have lo : 2^(Nat.log 2 p) ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hi : p < 2^(Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have m1 : 1 ≤ Nat.log 2 p := by
    by_contra hc
    have : Nat.log 2 p = 0 := by omega
    rw [this] at hi
    omega
  have ne : p ≠ 2^L := by
    intro e
    have L0 : L ≠ 0 := by
      intro z; rw [z] at e; simp at e; omega
    have d2 : 2 ∣ p := e ▸ dvd_pow_self 2 L0
    rcases hp.eq_one_or_self_of_dvd 2 d2 with h | h <;> omega
  have lt : 2^(Nat.log 2 p) < 2^L := lo.trans_lt (lt_of_le_of_ne hpL ne)
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp lt
  exact ⟨p3, m1, by omega, lo, hi⟩

theorem ykey {h c0 L a p m J s : ℕ} (hp3 : 3 ≤ p) (hm : 1 ≤ m) (hmp : 2^m ≤ p)
    (ha : 8*a ≤ 2^c0) (hs : s = L/(m+1)) (hs1 : 1 ≤ s) (hJ : 2*h+2*c0+4*s+8 ≤ J) :
    2^(h+3)*L^2*(a*((p+1)/2)^(J-1))*2^m ≤ (m+1)*m*p^J := by
  set g := (p+1)/2 with hg
  set u := m+1 with hu
  have upos : 0 < u := by omega
  have Ldiv : L < (s+1)*u := by
    have := Nat.lt_mul_div_succ L upos
    rw [hs]; linarith [this]
  have L2 : L^2 ≤ 8*4^s*u*m := by
    have s4 : s^2 ≤ 4^s := by
      have := Nat.lt_two_pow_self (n := s)
      have : s^2 ≤ (2^s)^2 := Nat.pow_le_pow_left this.le 2
      calc s^2 ≤ (2^s)^2 := this
        _ = 4^s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have l1 : L ≤ 2*s*u := by nlinarith
    have u2 : u ≤ 2*m := by omega
    calc L^2 ≤ (2*s*u)^2 := Nat.pow_le_pow_left l1 2
      _ = 4*s^2*(u*u) := by ring
      _ ≤ 4*s^2*(u*(2*m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u2)
      _ = 8*s^2*u*m := by ring
      _ ≤ 8*4^s*u*m := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ s4
  have g2 : 2*g^2 ≤ p^2 := by
    have : 2*g ≤ p+1 := by omega
    nlinarith
  have gp : g ≤ p := by omega
  have half := pow_half p g (J-1) g2 gp
  have ex : h+3+2*s+c0 ≤ (J-1)/2 := by omega
  have e2 : 2^(h+3+2*s+c0) ≤ 2^((J-1)/2) := Nat.pow_le_pow_right (by norm_num) ex
  have pJ : p^(J-1)*2^m ≤ p^J := by
    have : J = (J-1)+1 := by omega
    calc p^(J-1)*2^m ≤ p^(J-1)*p := Nat.mul_le_mul_left _ hmp
      _ = p^J := by rw [← pow_succ, ← this]
  have big : 2^(h+3+2*s+c0) = 2^(h+3)*4^s*2^c0 := by
    rw [pow_add, pow_add, pow_mul]; norm_num
  calc 2^(h+3)*L^2*(a*g^(J-1))*2^m ≤ 2^(h+3)*(8*4^s*u*m)*(a*g^(J-1))*2^m := by
        gcongr
    _ = (u*m)*(2^(h+3)*4^s*(8*a))*g^(J-1)*2^m := by ring
    _ ≤ (u*m)*(2^(h+3)*4^s*2^c0)*g^(J-1)*2^m := by gcongr
    _ = (u*m)*(2^(h+3+2*s+c0)*g^(J-1))*2^m := by rw [big]; ring
    _ ≤ (u*m)*(2^((J-1)/2)*g^(J-1))*2^m := by gcongr
    _ ≤ (u*m)*(p^(J-1))*2^m := by gcongr
    _ = (u*m)*(p^(J-1)*2^m) := by ring
    _ ≤ (u*m)*p^J := by gcongr

theorem fiber_card (m : ℕ) (hm : 1 ≤ m) (F : Finset ℕ)
    (data : ∀ p ∈ F, p.Prime ∧ 2^m ≤ p ∧ p < 2^(m+1)) : m * F.card ≤ 2*2^m := by
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · have : m = 1 := by omega
    subst this
    have : F.card ≤ (Ico 2 4).card := card_le_card (by
      intro p hp; have := data p hp; simp only [mem_Ico]; omega)
    simp at this; omega
  · exact OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.sharp_prime_card h2 data

theorem core (k h d B M L : ℕ) (hd : 4*h+4*Nat.clog 2 (8*(k+1))+18≤d) (hB : 2*k+2≤B)
    (hM : k+1<M) (hfac : ∀ p : ℕ, p.Prime → p∣M → p≤B) :
    2^h*((range (2^(d*L))).filter (fun t =>
      (∀ p : ℕ, p.Prime → 2^L<p → ∀ i≤k, p∣(M*(t+1)-1)-i →
        ∃ j : ℕ, 2≤j ∧ p^j≤2*((M*(t+1)-1)%p^j)) ∧
      ¬(∀ p : ℕ, p.Prime → B<p → ∀ i≤k, p∣(M*(t+1)-1)-i →
        ∃ j : ℕ, 2≤j ∧ p^j≤2*((M*(t+1)-1)%p^j)))).card ≤ 2^(d*L) := by
  set T := 2^(d*L) with hT
  set a := k+1 with ha
  set c0 := Nat.clog 2 (8*a) with hc0
  have h8 : 8*a ≤ 2^c0 := Nat.le_pow_clog (by norm_num) _
  set D := d*L - L - h - c0 with hD
  let J : ℕ → ℕ := fun p => D / (Nat.log 2 p + 1)
  let R : ℕ → Finset ℕ := fun p => (range (p^(J p))).filter (fun r => r % p ≤ k ∧
      ∀ j, 2 ≤ j → j ≤ J p → 2*(r%p^j) < p^j)
  let S : ℕ → Finset ℕ := fun p => (range T).filter (fun t => (M*(t+1)-1) % p^(J p) ∈ R p)
  let P := (Ioc B (2^L)).filter Nat.Prime
  set X := (range T).filter (fun t =>
      (∀ p : ℕ, p.Prime → 2^L<p → ∀ i≤k, p∣(M*(t+1)-1)-i →
        ∃ j : ℕ, 2≤j ∧ p^j≤2*((M*(t+1)-1)%p^j)) ∧
      ¬(∀ p : ℕ, p.Prime → B<p → ∀ i≤k, p∣(M*(t+1)-1)-i →
        ∃ j : ℕ, 2≤j ∧ p^j≤2*((M*(t+1)-1)%p^j))) with hX
  -- the bad set is covered
  have cover : X ⊆ P.biUnion S := by
    intro t ht
    obtain ⟨tr, good, bad⟩ := mem_filter.mp ht
    push_neg at bad
    obtain ⟨p, pp, Bp, i, ik, dv, nc⟩ := bad
    have pL : p ≤ 2^L := by
      by_contra hc
      obtain ⟨j, j2, hj⟩ := good p pp (by omega) i ik dv
      exact absurd hj (not_le.mpr (nc j j2))
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Bp, pL⟩, pp⟩, ?_⟩
    refine mem_filter.mpr ⟨tr, ?_⟩
    set n := M*(t+1)-1 with hn
    have Mt : M ≤ M*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
    have inl : i ≤ n := by omega
    have md : n % p = i := by
      have := (Nat.modEq_iff_dvd' inl).mpr dv
      rw [← this]; exact Nat.mod_eq_of_lt (by omega)
    have ppos : 0 < p := pp.pos
    simp only [R, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (J p) with z | z
      · rw [z, pow_zero, Nat.mod_one, Nat.zero_mod]; omega
      · rw [Nat.mod_mod_of_dvd _ (by simpa using pow_dvd_pow p z)]; omega
    · intro j j2 jJ
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p jJ)]
      exact nc j j2
  by_cases hL : 2^L ≤ B
  · have P0 : P = ∅ := by
      ext p; simp only [P, mem_filter, mem_Ioc, Finset.notMem_empty, iff_false]; omega
    have X0 : X = ∅ := by
      rw [← subset_empty]; simpa [P0] using cover
    rw [X0]; simp
  have L2 : 2 ≤ L := by
    by_contra hc
    interval_cases L <;> simp at hL <;> omega
  have per : ∀ p ∈ P, 3 ≤ p ∧ 1 ≤ Nat.log 2 p ∧ Nat.log 2 p + 1 ≤ L ∧
      2^(Nat.log 2 p) ≤ p ∧ p < 2^(Nat.log 2 p + 1) := fun p hp => by
    obtain ⟨hi, pp⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hi
    exact pfacts (by omega) pp h1 h2
  set e := d - 1 - h - c0 with he
  have dsplit : d*L = e*L + L + h*L + c0*L := by
    have : d = e + 1 + h + c0 := by omega
    rw [this]; ring
  have hhL : h ≤ h*L := Nat.le_mul_of_pos_right _ (by omega)
  have hcL : c0 ≤ c0*L := Nat.le_mul_of_pos_right _ (by omega)
  have DeL : e*L ≤ D := by omega
  have Dsum : D + L + h + c0 = d*L := by omega
  have Jbig : ∀ p ∈ P, e*(L/(Nat.log 2 p + 1)) ≤ J p ∧ 1 ≤ L/(Nat.log 2 p + 1) := by
    intro p hp
    obtain ⟨_, _, uL, _, _⟩ := per p hp
    refine ⟨(Nat.mul_div_le_mul_div_assoc _ _ _).trans (Nat.div_le_div_right DeL), ?_⟩
    exact Nat.div_pos uL (by omega)
  have Jlarge : ∀ p ∈ P, 2*h+2*c0+4*(L/(Nat.log 2 p + 1))+8 ≤ J p := by
    intro p hp
    obtain ⟨j1, s1⟩ := Jbig p hp
    have e1 : 2*h+2*c0+12 ≤ e := by omega
    nlinarith
  have pJD : ∀ p ∈ P, p^(J p) ≤ 2^D := by
    intro p hp
    obtain ⟨_, _, _, _, hi⟩ := per p hp
    calc p^(J p) ≤ (2^(Nat.log 2 p + 1))^(J p) := Nat.pow_le_pow_left hi.le _
      _ = 2^((Nat.log 2 p + 1)*(J p)) := by rw [pow_mul]
      _ ≤ 2^D := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le D _)
  let g : ℕ → ℕ := fun p => (p+1)/2
  let Z : ℕ → ℕ := fun p => a*(g p)^(J p - 1)
  let Y : ℕ → ℕ := fun p => (T/p^(J p))*Z p
  have cardS : ∀ p ∈ P, (S p).card ≤ Y p + Z p := by
    intro p hp
    obtain ⟨_, pp⟩ := mem_filter.mp hp
    have J1 : 1 ≤ J p := by have := Jlarge p hp; omega
    have cop : Nat.Coprime M (p^(J p)) := by
      apply Nat.Coprime.pow_right
      apply Nat.coprime_comm.mp
      apply (Nat.Prime.coprime_iff_not_dvd pp).mpr
      intro hdv
      have := hfac p pp hdv
      have := (per p hp)
      have := (mem_Ioc.mp (mem_filter.mp hp).1).1
      omega
    have o := orbit_card M (p^(J p)) T (by have := pp.pos; positivity) (by omega) cop (R p)
    have r := res_card p k pp.pos (J p - 1)
    rw [Nat.sub_add_cancel J1] at r
    calc (S p).card ≤ (T/p^(J p)+1)*(R p).card := o
      _ ≤ (T/p^(J p)+1)*Z p := Nat.mul_le_mul_left _ r
      _ = Y p + Z p := by simp only [Y]; ring
  have Zsum : 2^(h+2) * ∑ p ∈ P, Z p ≤ T := by
    have each : ∀ p ∈ P, 2^L*(2^(h+2)*Z p) ≤ T := by
      intro p hp
      have J1 : 1 ≤ J p := by have := Jlarge p hp; omega
      have p3 := (per p hp).1
      have zb : Z p ≤ a*2^D := by
        simp only [Z, g]
        apply Nat.mul_le_mul_left
        calc ((p+1)/2)^(J p - 1) ≤ p^(J p - 1) := Nat.pow_le_pow_left (by omega) _
          _ ≤ p^(J p) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ 2^D := pJD p hp
      have : 8*(2^L*(2^(h+2)*Z p)) ≤ 8*T := by
        calc 8*(2^L*(2^(h+2)*Z p)) ≤ 2^L*2^(h+2)*(8*a)*2^D := by
              have := Nat.mul_le_mul_left (8*2^L*2^(h+2)) zb
              calc _ = 8*2^L*2^(h+2)*Z p := by ring
                _ ≤ _ := this
                _ = _ := by ring
          _ ≤ 2^L*2^(h+2)*2^c0*2^D := by gcongr
          _ = 4*T := by
              rw [hT, ← Dsum]
              simp only [pow_add]; ring
          _ ≤ 8*T := by omega
      omega
    have cP : P.card ≤ 2^L := (card_filter_le _ _).trans (by simp)
    have s1 : ∑ p ∈ P, 2^L*(2^(h+2)*Z p) ≤ ∑ p ∈ P, T := sum_le_sum each
    rw [sum_const, smul_eq_mul, ← mul_sum, ← mul_sum] at s1
    have : 2^L*(2^(h+2)*∑ p ∈ P, Z p) ≤ 2^L*T :=
      s1.trans (Nat.mul_le_mul_right _ cP)
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have Yone : ∀ p ∈ P, 2^(h+3)*L^2*Y p*2^(Nat.log 2 p) ≤
      T*(Nat.log 2 p + 1)*Nat.log 2 p := by
    intro p hp
    obtain ⟨p3, m1, _, lo, _⟩ := per p hp
    have yk := ykey (h := h) (c0 := c0) (L := L) (a := a) (J := J p) p3 m1 lo h8 rfl
      (Jbig p hp).2 (Jlarge p hp)
    set m := Nat.log 2 p
    calc 2^(h+3)*L^2*Y p*2^m = (T/p^(J p))*(2^(h+3)*L^2*(a*((p+1)/2)^(J p-1))*2^m) := by
          simp only [Y, Z, g]; ring
      _ ≤ (T/p^(J p))*((m+1)*m*p^(J p)) := Nat.mul_le_mul_left _ yk
      _ = ((T/p^(J p))*p^(J p))*((m+1)*m) := by ring
      _ ≤ T*((m+1)*m) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  have Yfib : ∀ u ∈ range (L+1),
      2^(h+2)*L^2*(∑ p ∈ P with Nat.log 2 p + 1 = u, Y p) ≤ T*u := by
    intro u _
    set F := P.filter (fun p => Nat.log 2 p + 1 = u) with hF
    rcases F.eq_empty_or_nonempty with F0 | ⟨p0, hp0⟩
    · rw [F0]; simp
    obtain ⟨hp0P, hu0⟩ := mem_filter.mp hp0
    have m1 := (per p0 hp0P).2.1
    set m := u - 1 with hm
    have um : u = m+1 := by omega
    have fc : m * F.card ≤ 2*2^m := by
      apply fiber_card m (by omega)
      intro p hp
      obtain ⟨hpP, hu⟩ := mem_filter.mp hp
      obtain ⟨_, _, _, lo, hi⟩ := per p hpP
      have : Nat.log 2 p = m := by omega
      rw [this] at lo hi
      exact ⟨(mem_filter.mp hpP).2, lo, hi⟩
    have each : ∀ p ∈ F, 2^(h+3)*L^2*2^m*Y p ≤ T*u*m := by
      intro p hp
      obtain ⟨hpP, hu⟩ := mem_filter.mp hp
      have := Yone p hpP
      have e1 : Nat.log 2 p = m := by omega
      rw [e1] at this
      rw [um]
      calc 2^(h+3)*L^2*2^m*Y p = 2^(h+3)*L^2*Y p*2^m := by ring
        _ ≤ _ := this
    have s1 := sum_le_sum each
    rw [sum_const, smul_eq_mul, ← mul_sum] at s1
    have : (2*2^m)*(2^(h+2)*L^2*(∑ p ∈ F, Y p)) ≤ (2*2^m)*(T*u) := by
      calc (2*2^m)*(2^(h+2)*L^2*(∑ p ∈ F, Y p)) = 2^(h+3)*L^2*2^m*(∑ p ∈ F, Y p) := by
            rw [show h+3 = (h+2)+1 by omega, pow_succ]; ring
        _ ≤ F.card*(T*u*m) := s1
        _ = (m*F.card)*(T*u) := by ring
        _ ≤ (2*2^m)*(T*u) := Nat.mul_le_mul_right _ fc
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have Ysum : 2^(h+2) * ∑ p ∈ P, Y p ≤ T := by
    have maps : ∀ p ∈ P, Nat.log 2 p + 1 ∈ range (L+1) := fun p hp => by
      have := (per p hp).2.2.1; rw [mem_range]; omega
    rw [← sum_fiberwise_of_maps_to maps] at *
    have s1 := sum_le_sum Yfib
    rw [← mul_sum, ← mul_sum] at s1
    have tri : (∑ u ∈ range (L+1), u) * 2 = (L+1)*L := by
      rw [sum_range_id_mul_two]; simp
    have tri2 : ∑ u ∈ range (L+1), u ≤ L^2 := by nlinarith
    have : L^2*(2^(h+2)*∑ u ∈ range (L+1), ∑ p ∈ P with Nat.log 2 p + 1 = u, Y p) ≤ L^2*T := by
      calc _ = 2^(h+2)*L^2*∑ u ∈ range (L+1), ∑ p ∈ P with Nat.log 2 p + 1 = u, Y p := by ring
        _ ≤ T*∑ u ∈ range (L+1), u := s1
        _ ≤ T*L^2 := Nat.mul_le_mul_left _ tri2
        _ = L^2*T := by ring
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have cX : X.card ≤ ∑ p ∈ P, Y p + ∑ p ∈ P, Z p := by
    rw [← sum_add_distrib]
    exact (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum cardS))
  have e4 : 2^(h+2) = 4*2^h := by rw [pow_add]; ring
  rw [e4] at Ysum Zsum
  calc 2^h*X.card ≤ 2^h*(∑ p ∈ P, Y p + ∑ p ∈ P, Z p) := Nat.mul_le_mul_left _ cX
    _ = 2^h*∑ p ∈ P, Y p + 2^h*∑ p ∈ P, Z p := by ring
    _ ≤ T := by
        have := Ysum; have := Zsum
        rw [mul_assoc] at Ysum Zsum
        omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro k h d B M L hd hB hM hfac
  exact core k h d B M L hd hB hM hfac
