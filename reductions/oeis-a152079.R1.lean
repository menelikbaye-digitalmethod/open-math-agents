import OMAStatements.S_oeis_a152079

namespace OMA.R_oeis_a152079_R1

open OMA.S_oeis_a152079 Finset

/-- Height of the first pair simultaneously free of small prime divisors. -/
def H1 : Prop := ∀ B : ℕ, ∃ y : ℕ, B < y ∧
  (sInf {k : ℕ | y < k ∧ ∀ p : ℕ, p.Prime → p ≤ y →
    ¬ p ∣ k ∧ ¬ p ∣ moserDeBruijn k})^2 < y^3

/-- Upper bound for the semiprime contribution in the same window. -/
def H2 : Prop := by
  classical
  exact ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
    let T := (Ioc y (y^3).sqrt).filter fun k => k^2 < y^3 ∧
      ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ k ∧ ¬ p ∣ moserDeBruijn k
    2*(T.filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ y<p ∧ p≤q ∧
      moserDeBruijn k=p*q).card ≤ T.card

lemma bit (x b : ℕ) (hb : b<2) :
    moserDeBruijn (b+2*x) = b+4*moserDeBruijn x := by
  by_cases hz : b=0 ∧ x=0
  · obtain ⟨rfl,rfl⟩ := hz
    decide
  · rw [moserDeBruijn,Nat.digits_add 2 (by decide) b x hb (by omega)]
    rfl

lemma shift (t k : ℕ) : moserDeBruijn (2^t*k) = 4^t*moserDeBruijn k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ' 2, mul_assoc, ← Nat.zero_add (2*(2^t*k)), bit _ 0 (by decide),ih,pow_succ' 4]
    ring

lemma two_bits (t k b : ℕ) (hb : b=1 ∨ b=2) :
    moserDeBruijn (2^(t+2)*k+b) = 4^(t+2)*moserDeBruijn k+b^2 := by
  rcases hb with rfl | rfl
  · rw [show 2^(t+2)*k+1 = 1+2*(2^(t+1)*k) by rw [pow_succ 2 (t+1)]; ring,
      bit _ 1 (by decide),shift,pow_succ 4 (t+1)]
    ring
  · rw [show 2^(t+2)*k+2 = 2*(1+2*(2^t*k)) by rw [pow_add]; ring,
      ← Nat.zero_add (2*(1+2*(2^t*k))),bit _ 0 (by decide),bit _ 1 (by decide),shift,pow_add]
    ring

/-- Every pair of residues modulo an odd modulus occurs with arbitrarily
large odd input and odd output. -/
lemma joint_residues {q : ℕ} (hq : Odd q) (a b : ZMod q) (B : ℕ) :
    ∃ k : ℕ, B ≤ k ∧ Odd k ∧ Odd (moserDeBruijn k) ∧
      (k : ZMod q)=a ∧ (moserDeBruijn k : ZMod q)=b := by
  obtain ⟨h,hh⟩ := hq
  have pos : 0 < q := by omega
  let : NeZero q := ⟨pos.ne'⟩
  let L := 2*q.totient
  have len : 2 ≤ L := by have := Nat.totient_pos.mpr pos; dsimp [L]; omega
  have cop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have euler : (2 : ZMod q)^q.totient = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.ModEq.pow_totient cop)
  have period2 : (2 : ZMod q)^L = 1 := by simp [L,mul_comm 2 q.totient,pow_mul,euler]
  have period4 : (4 : ZMod q)^L = 1 := by
    rw [show (4:ZMod q) = 2^2 by norm_num,← pow_mul,mul_comm, pow_mul,period2,one_pow]
  have append (k d : ℕ) (hd : d=1 ∨ d=2) :
      k ≤ 2^L*k+d ∧ ((2^L*k+d : ℕ) : ZMod q)=k+d ∧
      (moserDeBruijn (2^L*k+d) : ZMod q)=moserDeBruijn k+d^2 := by
    have hm := two_bits (L-2) k d hd
    rw [Nat.sub_add_cancel len] at hm
    refine ⟨(Nat.le_mul_of_pos_left _ (by positivity : 0<2^L)).trans (by omega),?_,?_⟩
    · push_cast
      rw [period2,one_mul]
    · rw [hm]
      push_cast
      rw [period4,one_mul]
  have walk (i j : ℕ) : ∃ k : ℕ, B ≤ k ∧
      (k : ZMod q)=B+i+2*j ∧ (moserDeBruijn k : ZMod q)=moserDeBruijn B+i+4*j := by
    induction j with
    | zero =>
      induction i with
      | zero => exact ⟨B,le_rfl,by simp,by simp⟩
      | succ i ih =>
        obtain ⟨k,lo,u,v⟩ := ih
        obtain ⟨ge,s₁,s₂⟩ := append k 1 (Or.inl rfl)
        exact ⟨_,lo.trans ge,by rw [s₁,u]; push_cast; ring,by rw [s₂,v]; push_cast; ring⟩
    | succ j ih =>
      obtain ⟨k,lo,u,v⟩ := ih
      obtain ⟨ge,s₁,s₂⟩ := append k 2 (Or.inr rfl)
      exact ⟨_,lo.trans ge,by rw [s₁,u]; push_cast; ring,by rw [s₂,v]; push_cast; ring⟩
  have inv : (2 : ZMod q)*((h:ZMod q)+1)=1 := by
    have z : (q : ZMod q) = 2*(h:ZMod q)+1 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        congrArg (fun k : ℕ => (k : ZMod q)) hh
    rw [ZMod.natCast_self] at z
    linear_combination -z
  let x : ZMod q := a-B-1
  let z : ZMod q := b-moserDeBruijn B-1
  let v := ((h:ZMod q)+1)*(z-x)
  let u := x-2*v
  have twice : 2*v = z-x := by dsimp [v]; rw [← mul_assoc,inv,one_mul]
  obtain ⟨k,lo,r,s⟩ := walk u.val v.val
  simp only [ZMod.natCast_zmod_val] at r s
  obtain ⟨ge,s₁,s₂⟩ := append k 1 (Or.inl rfl)
  refine ⟨_,lo.trans ge,?_,?_,?_,?_⟩
  · refine ⟨2^(L-1)*k,?_⟩
    rw [show 2^L=2^(L-1)*2 by rw [← pow_succ]; congr 1; omega]
    ring
  · have hm := two_bits (L-2) k 1 (Or.inl rfl)
    rw [Nat.sub_add_cancel len] at hm
    rw [hm]
    refine ⟨2*4^(L-1)*moserDeBruijn k,?_⟩
    rw [show 4^L=4^(L-1)*4 by rw [← pow_succ]; congr 1; omega]
    ring
  · rw [s₁,r]
    dsimp [u,x]
    push_cast
    ring
  · rw [s₂,s]
    dsimp [u]
    push_cast
    dsimp [x,z] at twice ⊢
    linear_combination twice

lemma rough_exists (y : ℕ) : ∃ k : ℕ, y < k ∧ ∀ p : ℕ, p.Prime → p ≤ y →
    ¬ p ∣ k ∧ ¬ p ∣ moserDeBruijn k := by
  let F := (range (y+1)).filter (fun p : ℕ => p.Prime ∧ p ≠ 2)
  let q := ∏ p ∈ F, p
  have odd : Odd q := by
    have nd : ¬ 2 ∣ q := by
      intro hd
      obtain ⟨p,hm,d⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
      obtain ⟨_,hp,ne⟩ := mem_filter.mp hm
      exact ne ((hp.eq_one_or_self_of_dvd 2 d).resolve_left (by decide)).symm
    exact ⟨q/2,by omega⟩
  obtain ⟨k,hk,ok,om,u,v⟩ := joint_residues odd 1 1 (y+1)
  refine ⟨k,hk,?_⟩
  intro p hp hy
  by_cases he : p=2
  · subst p
    obtain ⟨v,hv⟩ := ok
    obtain ⟨w,hw⟩ := om
    exact ⟨by omega,by omega⟩
  have dp : p ∣ q := dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,he⟩)
  have avoid {x : ℕ} (hx : (x : ZMod q)=1) : ¬ p ∣ x := by
    have eq : x ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hx)
    exact fun d => hp.ne_one (Nat.dvd_one.mp ((eq.dvd_iff dp).mp d))
  exact ⟨avoid u,avoid v⟩

lemma bounds (k : ℕ) : k ≤ moserDeBruijn k ∧ moserDeBruijn k ≤ k^2 := by
  have h (L : List ℕ) (digits : ∀ d ∈ L, d<2) :
      Nat.ofDigits 2 L ≤ Nat.ofDigits 4 L ∧ Nat.ofDigits 4 L ≤ (Nat.ofDigits 2 L)^2 := by
    induction L with
    | nil => decide
    | cons d L ih =>
      obtain ⟨lo,hi⟩ := ih (fun _ h => digits _ (by simp [h]))
      have hd := digits d (by simp)
      simp only [Nat.ofDigits_cons]
      interval_cases d <;> constructor <;> first | omega | nlinarith [Nat.zero_le (Nat.ofDigits (2:ℕ) L), Nat.zero_le (Nat.ofDigits (4:ℕ) L)]
  simpa [moserDeBruijn,Nat.ofDigits_digits] using h (Nat.digits 2 k) (fun _ hd => Nat.digits_lt_base (by decide) hd)

/-- An integer with no prime factor at most n is prime or semiprime below the cube. -/
lemma rough_composite {n m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime) (hsize : m < (n+1)^3)
    (rough : ∀ p : ℕ, p.Prime → p ∣ m → n < p) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p ≤ q ∧ m = p*q := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m := Nat.minFac_dvd _
  obtain ⟨q, he⟩ := hpd
  have hq1 : q ≠ 1 := by
    rintro rfl
    simp only [mul_one] at he
    exact hc (he ▸ hp)
  have hq0 : 0 < q := by
    by_contra! hz
    have h := Nat.eq_zero_of_le_zero hz
    simp [h] at he
    omega
  have hqfac : q.minFac ∣ m := he ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
  have hleast : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le hqfac
  have hnp := rough p hp (Nat.minFac_dvd _)
  have hq : q.Prime := by
    by_contra hnq
    have hs := Nat.minFac_sq_le_self hq0 hnq
    have lower : (n+1)^2 ≤ q.minFac^2 := Nat.pow_le_pow_left (by omega) 2
    have hcub := Nat.mul_le_mul (show n+1 ≤ p by omega) (lower.trans hs)
    rw [← he] at hcub
    nlinarith only [hcub,hsize]
  exact ⟨p,q,hp,hq,hnp,hleast.trans (Nat.minFac_le hq0),he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152079.main := by
  classical
  intro heights parity
  obtain ⟨Y,hY⟩ := parity
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨y,hy,height⟩ := heights (max (max Y B) 2)
  have ybig : 2 < y := by omega
  let R := {k : ℕ | y < k ∧ ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ k ∧ ¬ p ∣ moserDeBruijn k}
  let T := (Ioc y (y^3).sqrt).filter fun k => k^2 < y^3 ∧
      ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ k ∧ ¬ p ∣ moserDeBruijn k
  have hm : sInf R ∈ R := Nat.sInf_mem (rough_exists y)
  have mem : sInf R ∈ T := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm.1,Nat.le_sqrt'.mpr height.le⟩,height,hm.2⟩
  have size := hY y (by omega)
  change 2*(T.filter _).card ≤ T.card at size
  have good : ∃ k ∈ T, ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ y<p ∧ p≤q ∧ moserDeBruijn k=p*q := by
    by_contra! bad
    rw [filter_eq_self.mpr bad] at size
    have := card_pos.mpr (show T.Nonempty from ⟨_,mem⟩)
    omega
  obtain ⟨k,hk,good⟩ := good
  obtain ⟨memI,ksq,rough⟩ := mem_filter.mp hk
  obtain ⟨yk,_⟩ := mem_Ioc.mp memI
  have rough' {p : ℕ} (hp : p.Prime) : (p ∣ k ∨ p ∣ moserDeBruijn k) → y<p := by
    intro hd
    by_contra! small
    exact hd.elim (rough p hp small).1 (rough p hp small).2
  have kprime : k.Prime := by
    by_contra hc
    have hmin := rough' (Nat.minFac_prime (by omega : k≠1)) (Or.inl (Nat.minFac_dvd k))
    have hs := Nat.minFac_sq_le_self (by omega : 0<k) hc
    have yl : y^2 ≤ k := (Nat.pow_le_pow_left hmin.le 2).trans hs
    have also := Nat.pow_le_pow_left yl 2
    rw [← pow_mul] at also
    have up : y^3 ≤ y^(2*2) := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  refine ⟨k,⟨kprime,?_⟩,by omega⟩
  by_contra hc
  have h := bounds k
  obtain ⟨p,q,hp,hq,hp',hpq,he⟩ := rough_composite (by omega : 1 < moserDeBruijn k) hc
    ((h.2.trans_lt ksq).trans_le (Nat.pow_le_pow_left (Nat.le_succ _) 3)) (fun p hp d => rough' hp (Or.inr d))
  exact good ⟨p,q,hp,hq,hp',hpq,he⟩

end OMA.R_oeis_a152079_R1
