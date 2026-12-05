import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-! Least divisors congruent to one modulo a ranked Fermat prime power. -/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2

private lemma cast_pow_one {b t m : ℕ} :
    (b : ZMod m)^t = 1 ↔ b^t ≡ 1 [MOD m] := by
  simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff (b^t) 1 m

private lemma half_return {x m : ℕ} (ho : Odd x) (hm : Odd m)
    (hx : x ≡ 1 [MOD m]) :
    2 * ((x+1)/2) = x+1 ∧ (x+1)/2 ≡ 1 [MOD m] := by
  have eqn : 2 * ((x+1)/2) = x+1 := by obtain ⟨a, ha⟩ := ho; omega
  refine ⟨eqn, Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr hm) ?_⟩
  rw [eqn]
  exact hx.add_right 1

private lemma summand_dvd {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : d.Prime) (hdiv : d ∣ n) : 1 + d^n.factorization d ∣ 2*n := by
  rw [← (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2,
    OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne']
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hd,hdiv,hn.2.ne'⟩)

private lemma prime_companion {n m d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : 1 < m) (mo : Odd m) (hd : (1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD m] ∧
    ∀ x, 1 < x → x ∣ n → x ≡ 1 [MOD m] → d ≤ x)) (dp : d.Prime) :
    ∃ v w c : ℕ, 0 < v ∧ Odd w ∧ n.factorization d = 2^v*w ∧
      2*c = d^(2^v)+1 ∧ c ∣ n ∧ c ≡ 1 [MOD m] ∧ c % 4 = 1 ∧
      ∀ r, r.Prime → r ∣ c → orderOf (d : ZMod r) = 2^(v+1) ∧ 2^(v+1) ∣ r-1 := by
  obtain ⟨dgt,dd,dr,least⟩ := hd
  have d2 : d ≠ 2 := by
    rintro rfl
    have h := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp dr.symm
    simp at h
    omega
  have od := dp.odd_of_ne_two d2
  have epos := (dp.pow_dvd_iff_le_factorization (n:=n) (k:=1) hn.2.ne').mp (by simpa using dd)
  obtain ⟨v,w,wo,ve⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n.factorization d ≠ 0)
  have hs := summand_dvd hn dp dd
  have fac := wo.nat_add_dvd_pow_add_pow (d^(2^v)) 1
  rw [one_pow, ← pow_mul, ← ve] at fac
  have shift : d^(2^v)+1 ∣ 2*n := fac.trans (by simpa [Nat.add_comm] using hs)
  have ret : d^(2^v) ≡ 1 [MOD m] := by simpa using dr.pow (2^v)
  obtain ⟨eqc,cr⟩ := half_return od.pow mo ret
  let c := (d^(2^v)+1)/2
  have cn : c ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (eqc.symm ▸ shift)
  have vp : 0 < v := by
    by_contra! vz
    have vz' : v = 0 := by omega
    have e : 2*c = d+1 := by simpa [c,vz'] using eqc
    have clt : c < d := by omega
    have cgt : 1 < c := by omega
    exact (Nat.not_le_of_lt clt) (least c cgt cn cr)
  change 2*c = d^(2^v)+1 at eqc
  have c4 : c % 4 = 1 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero vp.ne'
    let x := d^(2^s)
    have xo : Odd x := od.pow
    have eq : 2*c = x^2+1 := by simpa [x,pow_succ (2:ℕ) s,pow_mul] using eqc
    have o := Nat.odd_iff.mp xo
    have sq : x^2 % 8 = 1 := by
      rw [Nat.pow_mod]
      have h : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
      rcases h with h|h|h|h <;> rw [h]
    omega
  refine ⟨v,w,c,vp,wo,ve,eqc,cn,cr,c4,?_⟩
  intro r rp rc
  let _ : Fact r.Prime := ⟨rp⟩
  have rdiv : r ∣ d^(2^v)+1 := eqc ▸ dvd_mul_of_dvd_right rc 2
  have r2 : r ≠ 2 := by rintro rfl; omega
  let _ : Fact (2 < r) := ⟨lt_of_le_of_ne rp.two_le (Ne.symm r2)⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).2 rdiv
  push_cast at z
  have neg : (d : ZMod r)^(2^v) = -1 := eq_neg_of_add_eq_zero_left z
  have ord : orderOf (d : ZMod r) = 2^(v+1) :=
    orderOf_eq_prime_pow (by rw [neg]; exact ZMod.neg_one_ne_one)
      (by rw [pow_succ (2:ℕ),pow_mul,neg,neg_one_sq])
  have dn : (d : ZMod r) ≠ 0 := by
    intro zero
    rw [zero,zero_pow (by positivity : (2:ℕ)^v ≠ 0)] at neg
    exact (one_ne_zero : (1 : ZMod r) ≠ 0) (by simpa using neg.symm)
  exact ⟨ord,ord ▸ ZMod.orderOf_dvd_card_sub_one dn⟩

private lemma prime_power_order {n m d r t : ℕ} (h : (1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD m] ∧
    ∀ x, 1 < x → x ∣ n → x ≡ 1 [MOD m] → d ≤ x))
    (rp : r.Prime) (tp : 0 < t) (eq : r^t = d) : orderOf (r : ZMod m) = t := by
  refine (orderOf_eq_iff tp).2 ⟨cast_pow_one.mpr (eq ▸ h.2.2.1),?_⟩
  intro s st sp ret
  have div : r^s ∣ d := eq ▸ pow_dvd_pow r st.le
  have ge := h.2.2.2 _ (one_lt_pow' rp.one_lt sp.ne') (div.trans h.2.1) (cast_pow_one.mp ret)
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right rp.one_lt st)) (eq ▸ ge)

private lemma mixed_orders {n m d : ℕ} (h : (1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD m] ∧
    ∀ x, 1 < x → x ∣ n → x ≡ 1 [MOD m] → d ≤ x)) (hm : 0 < m)
    (mixed : ¬ IsPrimePow d) {r t : ℕ} (rp : r.Prime) (tp : 0 < t) (div : r^t ∣ d) :
    t < orderOf (r : ZMod m) := by
  have rd := (dvd_pow_self r tp.ne').trans div
  obtain ⟨b,rb⟩ := rd
  have co : r.Coprime m := Nat.coprime_of_mul_modEq_one b (rb ▸ h.2.2.1)
  have finite := cast_pow_one.mpr (Nat.ModEq.pow_totient co)
  have op : 0 < orderOf (r : ZMod m) := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.totient_pos.mpr hm,finite⟩)
  by_contra! le
  have divord := (pow_dvd_pow r le).trans div
  have ge := h.2.2.2 _ (one_lt_pow' rp.one_lt op.ne') (divord.trans h.2.1)
    (cast_pow_one.mp (pow_orderOf_eq_one (r : ZMod m)))
  have eq := le_antisymm (Nat.le_of_dvd (by have := h.1; omega) divord) ge
  exact mixed ((isPrimePow_nat_iff d).mpr ⟨r,_,rp,op,eq⟩)


/-- An odd power of an odd prime power cannot be its full component if
the prime power is the least divisor returning to one. -/
private lemma exclude_odd_multiple {n m d r t : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (mo : Odd m) (h : (1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD m] ∧
    ∀ x, 1 < x → x ∣ n → x ≡ 1 [MOD m] → d ≤ x))
    (rp : r.Prime) (tp : 0 < t) (eq : r^t = d) (ro : r ≠ 2)
    {w : ℕ} (wo : Odd w) (ew : n.factorization r = t*w) : False := by
  have rd : r ∣ n := ((eq ▸ dvd_pow_self r tp.ne') : r ∣ d).trans h.2.1
  have ds := wo.nat_add_dvd_pow_add_pow d 1
  rw [one_pow, ← eq, ← pow_mul, ← ew] at ds
  have shift : d+1 ∣ 2*n := by
    rw [← eq]
    exact ds.trans (by simpa [Nat.add_comm] using summand_dvd hn rp rd)
  have od : Odd d := eq ▸ (rp.odd_of_ne_two ro).pow
  obtain ⟨ec,cr⟩ := half_return od mo h.2.2.1
  have cn := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (ec.symm ▸ shift)
  have dg := h.1
  have ge := h.2.2.2 _ (by obtain ⟨a,ha⟩ := od; omega) cn cr
  omega

private lemma lifted_order_eq {p j r : ℕ} (pp : p.Prime) (po : Odd p)
    (jp : 0 < j) (rg : 1 < r) (co : r.Coprime (p^j)) :
    orderOf (r : ZMod (p^j)) = (let s := orderOf (r : ZMod p); s * p^(j - padicValNat p (r^s-1))) := by
  let _ : Fact p.Prime := ⟨pp⟩
  let s := orderOf (r : ZMod p)
  let t := orderOf (r : ZMod (p^j))
  have pm := dvd_pow_self p jp.ne'
  have cp : r.Coprime p := co.of_dvd_right pm
  have sp : 0 < s := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,Nat.totient_pos.mpr pp.pos,cast_pow_one.mpr (Nat.ModEq.pow_totient cp)⟩)
  have tp : 0 < t := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,Nat.totient_pos.mpr (pow_pos pp.pos _),cast_pow_one.mpr (Nat.ModEq.pow_totient co)⟩)
  have rt := cast_pow_one.mp (pow_orderOf_eq_one (r : ZMod (p^j)))
  have st : s ∣ t := orderOf_dvd_of_pow_eq_one (cast_pow_one.mpr (rt.of_dvd pm))
  have rs := cast_pow_one.mp (pow_orderOf_eq_one (r : ZMod p))
  let x := r^s
  have xg : 1 < x := one_lt_pow' rg sp.ne'
  have pd : p ∣ x-1 := (Nat.modEq_iff_dvd' xg.le).mp rs.symm
  have px : ¬ p ∣ x := by intro h; have := Nat.dvd_sub h pd; simp [Nat.sub_sub_self xg.le] at this; exact pp.ne_one this
  let v := padicValNat p (x-1)
  have criterion (b : ℕ) (bp : 0 < b) :
      r^(s*b) ≡ 1 [MOD p^j] ↔ j ≤ v + padicValNat p b := by
    rw [pow_mul]
    change x^b ≡ 1 [MOD p^j] ↔ _
    have gt := one_lt_pow' xg bp.ne'
    have lte := padicValNat.pow_sub_pow (x:=x) (y:=1) po xg pd px bp.ne'
    simp only [one_pow] at lte
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' gt.le,padicValNat_dvd_iff_le (by omega),lte]
  obtain ⟨b,eb⟩ := st
  have bp : 0 < b := by
    by_contra! h
    have b0 : b = 0 := by omega
    rw [eb,b0,Nat.mul_zero] at tp
    omega
  have jb := (criterion b bp).mp (eb ▸ rt)
  have div : p^(j-v) ∣ b := (padicValNat_dvd_iff_le bp.ne').mpr (by omega)
  have ee : j ≤ v + padicValNat p (p^(j-v)) := by
    rw [padicValNat.prime_pow]
    omega
  have ret := (criterion (p^(j-v)) (pow_pos pp.pos _)).mpr ee
  have dv : t ∣ s * p^(j-v) := orderOf_dvd_of_pow_eq_one (cast_pow_one.mpr ret)
  change t = s*p^(j-v)
  apply Nat.dvd_antisymm dv
  rw [eb]
  exact Nat.mul_dvd_mul_left s div

/-- The exact binary return time also gives a candidate divisor of n. -/
private lemma binary_window {n k u p j : ℕ}
    (hn : n ≠ 0) (pp : p.Prime) (po : Odd p) (jp : 0 < j)
    (ha : n.factorization 2 = 2^k*u) (fermat : p ∣ Nat.fermatNumber k) (div : p^j ∣ u)
    (up : 0 < u) :
    let T := 2^(k+1)*p^(j-padicValNat p (Nat.fermatNumber k))
    orderOf (2 : ZMod (p^j)) = T ∧ 2^T ∣ n := by
  let _ : Fact p.Prime := ⟨pp⟩
  have np : ¬ p ∣ 2 := by
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h
    exact Nat.not_even_iff_odd.mpr po even_two
  have p2 : 2 < p := lt_of_le_of_ne pp.two_le (fun e => np (e ▸ dvd_rfl))
  let _ : Fact (2 < p) := ⟨p2⟩
  let x := 2^(2^k)
  have xf : Nat.fermatNumber k = x+1 := rfl
  have neg : (2 : ZMod p)^(2^k) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2^k)+1) p).mpr fermat
  have base : orderOf (2 : ZMod p) = 2^(k+1) := orderOf_eq_prime_pow
    (by rw [neg]; exact ZMod.neg_one_ne_one) (by rw [pow_succ (2:ℕ),pow_mul,neg,neg_one_sq])
  have xg : 1 < x := one_lt_pow' (by decide) (by positivity)
  have minus : ¬ p ∣ x-1 := by
    intro hd
    rw [xf,show x+1 = (x-1)+2 by omega] at fermat
    exact np ((Nat.dvd_add_iff_right hd).mpr fermat)
  have split : 2^(2^(k+1))-1 = (x-1)*(x+1) := by
    rw [pow_succ (2:ℕ) k,pow_mul]
    change x^2-1 = _
    have h := Nat.sub_add_cancel (by omega : 1 ≤ x)
    nlinarith [Nat.sub_add_cancel (show 1 ≤ x^2 by nlinarith)]
  have val : padicValNat p (2^(2^(k+1))-1) = padicValNat p (Nat.fermatNumber k) := by
    rw [split,padicValNat.mul (by omega) (by positivity),padicValNat.eq_zero_of_not_dvd minus,zero_add,xf]
  have lift := lifted_order_eq pp po jp (by decide : 1 < 2)
    ((Nat.coprime_two_left.mpr po).pow_right j)
  simp only [Nat.cast_ofNat,base,val] at lift
  refine ⟨lift,(Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr ?_⟩
  have fg : 0 < Nat.fermatNumber k := by rw [xf]; omega
  have vp : 1 ≤ padicValNat p (Nat.fermatNumber k) :=
    (padicValNat_dvd_iff_le fg.ne').mp (by simpa using fermat)
  have eqj : j-1+1 = j := by omega
  rw [ha,pow_succ (2:ℕ) k,mul_assoc]
  apply Nat.mul_le_mul_left
  calc 2*p^(j-padicValNat p (Nat.fermatNumber k)) ≤ p*p^(j-1) :=
        Nat.mul_le_mul pp.two_le (Nat.pow_le_pow_right pp.pos (by omega))
    _ = p^j := by rw [← pow_succ',eqj]
    _ ≤ u := Nat.le_of_dvd up div

/-- The proper prefix products of the list of prime factors have distinct
residues. A collision would give a smaller divisor congruent to one. -/
private lemma factor_count {n m d : ℕ} (hd : (1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD m] ∧
    ∀ x, 1 < x → x ∣ n → x ≡ 1 [MOD m] → d ≤ x)) (hm : 0 < m) :
    d.primeFactorsList.length ≤ m.totient := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let L := d.primeFactorsList
  let a := fun i : ℕ => (L.take i).prod
  have prod : L.prod = d := Nat.prod_primeFactorsList (by have := hd.1; omega)
  have div (i : ℕ) : a i ∣ d := ⟨(L.drop i).prod,(L.prod_take_mul_prod_drop i).trans prod |>.symm⟩
  have pos (i : ℕ) : 0 < a i := Nat.pos_of_dvd_of_pos (div i) (by have := hd.1; omega)
  have cop (i : ℕ) : (a i).Coprime m := by
    obtain ⟨b,eb⟩ := div i
    exact Nat.coprime_of_mul_modEq_one b (eb ▸ hd.2.2.1)
  have mono : StrictMono fun i : Fin (L.length+1) => a i := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    change a i.val < (L.take (i.val+1)).prod
    rw [L.prod_take_succ i.val i.isLt]
    have rp := (Nat.prime_of_mem_primeFactorsList (List.getElem_mem (l:=L) i.isLt)).one_lt
    exact lt_mul_of_one_lt_right (pos _) rp
  have last : a L.length = d := by simpa [a] using prod
  let g (i : Fin L.length) := ZMod.unitOfCoprime (a i) (cop i)
  have distinct {i j : Fin L.length} (ij : i < j) : g i ≠ g j := by
    intro eq
    have z := congrArg (fun x : (ZMod m)ˣ => (x : ZMod m)) eq
    have modEq : a i ≡ a j [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp z
    have dij : a i ∣ a j := by
      have sub := (List.take_sublist i.val (L.take j.val)).prod_dvd_prod
      simpa [a,List.take_take,Nat.min_eq_left ij.le] using sub
    obtain ⟨b,eb⟩ := dij
    have ilt : a i < a j := mono (show i.castSucc < j.castSucc from ij)
    have jlt : a j < d := last ▸ mono (Fin.castSucc_lt_last j)
    have bp : 1 < b := by
      by_contra! le
      exact (Nat.not_le_of_lt ilt) (eb ▸ by simpa using Nat.mul_le_mul_left (a i) le)
    have bd : b ∣ a j := eb ▸ dvd_mul_left b (a i)
    have br : b ≡ 1 [MOD m] := Nat.ModEq.cancel_left_of_coprime (cop i).symm
      (by simpa only [← eb,Nat.mul_one] using modEq.symm)
    have ge := hd.2.2.2 _ bp (bd.trans ((div j).trans hd.2.1)) br
    exact (Nat.not_le_of_lt ((Nat.le_of_dvd (pos _) bd).trans_lt jlt)) ge
  have inj : Function.Injective g := by
    intro i j eq
    rcases lt_trichotomy i j with lt|e|gt
    · exact False.elim (distinct lt eq)
    · exact e
    · exact False.elim (distinct gt eq.symm)
  simpa only [Fintype.card_fin,ZMod.card_units_eq_totient] using Fintype.card_le_of_injective g inj

/-- A prime least divisor forces an even exponent and a second divisor with prescribed prime orders. -/
def H1 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    (p % 3 ≠ 2 ∨ 3 ∣ n) →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i))) →
    ∀ d, (1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD (p^j)] ∧
    ∀ x, 1 < x → x ∣ n → x ≡ 1 [MOD (p^j)] → d ≤ x) →
      d ≤ 2^(2^(k+1)*p^(j-padicValNat p (Nat.fermatNumber k))) → d.Prime →
    ∀ v w c : ℕ, (0 < v ∧ Odd w ∧ n.factorization d = 2^v*w ∧
      2*c = d^(2^v)+1 ∧ c ∣ n ∧ c ≡ 1 [MOD p^j] ∧ c % 4 = 1 ∧
      ∀ r, r.Prime → r ∣ c → orderOf (d : ZMod r) = 2^(v+1) ∧ 2^(v+1) ∣ r-1) →
    p ^ j ≤ B

/-- Bound the precision already present at the first return modulo the prime. -/
def H2 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    (p % 3 ≠ 2 ∨ 3 ∣ n) →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i))) →
    ∀ d, (1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD (p^j)] ∧
    ∀ x, 1 < x → x ∣ n → x ≡ 1 [MOD (p^j)] → d ≤ x) →
      d ≤ 2^(2^(k+1)*p^(j-padicValNat p (Nat.fermatNumber k))) → ∀ r t : ℕ, r.Prime → 2 ≤ t → r^t = d →
      orderOf (r : ZMod (p^j)) = t → t = (let s := orderOf (r : ZMod p); s * p^(j - padicValNat p (r^s-1))) →
      (r ≠ 2 → ∀ w : ℕ, Odd w → n.factorization r ≠ t*w) →
    p^(min j (padicValNat p (r^(orderOf (r : ZMod p))-1))) ≤ B

/-- Bound the additional order growth for a least divisor that is a proper prime power. -/
def H3 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    (p % 3 ≠ 2 ∨ 3 ∣ n) →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i))) →
    ∀ d, (1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD (p^j)] ∧
    ∀ x, 1 < x → x ∣ n → x ≡ 1 [MOD (p^j)] → d ≤ x) →
      d ≤ 2^(2^(k+1)*p^(j-padicValNat p (Nat.fermatNumber k))) → ∀ r t : ℕ, r.Prime → 2 ≤ t → r^t = d →
      orderOf (r : ZMod (p^j)) = t → t = (let s := orderOf (r : ZMod p); s * p^(j - padicValNat p (r^s-1))) →
      (r ≠ 2 → ∀ w : ℕ, Odd w → n.factorization r ≠ t*w) →
    t / orderOf (r : ZMod p) ≤ B

/-- Bound the mixed case, where no proper subproduct returns to one. -/
def H4 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    (p % 3 ≠ 2 ∨ 3 ∣ n) →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i))) →
    ∀ d, (1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD (p^j)] ∧
    ∀ x, 1 < x → x ∣ n → x ≡ 1 [MOD (p^j)] → d ≤ x) →
      d ≤ 2^(2^(k+1)*p^(j-padicValNat p (Nat.fermatNumber k))) → d.primeFactors.Nontrivial →
      d.primeFactorsList.length ≤ p^(j-1)*(p-1) →
      (∀ r t : ℕ, r.Prime → 0 < t → r^t ∣ d → t < (let s := orderOf (r : ZMod p); s * p^(j - padicValNat p (r^s-1)))) →
    p ^ j ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max A (max (B*C) D),?_⟩
  intro n k u hn simple six hk hu ha p j pp fermat div lift jp branch ranks
  have mg := one_lt_pow' pp.one_lt jp.ne'
  have mo : Odd (p^j) := Nat.not_even_iff_odd.mp fun ev =>
    Nat.not_even_iff_odd.mpr hu (even_iff_two_dvd.mpr (ev.two_dvd.trans div))
  have po : Odd p := pp.odd_of_ne_two (by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr mo (Even.pow_of_ne_zero even_two jp.ne'))
  obtain ⟨bt,bdiv⟩ := binary_window hn.2.ne' pp po jp ha fermat div hu.pos
  let T := 2^(k+1)*p^(j-padicValNat p (Nat.fermatNumber k))
  have Tpos : 0 < T := Nat.mul_pos (by positivity) (pow_pos pp.pos _)
  have bg := one_lt_pow' (by decide : 1 < 2) Tpos.ne'
  have br : 2^T ≡ 1 [MOD p^j] := by
    apply cast_pow_one.mp
    change (2 : ZMod (p^j)) ^ T = 1
    change orderOf (2 : ZMod (p^j)) = T at bt
    rw [← bt,pow_orderOf_eq_one]
  let P := fun d : ℕ => 1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD p^j]
  have ex : ∃ d, P d := ⟨_,bg,bdiv,br⟩
  let d := Nat.find ex
  obtain ⟨dg,dd,dr⟩ := Nat.find_spec ex
  have least : (1 < d ∧ d ∣ n ∧ d ≡ 1 [MOD (p^j)] ∧
    ∀ x, 1 < x → x ∣ n → x ≡ 1 [MOD (p^j)] → d ≤ x) :=
    ⟨dg,dd,dr,fun x xg xd xr => Nat.find_min' ex (show P x from ⟨xg,xd,xr⟩)⟩
  have bound := least.2.2.2 _ bg bdiv br
  have cop {r : ℕ} (dv : r ∣ d) : r.Coprime (p^j) := by
    obtain ⟨b,eb⟩ := dv
    exact Nat.coprime_of_mul_modEq_one b (eb ▸ least.2.2.1)
  by_cases prime : d.Prime
  · obtain ⟨v,w,c,h⟩ := prime_companion hn mg mo least prime
    exact (hA n k u hn simple six hk hu ha p j pp fermat div lift jp branch
      ranks d least bound prime v w c h).trans (le_max_left _ _)
  by_cases pure : IsPrimePow d
  · obtain ⟨r,t,rp,tp,eq⟩ := (isPrimePow_nat_iff d).mp pure
    have t2 : 2 ≤ t := by
      by_contra! lt
      have e : t = 1 := by omega
      apply prime
      simpa [← eq,e] using rp
    have ord := prime_power_order least rp tp eq
    have rc := cop (show r ∣ d from eq ▸ dvd_pow_self r tp.ne')
    have lft := ord.symm.trans (lifted_order_eq pp po jp rp.one_lt rc)
    have excl := fun ro w wo ew => @exclude_odd_multiple n (p^j) d r t hn mo least rp tp eq ro w wo ew
    have low := hB n k u hn simple six hk hu ha p j pp fermat div lift jp branch
      ranks d least bound r t rp t2 eq ord lft excl
    have high := hC n k u hn simple six hk hu ha p j pp fermat div lift jp branch
      ranks d least bound r t rp t2 eq ord lft excl
    let s := orderOf (r : ZMod p)
    let v := padicValNat p (r^s-1)
    have sp : 0 < s := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨_,Nat.totient_pos.mpr pp.pos,cast_pow_one.mpr
        (Nat.ModEq.pow_totient (rc.of_dvd_right (dvd_pow_self p jp.ne')))⟩)
    change t = s*p^(j-v) at lft
    change t/s ≤ C at high
    rw [lft,Nat.mul_div_cancel_left _ sp] at high
    have jb : j = min j v + (j-v) := by omega
    calc p^j = p^(min j v) * p^(j-v) := by conv_lhs => rw [jb,pow_add]
         _ ≤ B*C := Nat.mul_le_mul low high
         _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
  · apply le_trans (b := D) _ ((le_max_right _ _).trans (le_max_right _ _))
    apply hD n k u hn simple six hk hu ha p j pp fermat div lift jp branch ranks
      d least bound ((Nat.not_isPrimePow_iff_nontrivial_of_two_le dg).mp pure)
    · simpa only [Nat.totient_prime_pow pp jp] using factor_count least (pow_pos pp.pos _)
    intro r t rp tp dv
    rw [← lifted_order_eq pp po jp rp.one_lt (cop ((dvd_pow_self r tp.ne').trans dv))]
    exact mixed_orders least (by omega) pure rp tp dv

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2
